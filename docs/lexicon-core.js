// SPDX-License-Identifier: 0BSD
// The same generators serve the UI and the command-line differential tests.
'use strict';
((root)=>{
  const encoder = new TextEncoder();
  const bytes = text => {
    if (typeof text !== 'string' || /[\ud800-\udfff]/u.test(text)) throw Error('Expected Unicode scalar text.');
    if (text.length>512 || encoder.encode(text).length>512) throw Error('Use at most 512 UTF-8 bytes per source.');
    return encoder.encode(text);
  };
  const names = ['o200k_base','cl100k_base'];
  const equal = (a,b) => a.length===b.length && a.every((x,i)=>x===b[i]);
  // Port the scoped contraction group without applying /i to case-sensitive Unicode classes.
  function segments(text,pat) {
    const js = pat.replaceAll("(?i:'s|'t|'re|'ve|'m|'ll|'d)", "(?:'[sSſ]|'[tT]|'[rR][eE]|'[vV][eE]|'[mM]|'[lL][lL]|'[dD])")
      .replaceAll('\\s','\\p{White_Space}').replaceAll('\\S','\\P{White_Space}');
    const parts = text.match(new RegExp(js,'gu')) || [];
    if (parts.join('')!==text || parts.includes('')) throw Error('Incomplete segmentation.');
    return parts;
  }
  function trace(text,ranks) {
    const raw=String.fromCharCode(...bytes(text)), whole=ranks.get(raw);
    if (whole!==undefined) return {text,moves:[],ids:[whole]};
    const parts=raw.split(''), moves=[];
    for (;;) {
      let index=-1, rank=Infinity;
      for (let i=0;i+1<parts.length;i++) {
        const r=ranks.get(parts[i]+parts[i+1]);
        if (r<rank) { index=i; rank=r; }
      }
      if (index<0) break;
      moves.push([index,rank]);
      parts.splice(index,2,parts[index]+parts[index+1]);
    }
    const ids=parts.map(b=>ranks.get(b));
    if (ids.includes(undefined)) throw Error('Incomplete byte table.');
    return {text,moves,ids};
  }
  function bpe(source,models) {
    bytes(source);
    const packet={schema:'TokenLib.BPE.1',source,models:{}};
    for (const name of names) {
      const model=models.get(name), {cfg,enc}=model;
      model.ranks ??= new Map(cfg.bpe_ranks.slice(4).split(' ').map((v,i)=>[atob(v),i]));
      const chunks=segments(source,cfg.pat_str).map(t=>trace(t,model.ranks));
      if (!equal(chunks.flatMap(t=>t.ids),enc.encode_ordinary(source)))
        throw Error('The trace and pinned encoder disagree on '+name+'. No certificate generated.');
      packet.models[name]=chunks;
    }
    return packet;
  }
  // Whole lexical tokens only. Literal tokens retain their own boundaries.
  const aliases = 'α:alpha β:beta γ:gamma δ:delta ε:varepsilon ϵ:epsilon ζ:zeta η:eta θ:theta ϑ:vartheta ι:iota κ:kappa λ:lambda μ:mu ν:nu ξ:xi π:pi ϖ:varpi ρ:rho ϱ:varrho σ:sigma ς:varsigma τ:tau υ:upsilon φ:varphi ϕ:phi χ:chi ψ:psi ω:omega Γ:Gamma Δ:Delta Θ:Theta Λ:Lambda Ξ:Xi Π:Pi Σ:Sigma Υ:Upsilon Φ:Phi Ψ:Psi Ω:Omega ∀:forall ∃:exists ∄:nexists ∈:in ∉:notin ∅:emptyset:varnothing ∩:cap ∪:cup ⊆:subseteq ⊂:subset ⊇:supseteq ⊃:supset ≤:le:leq ≥:ge:geq ≠:ne:neq ≈:approx ≡:equiv ∼:sim ∝:propto ×:times ÷:div ±:pm ∓:mp ∧:land:wedge ∨:lor:vee ¬:neg:lnot ∑:sum ∏:prod ∫:int ∂:partial ∇:nabla ∞:infty →:to:rightarrow ←:gets:leftarrow ↔:leftrightarrow ⇒:Rightarrow ⇔:Leftrightarrow ↦:mapsto ℕ:mathbb{N} ℝ:mathbb{R} ℂ:mathbb{C} ℚ:mathbb{Q} ℤ:mathbb{Z}';
  let menus, lookup;
  function dictionary() {
    if (menus) return menus;
    menus=new Map(); lookup=new Map();
    function add(forms) {
      menus.set(forms[0],forms);
      forms.forEach((s,i)=>{
        if (lookup.has(s)) throw Error('Duplicate spelling '+s);
        lookup.set(s,[forms,i]);
      });
    }
    for (const alias of aliases.split(' ')) {
      const [head,...names]=alias.split(':');
      add([head,...names.map(n=>'\\'+n)]);
    }
    for (const [level,sign] of [['sub','_'],['sup','^']]) {
      const {base,glyph}=root.Notation.tables[level], letters=Array.from(base);
      Array.from(glyph).forEach((g,i)=>add([g,sign+letters[i],sign+'{'+letters[i]+'}']));
    }
    return menus;
  }
  function inflate(heads,rank) {
    const book=dictionary();
    let n=BigInt(rank), s='';
    if (n<0n) throw Error('Negative rank.');
    for (const label of heads) {
      const forms=book.get(label)||[label], radix=BigInt(forms.length);
      s+=forms[Number(n%radix)];
      n/=radix;
    }
    if (n) throw Error('Rank outside the menu.');
    return s;
  }
  function compress(source) {
    bytes(source);
    dictionary();
    const parts=root.Notation.scan(source,'latex').tokens.map(t=>t.text), heads=[];
    let rank=0n, capacity=1n;
    for (let i=0;i<parts.length;) {
      let match;
      for (const length of [4,2,1]) {
        match=lookup.get(parts.slice(i,i+length).join(''));
        if (match) { i+=length; break; }
      }
      if (!match) { heads.push(parts[i++]); continue; }
      const [forms,digit]=match;
      heads.push(forms[0]);
      rank+=capacity*BigInt(digit);
      capacity*=BigInt(forms.length);
    }
    if (inflate(heads,rank)!==source) throw Error('Spelling recovery failed.');
    return {source,heads,rank:String(rank),capacity:String(capacity)};
  }
  function compare(a,b) {
    const rows=[compress(a),compress(b)];
    return {schema:'TokenLib.Math.1',rows,same:equal(rows[0].heads,rows[1].heads)};
  }
  root.Lexicon = {names,segments,trace,bpe,aliases,dictionary,inflate,compress,compare};
})(globalThis);
