// SPDX-License-Identifier: 0BSD
// Reference frontend for TokenLib.Notation. No typesetting, macros or normalization.
(function (root) {
  'use strict';
  const {ranges, scripts} = root.NotationData;
  const {safeText, u, utf8} = root.Atlas;
  const up = {sup: new Map(), sub: new Map()}, down = {sup: new Map(), sub: new Map()};
  const tables = {};
  // Resolve three duplicate bases by highest scalar. Multi-character expansions
  // are observations only. Do not silently invert aliases such as ª and º.
  for (const [glyph, [level, base]] of Object.entries(scripts)) {
    if (Array.from(base).length !== 1) continue;
    const prev = up[level].get(base);
    if (!prev || glyph.codePointAt(0) > prev.codePointAt(0)) up[level].set(base, glyph);
  }
  for (const level of ['sub','sup']) {
    for (const [base, glyph] of up[level]) down[level].set(glyph, base);
    const base = Array.from(up[level].keys()).sort((a,b) => a.codePointAt(0) - b.codePointAt(0));
    tables[level] = {base:base.join(''), glyph:base.map(c=>up[level].get(c)).join('')};
  }
  function convert(s, level, direction) {
    if (!['sub','sup'].includes(level)) throw Error('Choose subscript or superscript.');
    return Array.from(safeText(s), (c, i) => {
      const result = direction[level].get(c);
      if (result === undefined) {
        const hint = c === '-' ? ' Use − (U+2212) for minus.' : '';
        throw Error('No reversible ' + level + 'script for character ' + (i+1) +
          ' (' + u(c.codePointAt(0)) + ').' + hint);
      }
      return result;
    }).join('');
  }
  const raise = (s, level) => convert(s, level, up);
  const lower = (s, level) => convert(s, level, down);
  // Frozen v1 order. Control words from the Geek to Me snapshot, see geek-LICENSE.txt.
  const words = "Bumpeq Cap Cup Delta Downarrow Gamma Lambda Leftarrow Leftrightarrow Longrightarrow Omega Phi Rightarrow Subset Supset Uparrow Vdash Vert Vvdash aleph alpha amalg angle approx approxeq ast asymp backsimeq bar barvee barwedge because begin beta beth bigcap bigcup bigoplus bigotimes bigvee bigwedge binom blacksquare bmod boldsymbol bot bowtie boxdot boxed boxminus boxplus boxtimes bullet bumpeq cap cdot cdots chi circ circeq circledast circledcirc circleddash coloneqq complement cong coprod cup curlyeqprec curlyeqsucc curlyvee curlywedge dagger daleth dashv ddots delta diamond displaystyle div divideontimes dot doteq doteqdot dotminus dotplus downarrow ell emptyset end epsilon eqcirc eqqcolon eqsim eqslantgtr eqslantless equiv eta exists fallingdotseq forall frac frown gamma gcd geq geqq gg ggg gimel gneqq gnsim gtrdot gtreqless gtrless gtrsim hat hbar iddots iff iiint iint in infty int iota kappa ker lambda land langle lceil left leftarrow leftrightarrow leq leqq lessdot lesseqgtr lessgtr lesssim lfloor lhd lim ll llbracket lll ln lneqq lnsim log longleftarrow longrightarrow lor ltimes mapsto mathbb mathbf mathbin mathcal mathfrak mathrel mathrm max measuredangle mid min models mp mu multimap nVDash nVdash nabla napprox ncong ne nearrow neg neq nexists ngeq ngtr ngtrsim ni nleq nless nlesssim nmid not notin nparallel nprec npreceq nsim nsimeq nsqsubseteq nsqsupseteq nsubseteq nsucc nsucceq nsupseteq ntriangleleft ntrianglelefteq ntriangleright ntrianglerighteq nu nvDash nvdash nwarrow odot oiiint oiint oint omega ominus operatorname oplus oslash otimes overline parallel partial perp phi pi pitchfork pm prec preceq precnsim precsim prod propto psi quad rangle rceil rfloor rhd rho right rightarrow rightarrowtail risingdotseq rrbracket rtimes searrow setminus sigma sim simeq smile sphericalangle sqcap sqcup sqrt sqsubset sqsubseteq sqsupset sqsupseteq square star subset subseteq subsetneq succ succeq succnsim succsim sum supset supseteq supsetneq swarrow tau tfrac therefore theta times to top triangle triangleq twoheadrightarrow underline unlhd unrhd uparrow upharpoonright uplus upsilon varepsilon varphi varpi varrho varsigma vartheta vdash vdots vee veebar wedge wp wr xi zeta".split(" ");
  const book = new Map(words.map((s,i)=>['\\'+s,0x110000+i]));
  function decode(ids) {
    return ids.map(id=>{
      if (Atlas.scalar(id)) return String.fromCodePoint(id);
      if (Number.isInteger(id) && id>=0x110000 && id<0x110000+words.length)
        return '\\'+words[id-0x110000];
      throw Error('Invalid TokenLib ID.');
    }).join('');
  }
  const marks = {'{':'openGroup','}':'closeGroup','_':'subMark','^':'supMark',
                 '$':'mathShift','&':'align','#':'parameter','~':'tie'};
  const letter = c => /^[A-Za-z]$/.test(c);
  function scalarKind(c) {
    const n = c.codePointAt(0);
    for (const kind of ['space','invisible','subGlyph','supGlyph','combining']) {
      for (const [a,b] of ranges[kind]) {
        if (n<a) break;
        if (n<=b) return kind;
      }
    }
    return 'scalar';
  }
  function scan(text, mode) {
    if (mode !== 'text' && mode !== 'latex') throw Error('Unknown source mode.');
    const chars = Array.from(safeText(text)), tokens = [], issues = [];
    const stack = [];
    let pending = '', start = 0;
    for (let i=0; i<chars.length;) {
      const from=i, c=chars[i++];
      let kind;
      if (mode === 'latex' && c === '\\') {
        if (i === chars.length) kind='danglingEscape';
        else if (letter(chars[i])) {
          kind='controlWord';
          while (i<chars.length && letter(chars[i])) i++;
        } else {
          kind='controlSymbol';
          i++;
        }
      } else if (mode === 'latex' && c === '%') {
        kind='comment';
        while (i<chars.length && chars[i]!=='\r' && chars[i]!=='\n') i++;
      } else {
        kind=(mode==='latex' && marks[c]) || scalarKind(c);
      }
      const raw=chars.slice(from,i).join(''), end=start+utf8.encode(raw).length;
      const depth=stack.length, outer=stack.at(-1) || '';
      const skip=kind==='comment' || (kind==='space' && /^[ \t\r\n]$/.test(c));
      const mark=kind==='subMark' || kind==='supMark';
      const close=kind==='closeGroup';
      if (pending && (mark || close)) issues.push('Missing script argument before scalar ' + from + '.');
      const slot=skip || mark || close ? outer : pending || outer;
      const [level,base]=scripts[raw] || ['', ''];
      const script=level || slot;
      if (close) {
        if (depth===0) issues.push('Unmatched } at scalar ' + from + '.');
        else stack.pop();
      } else if (kind==='openGroup') stack.push(slot);
      if (!skip) pending=mark ? (c==='_' ? 'sub' : 'sup') : '';
      if (kind==='danglingEscape') issues.push('Backslash at the end has no following character.');
      const ids = kind==='controlWord' && book.has(raw) ? [book.get(raw)] : Array.from(raw,v=>v.codePointAt(0));
      tokens.push({ids,kind, text:raw, start, end, from, to:i, depth, script, base});
      start=end;
    }
    if (pending) issues.push('Missing ' + pending + 'script argument at end of input.');
    if (stack.length) issues.push('Unclosed groups: ' + stack.length + '.');
    if (tokens.map(t=>t.text).join('') !== text || start !== utf8.encode(text).length)
      throw Error('Source reconstruction failed.');
    const ids=tokens.flatMap(t=>t.ids);
    if (decode(ids)!==text) throw Error('TokenLib ID reconstruction failed.');
    const rows=tokens.map(t=>[t.kind,t.text,t.from,t.to,t.start,t.end,t.depth,t.script]);
    return {tokens, issues, certificate:{schema:'TokenLib.Notation.1',mode,source:text,tokens:rows,ids}};
  }
  root.Notation = {tables, raise, lower, scan, decode};
})(globalThis);
