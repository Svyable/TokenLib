// SPDX-License-Identifier: 0BSD
'use strict';
(() => {
  const $ = id => document.getElementById(id);
  const source = $('source');
  const N = Notation, U = UnicodeData, {safeText, utf8, u, points} = Atlas;
  const el = (tag, text, cls) => {
    const node = document.createElement(tag);
    if (text !== undefined) node.textContent = text;
    if (cls) node.className = cls;
    return node;
  };
  const button = (text, click) => {
    const node = el('button', text);
    node.onclick = click;
    return node;
  };
  const select = (node, active) => node.setAttribute('aria-pressed', String(active));
  const clip = (s, n = 32) => Array.from(s).length > n ? Array.from(s).slice(0, n).join('') + '…' : s;
  const visible = s => (/^\p{M}/u.test(s) ? '◌' : '') + s.replace(/[\p{Cc}\p{Cf}\p{Z}\p{Default_Ignorable_Code_Point}]/gu,
    c => ({' ':'␣','\n':'↵','\t':'⇥','\r':'CR'}[c] || '[' + u(c.codePointAt(0)) + ']'));
  let feedback;
  function tell(text) {
    $('toast').textContent = text;
    clearTimeout(feedback);
    feedback = setTimeout(() => $('toast').textContent = '', 2800);
  }
  async function copy(text) {
    try { await navigator.clipboard.writeText(text); tell('Copied'); }
    catch { window.prompt('Copy this text', text); }
  }

  // The worker encodes the entire input, since token counts are context-sensitive.
  const models = ['o200k_base','cl100k_base'];
  let lab, worker, seq = 0, timer;
  function countsUnavailable() {
    $('countNote').textContent = 'Model counts unavailable. Source analysis still works.';
    lab?.offline();
    worker?.terminate();
    worker = null;
  }
  try {
    worker = new Worker('./atlas-worker.js', {type:'module'});
    worker.onerror = countsUnavailable;
    worker.onmessage = ({data}) => {
      if (data.op === 'bpe') return lab?.receive(data);
      if (data.seq !== seq) return;
      if (data.error) return countsUnavailable();
      for (const name of models) $(name).textContent = data.value[name][0].length;
      $('countNote').textContent = 'Model counts use the full input as ordinary text.';
    };
  } catch { countsUnavailable(); }
  function updateCounts(text) {
    for (const name of models) $(name).textContent = '–';
    clearTimeout(timer);
    seq++;
    if (worker) {
      $('countNote').textContent = 'Measuring model counts…';
      timer = setTimeout(() => worker?.postMessage({op:'encode', seq, texts:[text]}), 100);
    }
  }

  const names = {
    controlWord:'Control word', controlSymbol:'Escaped symbol', comment:'Line comment',
    danglingEscape:'Trailing backslash', openGroup:'Open group', closeGroup:'Close group',
    subMark:'Subscript marker', supMark:'Superscript marker', mathShift:'Math delimiter',
    align:'Alignment marker', parameter:'Parameter marker', tie:'Tie', space:'Whitespace',
    invisible:'Invisible character', combining:'Combining mark', subGlyph:'Unicode subscript',
    supGlyph:'Unicode superscript', scalar:'Literal scalar'
  };
  const hints = {
    controlWord:'A backslash and its run of ASCII letters form one token. Its definition depends on the TeX environment.',
    controlSymbol:'The backslash protects the next character from its usual role in this scanner.',
    comment:'Retained in the source. Braces and markers within a comment do not open a group or script.',
    danglingEscape:'A backslash at the end has no following character.',
    subMark:'The next argument goes below the baseline. Use braces to group multiple tokens.',
    supMark:'The next argument goes above the baseline. Compare x^12 with x^{12}.',
    combining:'A combining mark can share a grapheme with an adjacent letter.',
    invisible:'The display uses a label to expose this character. It remains in the original text.',
    space:'Spacing is preserved even where a typesetter might ignore it.'
  };
  const title = t => names[t.kind] || t.kind;
  const tone = t => {
    if (t.kind === 'subMark' || t.script === 'sub') return 'sub';
    if (t.kind === 'supMark' || t.script === 'sup') return 'sup';
    if (t.kind.startsWith('control')) return 'command';
    return ['space','scalar','combining','invisible'].includes(t.kind) ? 'other' : 'syntax';
  };

  let mode = 'latex', result, current = 0, unicodeReady = false, records = [], original = null;
  const raw = () => original ?? source.value;
  function displayToken(i) {
    const detail = $('detail');
    current = i;
    const t = result.tokens[i];
    if (!t) {
      detail.replaceChildren(el('p','Type a formula or choose an example to begin.'));
      return;
    }
    for (const b of $('stream').children) select(b, Number(b.dataset.index) === i);
    const spelling = visible(clip(t.text, 60));
    detail.replaceChildren(el('div','TOKEN ' + (i+1) + '  /  ' + title(t).toUpperCase(), 'kicker'), el('h3', spelling));
    const rows = [['UTF-8 bytes','[' + t.start + ', ' + t.end + ')'],['Scalar range','[' + t.from + ', ' + t.to + ')']];
    rows.push(['TokenLib v1 IDs',t.ids.slice(0,32).join(' ') + (t.ids.length>32?' …':'')]);
    if (mode === 'latex') rows.push(['Group depth', t.depth]);
    if (t.base) {
      rows.push(['Unicode base', t.base + '  ·  ' + points(t.base)]);
      const exact = Array.from(N.tables[t.script].glyph).includes(t.text);
      detail.append(el('p',exact ? 'This encoded character has a reversible script mapping.' :
        'This Unicode compatibility mapping is outside the reversible table. Converting it could lose the original spelling.'));
    } else if (t.script) rows.push(['Script scope', t.script === 'sub' ? 'Subscript' : 'Superscript']);
    if (hints[t.kind]) detail.append(el('p',hints[t.kind]));
    const list = el('dl');
    for (const [k,v] of rows) list.append(el('dt',k),el('dd',v));
    const chars = el('div');
    chars.id = 'points';
    for (const c of Array.from(t.text).slice(0,64)) {
      const cp = c.codePointAt(0), line = el('div');
      line.append(el('code',u(cp)), unicodeReady ? ' · ' + U.info(cp).name : '');
      chars.append(line);
    }
    if (t.to - t.from > 64) chars.append('First 64 characters shown.');
    detail.append(list,chars);
    const found = records.find(r => r.glyph === t.text || r.upper === t.text || r.latex === t.text || r.aliases?.includes(t.text));
    if (found) detail.append(button('Explore ' + found.name + ' ↓', () => {
      $('search').value = t.text;
      $('collection').value = '';
      filterReference();
      $('reference').scrollIntoView();
    }));
  }
  const step = 80;
  function showStream(i) {
    const start = Math.floor(i/step) * step, tokens = result.tokens;
    const end = Math.min(start+step,tokens.length);
    const root = $('stream');
    root.replaceChildren();
    for (let n=start; n<end; n++) {
      const t = tokens[n], label = visible(clip(t.text));
      const b = button(label, () => displayToken(n));
      b.className = tone(t);
      b.title = title(t);
      b.dataset.index = n;
      b.setAttribute('aria-label', 'Token ' + (n+1) + ', ' + title(t) + ', ' + label);
      root.append(b);
    }
    $('pages').hidden = tokens.length <= step;
    $('range').textContent = (start+1) + '–' + end + ' of ' + tokens.length;
    $('prev').disabled = start === 0;
    $('next').disabled = end === tokens.length;
    $('prev').onclick = () => showStream(start-step);
    $('next').onclick = () => showStream(end);
    displayToken(i);
  }
  function inspect() {
    const text = raw();
    lab?.clearTrace();
    $('error').textContent = '';
    $('results').hidden = true;
    result = null;
    select($('plain'), mode === 'text');
    select($('latex'), mode === 'latex');
    $('modeHint').textContent = (mode === 'latex' ?
      'Recognizes commands, script markers, groups and comments. No macro expansion.' :
      'Reads characters literally. Backslashes, underscores and carets are ordinary text.') +
      (original !== null ? ' Original line endings retained until editing.' : '');
    try {
      result = N.scan(safeText(text), mode);
      if (result.tokens.map(t => t.text).join('') !== text) throw Error('Source reconstruction failed.');
      $('lexCount').textContent = result.tokens.length;
      $('pointCount').textContent = Array.from(text).length;
      $('clusterCount').textContent = unicodeReady ? U.segment(text).length : '–';
      $('byteCount').textContent = utf8.encode(text).length;
      $('idCount').textContent = result.certificate.ids.length + ' IDs';
      $('idList').value = result.certificate.ids.join(' ');
      clearDecoded();
      $('roundtrip').textContent = '✓ Browser reconstructed the exact input';
      $('diagnostics').replaceChildren(...result.issues.map(issue => el('p',issue)));
      showStream(0);
      updateCounts(text);
      $('results').hidden = false;
    } catch (e) {
      result = null;
      $('error').textContent = e.message;
    }
  }
  function setSource(text, dialect) {
    source.value = text;
    original = source.value === text ? null : text;
    mode = dialect;
    inspect();
  }
  function insert(text, latex = false, refocus = true) {
    const next = source.value.slice(0,source.selectionStart) + text + source.value.slice(source.selectionEnd);
    try { safeText(next); } catch (e) { tell(e.message); return; }
    source.setRangeText(text,source.selectionStart,source.selectionEnd,'end');
    original = null;
    if (latex) mode = 'latex';
    inspect();
    if (refocus) {
      source.focus({preventScroll:true});
      source.scrollIntoView({block:'center'});
    }
  }
  source.oninput = () => { original = null; inspect(); };
  $('plain').onclick = () => { mode = 'text'; inspect(); };
  $('latex').onclick = () => { mode = 'latex'; inspect(); };
  $('copy').onclick = () => copy(raw());
  $('clear').onclick = () => { setSource('',mode); source.focus(); };
  $('atlas').onclick = () => {
    try {
      sessionStorage.setItem('tokenlib.atlas.text',raw());
      location.href = './atlas.html#inspect';
    } catch { tell('Browser storage unavailable. Copy the text to the Atlas instead.'); }
  };
  function download(packet,name) {
    const file = new Blob([JSON.stringify(packet)], {type:'application/json'});
    const a = el('a');
    a.href = URL.createObjectURL(file);
    a.download = 'TokenLib-'+name+'.json';
    document.body.append(a);
    a.click();
    a.remove();
    setTimeout(() => URL.revokeObjectURL(a.href),10000);
  }
  $('export').onclick = () => download(result.certificate,'Notation');
  for (const [label,text,dialect='latex'] of [
    ['Three spellings','x²   x^2   x^{2}'], ['Scope','x^12   x^{12}   x_{a^{2}}'],
    ['Sum',source.value], ['Chemistry','H₂O   SO₄²⁻   H_2O   SO_4^{2-}'],
    ['Escapes','\\{x\\_y\\} \\% % x^{\n\\alpha_i'], ['Invisible','é e\u0301 x\u200By 👩‍🔬','text'],
    ['Trademark','™ ᵀᴹ TM','text'], ['Unfinished','x_{i+1} + y^{n']
  ]) $('examples').append(button(label, () => setSource(text,dialect)));

  let decoded = null;
  function clearDecoded() {
    decoded = null;
    $('useDecoded').disabled = true;
    $('decoded').textContent = '';
    $('idMessage').textContent = '';
  }
  $('idList').oninput = clearDecoded;
  $('copyIds').onclick = () => copy($('idList').value);
  $('decodeIds').onclick = () => {
    clearDecoded();
    try {
      const value = $('idList').value.trim();
      if (value.length > 40000 || (value && !/^\d+(?:(?:\s*,\s*|\s+)\d+)*$/.test(value)))
        throw Error('Enter decimal IDs separated by spaces or commas.');
      const ids = value ? value.split(/[\s,]+/).map(Number) : [];
      if (ids.length > 4096) throw Error('Use at most 4,096 IDs.');
      const candidate = safeText(N.decode(ids));
      const canonical = N.scan(candidate,mode).certificate.ids;
      const exact = canonical.length === ids.length && ids.every((x,i)=>x === canonical[i]);
      $('idMessage').textContent = exact ? 'Canonical in the selected mode.' :
        'Decodable, but a fresh scan in this mode gives different IDs. Loading will use the fresh scan.';
      decoded = candidate;
      $('decoded').textContent = visible(candidate) || '(empty input)';
      $('useDecoded').disabled = false;
    } catch(e) { $('idMessage').textContent = e.message; }
  };
  $('useDecoded').onclick = () => {
    if (decoded !== null) setSource(decoded,mode);
    source.focus();
  };
  function updateBits() {
    const n = Number($('runLength').value);
    $('runSize').textContent = n;
    $('bitResult').textContent = (1n << BigInt(n)).toLocaleString('en-US') +
      (n===0?' possible spelling':' possible spellings') + ' · ' + n + (n===1?' bit':' bits') +
      ' suffice by recording subscript as 0 and superscript as 1.';
  }
  $('runLength').oninput = updateBits;
  updateBits();

  const level = $('scriptLevel'), direction = $('scriptDirection'), input = $('scriptInput');
  const inverse = d => d === 'raise' ? 'lower' : 'raise';
  function convert() {
    const text = input.value;
    let value = '';
    $('scriptWarning').textContent = '';
    $('scriptInfo').textContent = '';
    try {
      const candidate = N[direction.value](safeText(text),level.value);
      if (N[inverse(direction.value)](candidate,level.value) !== text) throw Error('Round trip failed.');
      value = candidate;
      $('scriptInfo').textContent = value ? '✓ Exact reverse conversion · ' + points(Array.from(value).slice(0,10).join('')) + (Array.from(value).length > 10 ? ' …' : '') : 'Enter characters to convert.';
    } catch(e) { $('scriptWarning').textContent = e.message; }
    $('scriptResult').textContent = value;
    // The reversible baseline alphabet excludes TeX syntax and whitespace.
    // Preserve the actual scalars, including U+2212 and non-ASCII letters.
    const baseline = direction.value === 'raise' ? text : value;
    $('markup').hidden = !value;
    $('marked').textContent = value ? (level.value === 'sup' ? '^' : '_') + '{' + baseline + '}' : '';
    for (const id of ['reverse','copyScript','insertScript']) $(id).disabled = !value;
  }
  function mappings() {
    const {base,glyph} = N.tables[level.value], letters = Array.from(base), marks = Array.from(glyph);
    $('supported').textContent = letters.length + ' reversible ' + (level.value === 'sub' ? 'subscript' : 'superscript') + ' mappings';
    $('mappings').replaceChildren(...letters.map((letter,i) => {
      const [x,y] = direction.value === 'raise' ? [letter,marks[i]] : [marks[i],letter];
      const b = button(x + ' → ' + y, () => { input.value += x; convert(); });
      b.title = points(x) + ' → ' + points(y);
      return b;
    }));
    convert();
  }
  input.oninput = convert;
  level.onchange = direction.onchange = mappings;
  $('reverse').onclick = () => {
    direction.value = inverse(direction.value);
    input.value = $('scriptResult').textContent;
    mappings();
  };
  $('copyMarked').onclick = () => copy($('marked').textContent);
  $('insertMarked').onclick = () => insert($('marked').textContent,true);
  $('copyScript').onclick = () => copy($('scriptResult').textContent);
  $('insertScript').onclick = () => insert($('scriptResult').textContent);
  for (const [text,pos,d='raise'] of [['n+1','sup'],['i−1','sub'],['²⁻','sup','lower'],['₁₂','sub','lower'],['β','sup']]) {
    $('scriptExamples').append(button(text, () => {
      input.value = text;
      level.value = pos;
      direction.value = d;
      mappings();
    }));
  }

  // Keep editorial entries separate from character properties and scanner rules.
  let filtered = [], page = 0;
  const pageSize = 12;
  function showRecord(record, index) {
    const box = $('context');
    for (const [n,b] of Array.from($('matches').children).entries()) select(b, n === index);
    box.replaceChildren();
    box.scrollTop = 0;
    if (!record) return;
    const r = record, controls = el('div',undefined,'sample');
    box.append(el('div',r.category || r.kind,'kicker'), el('h3',r.name), controls);
    if (r.glyph) controls.append(button('Insert ' + r.glyph, () => insert(r.glyph)));
    if (r.upper && r.upper !== r.glyph) controls.append(button('Insert ' + r.upper, () => insert(r.upper)));
    if (r.latex && r.latex !== r.glyph) {
      const long = r.kind === 'Equation' || r.latex.length > 20;
      controls.append(button(long ? 'Insert LaTeX' : 'Insert ' + r.latex, () => insert(r.latex, true)));
      if (long) box.append(el('code',r.latex));
    }
    if (r.lean) box.append(el('code','Lean input · ' + r.lean));
    if (r.glyph) box.append(el('code',points(r.glyph)));
    if (r.description) box.append(el('p',r.description));
    if (r.warning) box.append(el('p',r.warning,'warning'));
    const addSection = (name,items,render) => {
      if (!items?.length) return;
      const details = el('details');
      details.append(el('summary',name + ' · ' + items.length));
      render(details);
      box.append(details);
    };
    addSection('Uses by context',r.uses, d => {
      const ul = el('ul');
      for (const use of r.uses) ul.append(el('li',use));
      d.append(ul);
    });
    addSection('Related spellings',r.aliases,d => {
      const a = el('div',undefined,'sample');
      for (const alias of r.aliases) a.append(button(alias,() => insert(alias, alias.startsWith('\\'))));
      d.append(a);
    });
    addSection('Insert an example',r.examples,d => {
      const a = el('div',undefined,'sample');
      for (const x of r.examples) a.append(button(x,() => insert(x,x.includes('\\'))));
      d.append(a);
    });
    addSection('Equation parts',r.parts,d => {
      for (const part of r.parts) {
        d.append(el('strong',part.title),el('p',part.summary),button('Insert ' + part.latex,() => insert(part.latex,true)));
      }
    });
    if (r.url?.startsWith('https://svyable.github.io/geek-to-me/')) {
      const a = el('a','Read in Geek to Me ↗');
      a.href = r.url;
      box.append(a);
    }
  }
  function fillPage(start) {
    page = start;
    const chunk = filtered.slice(start,start+pageSize), n = filtered.length;
    $('previous').disabled = !start;
    $('more').disabled = start+pageSize >= n;
    $('refCount').textContent = n ? (start+1) + '–' + (start+chunk.length) + ' of ' + n : 'No matches';
    $('matches').replaceChildren(...chunk.map((r,i) => {
      const b = button('', () => {
        showRecord(r,i);
        if (matchMedia('(max-width:800px)').matches) $('context').scrollIntoView();
      });
      b.append(el('bdi',clip(r.glyph || 'ƒ',7)),el('small',r.name));
      return b;
    }));
    showRecord(chunk[0],0);
  }
  function filterReference() {
    const term = $('search').value.trim(), q = term.toLowerCase(), group = $('collection').value;
    const leads = [], hits = [], rest = [];
    for (const r of records) {
      if (group && group !== r.kind) continue;
      if (term && [r.glyph,r.upper,r.latex,...(r.aliases || [])].includes(term)) leads.push(r);
      else if (r.name.toLowerCase() === q) hits.push(r);
      else if (r.search.includes(q)) rest.push(r);
    }
    filtered = [...leads,...hits,...rest];
    fillPage(0);
  }
  async function loadReference() {
    const response = await fetch('./geek-notation.json');
    if (!response.ok) throw Error('Reference unavailable.');
    const data = await response.json();
    if (/^[a-f0-9]{40}$/.test(data.commit)) $('geekSource').href += '/tree/' + data.commit;
    records = [
      ...data.entries,
      ...data.equations.map(r => ({...r, kind:'Equation', name:r.title, description:r.reading, category:r.field})),
      ...data.notation.map(r => ({...r, kind:'Lean', name:r.note, category:'Lean input hint'}))
    ];
    for (const r of records) {
      r.search = [r.glyph,r.upper,r.latex,r.lean,r.name,r.category,r.description,...(r.examples || []),
        ...(r.uses || []),...(r.aliases || []),...(r.parts || []).flatMap(p => [p.latex,p.title,p.summary])].join(' ').toLowerCase();
    }
    $('layout').replaceChildren(...data.keyboards.map((k,i) => new Option(k.name,String(i))));
    const showKeys = () => {
      const keys = data.keyboards[Number($('layout').value)].keys;
      $('keyboard').replaceChildren(...keys.map(g => button(g,() => insert(g,false,false))));
    };
    $('layout').onchange = showKeys;
    showKeys();
    $('search').oninput = $('collection').onchange = filterReference;
    $('previous').onclick = () => fillPage(page-pageSize);
    $('more').onclick = () => fillPage(page+pageSize);
    filterReference();
    if (result) displayToken(current);
  }
  let initial = null;
  try {
    initial = sessionStorage.getItem('tokenlib.notation.text');
    sessionStorage.removeItem('tokenlib.notation.text');
  } catch { /* Typed inputs still work when storage is blocked. */ }
  lab = initLexicon({$,el,button,select,visible,clip,raw,setSource,download,worker:()=>worker});
  initLanguages($('languages'), text=>{
    setSource(text,'text');
    source.scrollIntoView({block:'center'});
  }, text=>{
    setSource(text,'text');
    lab.run();
    $('bpe').scrollIntoView();
  });
  setSource(initial ?? source.value,mode);
  mappings();
  U.load().then(() => {
    unicodeReady = true;
    if (result) {
      $('clusterCount').textContent = U.segment(raw()).length;
      displayToken(current);
    }
  }).catch(() => tell('Unicode names and grapheme counts unavailable.'));
  loadReference().catch(() => {
    $('refCount').textContent = 'Reference unavailable.';
    $('palette').hidden = true;
  });
})();
