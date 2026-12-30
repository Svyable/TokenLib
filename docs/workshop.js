// SPDX-License-Identifier: 0BSD
'use strict';
(() => {
  const $=id=>document.getElementById(id), P=Portable, U=UnicodeData, A=Atlas;
  const cp=c=>c.codePointAt(0), fmt=n=>n.toLocaleString('en-US');
  function node(tag,text,cls) {
    const n=document.createElement(tag);
    if(text!==undefined) n.textContent=text;
    if(cls) n.className=cls;
    return n;
  }
  const button=(s,fn)=>Object.assign(node('button',s),{type:'button',onclick:fn});
  let ticker;
  function tell(s) {
    clearTimeout(ticker);
    $('toast').textContent=s;
    ticker=setTimeout(()=>{$('toast').textContent='';},2600);
  }
  async function copy(s) {
    try {await navigator.clipboard.writeText(s); tell('Copied');}
    catch {window.prompt('Select and copy',s);}
  }
  function save(name,body,type) {
    const a=node('a');
    a.download=name;
    a.href=URL.createObjectURL(new Blob([body],{type}));
    a.click();
    setTimeout(()=>URL.revokeObjectURL(a.href),30000);
  }
  function certificate(mode,parts) {
    save('TokenLib-'+mode+'.json',JSON.stringify(P.certificate(mode,parts)),'application/json');
  }
  let source='', valid=true, ready=false, seq=0, timer, worker;
  const samples=[
    ['Math','∀x ∈ ℝ, x² ≥ 0'],['Emoji','👩🏽‍🔬🇲🇽8️⃣2️⃣'],['Scripts','漢字 · क्षि · ไทย · مرحبا'],
    ['Accents','é e\u0301'],['Escapes','π ≠ \\u{3C0}'],['Controls','A\u0000B\tC\r\nD']
  ];
  for(const [title,s] of samples) $('samples').append(button(title,()=>setSource(s)));
  function visible(s) {
    if(/^\p{M}/u.test(s)) return '◌'+s;
    if(s.length>1 && /\p{Extended_Pictographic}/u.test(s)) return s;
    return Array.from(s,c=>{
      const n=cp(c);
      if(n<32) return String.fromCodePoint(0x2400+n);
      if(n===127) return '␡';
      if(n===32) return '␠';
      return /[\p{Cf}\p{Cc}\p{Z}]/u.test(c)?({8205:'ZWJ',8204:'ZWNJ'}[n]||A.u(n)):c;
    }).join('');
  }
  const info=c=>ready?U.info(cp(c)):{name:A.u(cp(c)),script:'',category:''};
  function facts(s,active) {
    for(const b of $('pieces').children) b.setAttribute('aria-pressed',String(b===active));
    const el=$('facts');
    el.replaceChildren();
    for(const c of s) {
      const d=info(c),row=node('div',undefined,'fact');
      row.append(node('b',A.u(cp(c))),node('span',d.name),
        node('small',[d.script,d.category].filter(Boolean).join(' · ')),
        node('code','UTF-8 '+Array.from(A.utf8.encode(c),n=>A.hex(n,2)).join(' ')+
          '  ·  UTF-16 '+c.split('').map(u=>A.hex(u.charCodeAt(0))).join(' ')));
      el.append(row);
    }
    el.scrollTop=0;
  }
  function pieces(focus=0) {
    const list=ready?U.segment(source):Array.from(source);
    $('stats').textContent=(ready?list.length+' graphemes · ':'')+
      Array.from(source).length+' scalars · '+A.utf8.encode(source).length+' bytes';
    const box=$('pieces');
    box.replaceChildren();
    let position=0,chosen;
    list.forEach((s,i)=>{
      const b=button(visible(s),()=>facts(s,b));
      b.title=A.points(s);
      b.setAttribute('aria-label','Inspect '+(i+1)+' · '+b.title);
      b.dir='auto';
      box.append(b);
      if(position<=focus) chosen=b;
      position+=s.length;
    });
    if(chosen) {
      chosen.click();
      box.scrollLeft=chosen.offsetLeft-box.children[0].offsetLeft-8;
    } else $('facts').replaceChildren(node('span','Type text to inspect its characters.','mini'));
  }
  function prices() {
    const id=++seq;
    clearTimeout(timer);
    if(!worker) { $('ids').textContent='Token tables unavailable. The codec still works.'; return; }
    $('ids').textContent='Counting…';
    timer=setTimeout(()=>worker?.postMessage({op:'encode',seq:id,texts:[source,P.spell(source)]}),160);
  }
  try {
    worker=new Worker('./atlas-worker.js',{type:'module'});
    worker.onmessage=({data})=>{
      if(data.seq!==seq) return;
      if(data.error) { $('ids').textContent='Token tables unavailable. The codec still works.'; return; }
      $('ids').replaceChildren();
      for(const [model,[a,b]] of Object.entries(data.value)) {
        const group=node('details'),line=node('summary');
        line.append(node('b',model),node('span',fmt(a.length)+' text → '+fmt(b.length)+' ASCII'));
        group.append(line,node('p','Text · '+(a.join(' ')||'∅')),node('p','ASCII · '+(b.join(' ')||'∅')));
        $('ids').append(group);
      }
    };
    worker.onerror=()=>{worker=null;prices();};
  } catch {worker=null;}

  // The DOM represents both CR and CRLF as LF. Preserve untouched source spans.
  const input=$('source'),ascii=$('ascii');
  // Preserve the composer's caret while a phone moves focus to the tray filter.
  let selection=[0,0];
  function remember() {selection=[input.selectionStart,input.selectionEnd];}
  function caret(at) {
    selection=[at,at];
    input.setSelectionRange(at,at);
  }
  for(const name of ['click','keyup','select','blur','input'])
    input.addEventListener(name,()=>{if(name==='blur'||document.activeElement===input) remember();});
  function offset(i) {
    let j=0;
    while(i-- > 0 && j<source.length) j+=source.startsWith('\r\n',j)?2:1;
    return j;
  }
  const lf=s=>s.replace(/\r\n?/g,'\n');
  const enableSource=value=>{
    valid=value;
    for(const id of ['append','copyText','saveText','saveCert','inspect','copyAscii']) $(id).disabled=!value;
  };
  function setSource(s,focus=0) {
    A.safeText(s);
    enableSource(true);
    source=s;
    if(input.value!==lf(s)) {input.value=s;caret(input.value.length);}
    ascii.value=P.spell(s);
    $('length').textContent=fmt(ascii.value.length)+' ASCII bytes';
    $('exact').textContent=P.read(ascii.value)===s?'✓ Exact':'Mismatch';
    $('sourceNotice').textContent=s.includes('\r')?'Line breaks appear as LF here. The export preserves CR and CRLF.':'';
    $('readError').textContent='';
    pieces(focus);
    prices();
  }
  input.oninput=()=>{
    const a=lf(source),b=input.value;
    let i=0,j=0;
    while(i<a.length && a[i]===b[i]) i++;
    while(j<a.length-i && j<b.length-i && a[a.length-1-j]===b[b.length-1-j]) j++;
    try {
      setSource(source.slice(0,offset(i))+b.slice(i,b.length-j)+source.slice(offset(a.length-j)),offset(i));
    } catch(e) {
      enableSource(false);
      $('sourceNotice').textContent=e.message;
      $('exact').textContent='Invalid source';
      ascii.value='';
      ++seq; clearTimeout(timer);
      for(const id of ['pieces','facts','ids','length','stats']) $(id).replaceChildren();
    }
  };
  function insert(text) {
    if(!valid) {tell('Correct or clear the source first.');return;}
    const from=offset(selection[0]),to=offset(selection[1]);
    try {
      const prefix=source.slice(0,from);
      setSource(prefix+text+source.slice(to),from);
      const cursor=lf(prefix+text).length;
      caret(cursor);
      tell('Inserted '+A.points(text));
    } catch(e){tell(e.message);}
  }
  $('openFile').onclick=()=>$('loadFile').click();
  $('loadFile').onchange=async event=>{
    const file=event.target.files[0];
    if(!file) return;
    event.target.value='';
    try {
      if(file.size>3*4096) throw Error('Use a UTF-8 file of at most 4,096 UTF-16 units.');
      const bytes=await file.arrayBuffer();
      const text=new TextDecoder('utf-8',{fatal:true,ignoreBOM:true}).decode(bytes);
      setSource(text);
      tell('Opened '+fmt(bytes.byteLength)+' UTF-8 bytes');
    } catch(e){tell('File unchanged. '+e.message);}
  };
  $('clear').onclick=()=>{setSource('');input.focus();};
  $('copyText').onclick=()=>copy(source);
  $('copyAscii').onclick=()=>copy(ascii.value);
  $('saveText').onclick=()=>save('TokenLib-source.txt',source,'text/plain;charset=utf-8');
  $('saveCert').onclick=()=>certificate('text',[source]);
  $('inspect').onclick=()=>{
    try {sessionStorage.setItem('tokenlib.atlas.text',source);location.href='./atlas.html#inspect';}
    catch {tell('Allow session storage to transfer text to the Atlas.');}
  };
  ascii.oninput=()=>{
    $('exact').textContent='Edited';
    $('readError').textContent='Decode to update the composer, prices and certificate.';
    $('length').textContent=ascii.value.length+' units';
    $('saveCert').disabled=true;
  };
  $('decode').onclick=()=>{
    try {setSource(P.read(ascii.value));tell('Decoded exactly');}
    catch(e){$('readError').textContent=e.message;}
  };

  let family='Math',page=0,locales;
  const size=32,locale=$('locale'),group=$('group'),query=$('search');
  const math=Array.from('πΣ∫∞√∂∇Δ≤≥≈≠∈∉⊆⊂∪∩∀∃∧∨¬⇒↔∴∅ℝℕℤℂℚαβγλμωφθℏ±×÷−⋅∘⊗⊕⌈⌉⌊⌋');
  const scripts=Array.from(Notation.tables.sub.glyph+Notation.tables.sup.glyph);
  const asciiSet=Array.from({length:128},(_,i)=>String.fromCodePoint(i));
  for(const name of ['Math','Sub & super','ASCII','Emoji','Languages','Unicode','U+ code']) {
    const b=button(name,()=>{family=name;query.value='';redraw();});
    $('families').append(b);
  }
  for(const [i,name] of ['Main letters','Auxiliary letters','Index','Numbers','More numbers','Punctuation','Other punctuation','Name punctuation'].entries())
    group.add(new Option(name,i));
  function redraw(){page=0;tray();}
  let revision=0,allNamed,lastQuery,lastMatches;
  async function named(query,id) {
    if(!allNamed) allNamed=Array.from(U.named());
    if(!query) return allNamed;
    if(lastQuery===query) return lastMatches;
    const terms=query.toLowerCase().trim().split(/\s+/);
    const found=[];
    for(let i=0;i<allNamed.length;i++){
      if(i%8192===0) {
        await new Promise(resolve=>setTimeout(resolve,0));
        if(id!==revision) return [];
      }
      const n=allNamed[i],d=U.info(n);
      const label=[d.name,d.script,d.block,A.u(n),...d.aliases].join(' ').toLowerCase().replaceAll('_',' ');
      if(String.fromCodePoint(n)===query || terms.every(t=>label.includes(t))) found.push(n);
    }
    lastQuery=query;
    lastMatches=found;
    return found;
  }
  async function tray(){
    const id=++revision, start=page*size;
    let total;
    const lang=family==='Languages',direct=family==='U+ code';
    locale.hidden=group.hidden=!lang;
    for(const b of $('families').children) b.setAttribute('aria-pressed',String(b.textContent===family));
    query.placeholder=direct?'Example: U+1F9EA':'Name, character or U+ code';
    let options=[],note='Choose a character to insert it at the cursor.';
    if(family==='Unicode'){
      query.placeholder='Name, script, block or U+ code';
      note=ready?'All named Unicode scalars. Search a script such as Cherokee or a block such as musical symbols.':'Waiting for Unicode data.';
      if(ready) {
        $('prev').disabled=$('next').disabled=true;
        $('tray').replaceChildren();
        $('count').textContent='Searching…';
        const found=await named(query.value,id);
        if(id!==revision) return;
        total=found.length;
        options=found.slice(start,start+size).map(n=>String.fromCodePoint(n));
      }
    } else if(family==='ASCII'){
      options=asciiSet;
      note='All 128 ASCII values. Control pictures mark the underlying controls, including NUL, LF, CR and DEL.';
    } else if(family==='Math') options=math;
    else if(family==='Sub & super') {
      options=scripts; note='All 68 subscript and 300 superscript mappings from Notation Lab.';
    } else if(family==='Emoji') {
      options=U.emoji;
      note=ready?'Unicode 18 emoji entries include components and sequences. Search by name or paste an emoji.':'Waiting for Unicode data.';
    } else if(lang){
      if(locales && locale.value) {
        const key=locales.locales[+locale.value].groups[+group.value];
        options=locales.sets[key]||[];
      }
      note=locales?'CLDR exemplars from '+locales.locales.length+' locales. Lists may be empty, inherited or contain several characters.':'Locale data unavailable or loading.';
    } else {
      const digits=query.value.trim().replace(/^U\+/i,'');
      if(/^[0-9a-f]{1,6}$/i.test(digits) && A.scalar(parseInt(digits,16)))
        options=[String.fromCodePoint(parseInt(digits,16))];
      note='Enter one hexadecimal scalar up to U+10FFFF. Surrogate code points are invalid. A font may have no glyph.';
    }
    const q=family==='Unicode'?'':query.value.toLowerCase();
    const results=options.map(o=>{
      const s=typeof o==='string'?o:o.text;
      const label=typeof o==='string'?Array.from(s,c=>info(c).name).join(' + '):o.name;
      return {s,label,points:A.points(s)};
    }).filter(r=>direct||!q||r.s===query.value||(r.label+' '+r.points).toLowerCase().includes(q));
    const count=total??results.length;
    $('tray').replaceChildren();
    for(const {s,label,points} of (total===undefined?results.slice(start,start+size):results)){
      const b=button(visible(s),()=>insert(s));
      b.title=label+' · '+points;
      b.setAttribute('aria-label','Insert '+b.title);
      b.append(node('small',Array.from(s).length>1?'×'+Array.from(s).length:A.hex(cp(s))));
      $('tray').append(b);
    }
    $('count').textContent=count?(start+1)+'–'+Math.min(start+size,count)+' of '+fmt(count):'No matches';
    $('prev').disabled=!page;
    $('next').disabled=start+size>=count;
    $('trayNote').textContent=note;
  }
  $('prev').onclick=()=>{page--;tray();};
  $('next').onclick=()=>{page++;tray();};
  query.oninput=locale.onchange=group.onchange=redraw;

  const slot=$('slot'),packet=$('packet'),msg=$('message');
  let parts=[];
  function updateParts(next) {
    const total=next.reduce((n,p)=>n+(typeof p==='string'?Array.from(p).length:1),0);
    if(total>4096) throw Error('Use at most 4,096 atoms per tagged message.');
    const encoded=P.pack(next);
    parts=next;
    packet.value=encoded;
    msg.replaceChildren();
    for(const part of parts) {
      const label=typeof part==='string'?'Literal · '+P.spell(part):'Symbol #'+part+' · '+A.points(P.slotChar(part));
      msg.append(node('span',label,typeof part==='number'?'role':''));
    }
    $('atomCount').textContent=total+' atoms · '+encoded.length+' bytes';
    $('wireError').textContent='';
    $('savePacket').disabled=false;
    $('undo').disabled=!parts.length;
  }
  function change(build) {
    try {updateParts(build());}
    catch(e) {$('wireError').textContent=e.message;}
  }
  slot.oninput=()=>{
    try {$('slotCp').textContent=A.points(P.slotChar(slot.valueAsNumber));}
    catch {$('slotCp').textContent='Choose a slot from 0 to 137467.';}
  };
  $('macro').onclick=()=>change(()=>[...parts,slot.valueAsNumber]);
  $('literal').onclick=()=>change(()=>[...parts,P.slotChar(slot.valueAsNumber)]);
  $('append').onclick=()=>{if(source) change(()=>[...parts,source]);else tell('Compose text first.');};
  $('undo').onclick=()=>updateParts(parts.slice(0,-1));
  $('reset').onclick=()=>updateParts([]);
  $('restore').onclick=()=>change(()=>P.unpack(packet.value));
  $('copyPacket').onclick=()=>copy(packet.value);
  $('savePacket').onclick=()=>certificate('tagged',parts);
  packet.oninput=()=>{
    $('savePacket').disabled=true;
    $('wireError').textContent='Restore parts before exporting the edited message.';
  };
  slot.oninput();
  updateParts([82,P.slotChar(82)]);
  setSource(input.value);
  caret(source.length);
  tray();
  U.load().then(()=>{ready=true;if(valid) pieces();redraw();}).catch(()=>{
    tell('Unicode data unavailable. Showing individual scalars.');
  });
  fetch('./language-data.json').then(r=>r.json()).then(data=>{
    if(data.unicode!==U.version) throw Error('Version mismatch');
    locales=languageIndex(data);
    locales.locales.sort((a,b)=>a.label.localeCompare(b.label,'en'));
    locales.locales.forEach(({label,code},i)=>locale.add(new Option(label+' · '+code,i,false,code==='es-MX')));
    if(family==='Languages') redraw();
  }).catch(()=>{if(family==='Languages') tray();});
})();
