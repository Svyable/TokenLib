// SPDX-License-Identifier: 0BSD
'use strict';
(() => {
const $=id=>document.getElementById(id), U=UnicodeData;
const {safeText,utf8,hex,u,points,scalar,spans,cut,privateSlot,overlay}=Atlas;
const names=['o200k_base','cl100k_base'], fmt=n=>n.toLocaleString('en-US');
const make=(tag,s,cls)=>{
  const e=document.createElement(tag);
  if(s!==undefined)e.textContent=s;
  if(cls)e.className=cls;
  return e;
};
function btn(s,fn,cls) {
  const b=make('button',s,cls);b.addEventListener('click',fn);return b;
}
function delayed(fn,ms=130){let t;return (...args)=>{clearTimeout(t);t=setTimeout(()=>fn(...args),ms);};}
let timer;
function tell(s) {
  $('toast').textContent=s;
  clearTimeout(timer);
  timer=setTimeout(()=>$('toast').textContent='',3500);
}
async function copy(s) {
  try { await navigator.clipboard.writeText(s); tell('Copied'); }
  catch { window.prompt('Select and copy this text',s); }
}
function download(filename,text,type='application/json') {
  const a=make('a');a.href=URL.createObjectURL(new Blob([text],{type}));a.download=filename;
  document.body.append(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(a.href),10000);
}
const display=s=>s===null?'Partial UTF-8':s===''?'∅':s.replaceAll(' ','␠').replace(/[\p{Cc}\p{Cf}\p{Zl}\p{Zp}]/gu,c=>({
  '\n':'↵','\t':'⇥','\r':'CR','\u200d':'ZWJ','\u200b':'ZWSP','\u200c':'ZWNJ'
}[c]||'['+u(c.codePointAt(0))+']'));
const bytesOf=s=>Array.from(utf8.encode(s),b=>hex(b,2)).join(' ');
const clip=(s,n=80)=>Array.from(s).length<=n?s:Array.from(s).slice(0,n).join('')+'…';
const glyph=s=>s.length>1 && U.segment(s).length===1 && /\p{Extended_Pictographic}/u.test(s) ? s :
  /^\p{M}/u.test(s)?'◌'+s:display(s);
const facts=(root,rows)=>{
  const dl=make('dl');
  for(const [k,v] of rows){if(v!==undefined && v!=='')dl.append(make('dt',k),make('dd',v));}
  root.append(dl);
};
let seq=0,failed=false;
const waiting=new Map();
const worker=new Worker('./atlas-worker.js',{type:'module'});
worker.onmessage=({data:{seq,value,error}})=>{
  const p=waiting.get(seq); if(!p)return;
  waiting.delete(seq);if(error)p.reject(Error(error));else p.resolve(value);
};
worker.onerror=()=>{
  failed=true;$('workerError').textContent='Tokenizer unavailable. Reload with support for WebAssembly and module workers.';
  for(const p of waiting.values())p.reject(Error('Tokenizer unavailable.'));
  waiting.clear();
};
function request(op,args) {
  return new Promise((resolve,reject)=>{
    if(failed)return reject(Error('Tokenizer unavailable.'));
    waiting.set(++seq,{resolve,reject});
    worker.postMessage({op,seq,...args});
  });
}
const dataReady=U.load();
let current,selected,byteOffset=0,inspectRev=0,verbatim=null;
const examples=[['Scientist','👩‍🔬'],['In context','A👩‍🔬!'],['Family','👨‍👩‍👧‍👦'],['Accents','é e\u0301'],['Flags','🇲🇽🇯🇵'],
 ['Scripts','क्षि தமிழ் 中文 مرحبا'],['Invisible','A\u200BB\u00A0C'],['Math','∀x ∈ ℝ, x² ≥ 0'],['Skin tone','🧑🏽‍🚀'],['Spaces','hello hello'],['Your keycap','8️⃣2️⃣']];
function showText(s) {
  $('text').value=s;
  verbatim=$('text').value===s ? null : s;
  if(location.hash!=='#inspect')location.hash='inspect';
  else inspect();
  $('text').scrollIntoView({block:'center'});
}
for(const [label,s] of examples)$('samples').append(btn(label,()=>showText(s)));
try {
  const raw = sessionStorage.getItem('tokenlib.atlas.text');
  sessionStorage.removeItem('tokenlib.atlas.text');
  if(raw!==null){
    $('text').value=safeText(raw);
    verbatim=$('text').value===raw ? null : raw;
  }
} catch { /* The inspector still works without transfers between tools. */ }
$('toNotation').onclick=()=>{
  try {
    sessionStorage.setItem('tokenlib.notation.text',safeText(verbatim??$('text').value));
    location.href='./notation.html';
  } catch (e) {tell(e.message);}
};
$('clearText').onclick=()=>{showText('');$('text').focus();};
const scheduleInspect=delayed(()=>inspect());
$('text').oninput=()=>{verbatim=null;inspectRev++;$('anatomy').hidden=true;scheduleInspect();};
async function inspect() {
  const rev=++inspectRev;
  $('anatomy').hidden=true;
  const info=$('inspectStatus');
  info.textContent='Reading bytes and token tables…';
  try {
    const text=safeText(verbatim??$('text').value);
    if(!text){info.textContent='Type or paste a string to begin.';return;}
    await dataReady;
    if(rev!==inspectRev)return;
    const graphemes=spans(U.segment(text)),chars=spans(Array.from(text));
    const forms=['NFC','NFD','NFKC','NFKD'].map(name=>({name,text:text.normalize(name)}));
    const prefixes=[];
    let part='';
    if(graphemes.length<=100 && text.length<=500)for(const g of graphemes) prefixes.push(part+=g.text);
    const models=await request('inspect',{text,forms:forms.map(f=>f.text),prefixes});
    if(rev!==inspectRev)return;
    const bytes=utf8.encode(text);
    current={text,graphemes,chars,forms,bytes,models};
    let device='';
    if(typeof Intl.Segmenter==='function') {
      const segments=Array.from(new Intl.Segmenter('und',{granularity:'grapheme'}).segment(text),x=>x.segment);
      device=segments.length===graphemes.length && segments.every((s,i)=>s===graphemes[i].text)
        ? 'Your browser agrees on the grapheme boundaries.' : 'Your browser segments differently ('+segments.length+' clusters).';
    }
    info.textContent=[verbatim!==null?'Original CR units retained until you edit.':'','Unicode 18.0.',device].join(' ').trim();
    const meters=$('meters');meters.replaceChildren();
    for(const [l,n] of [['Graphemes',graphemes.length],['Code points',chars.length],['UTF-16 units',text.length],
      ['UTF-8 bytes',bytes.length],...names.map(k=>[k,models[k].tokens.length])]){
      const cell=make('div');cell.append(make('b',fmt(n)),make('span',l));meters.append(cell);
    }
    $('anatomy').hidden=false;
    const focus=graphemes.find(g=>g.end-g.start>1)||graphemes[0];
    selected={...focus,kind:'Grapheme'};byteOffset=24*Math.floor(focus.start/24);
    renderMatrix();renderPick();renderBudget();
    $('forms').replaceChildren(...forms.map(({name,text:s},i)=>{
      const b=btn('',()=>showText(s));
      b.append(make('b',name),make('bdi',s===text?'Unchanged':clip(display(s),24)),
        make('small',names.map(k=>models[k].counts[i]).join(' / ')+' tokens'));
      return b;
    }));
    $('meaning').textContent='Here the same text takes '+names.map(k=>models[k].tokens.length+' tokens in '+k).join(' and ')+'.';
  }catch(e){if(rev===inspectRev)info.textContent=e.message;}
}
function renderMatrix(){
  const {graphemes,chars,bytes,models}=current;
  const start=byteOffset,end=Math.min(bytes.length,start+24);
  const m=$('matrix'),grid=make('div',undefined,'sheet');
  m.replaceChildren(grid);
  grid.style.setProperty('--n',end-start);
  grid.style.minWidth=(94+(end-start)*46)+'px';
  const lines=[['Grapheme',graphemes],['Scalar',chars],
    ['Byte',Array.from(bytes.slice(start,end),(b,i)=>({start:start+i,end:start+i+1,hex:hex(b,2),text:null}))],
    ...names.map(k=>[k,models[k].tokens])];
  lines.forEach(([kind,segments],j)=>{
    const row=make('div',undefined,'strand r'+j);row.append(make('span',kind,'axis'));
    for(const seg of segments){
      if(seg.end<=start||seg.start>=end)continue;
      const name=seg.id!==undefined?'#'+seg.id:j===2?seg.hex:j===1?u(seg.text.codePointAt(0)):clip(glyph(seg.text),35);
      const b=btn((seg.start<start?'‹':'')+name+(seg.end>end?'›':''),()=>{
        selected={...seg,kind};highlight();renderPick();
      });
      b.style.gridColumn=(2+Math.max(start,seg.start)-start)+' / span '+(Math.min(end,seg.end)-Math.max(start,seg.start));
      b.title=kind+' '+name+' · bytes ['+seg.start+', '+seg.end+')';
      b.setAttribute('aria-label',b.title);b.dataset.start=seg.start;b.dataset.end=seg.end;
      row.append(b);
    }
    grid.append(row);
  });
  highlight();
  $('earlier').disabled=start===0;$('later').disabled=end===bytes.length;
  $('byteRange').textContent='Bytes '+(start+1)+'–'+end+' of '+bytes.length;
}
function highlight(){
  for(const b of $('matrix').querySelectorAll('button')){
    b.classList.toggle('hit',+b.dataset.start<selected.end&&selected.start<+b.dataset.end);
    b.setAttribute('aria-pressed',String(+b.dataset.start===selected.start&&+b.dataset.end===selected.end&&b.parentNode.firstChild.textContent===selected.kind));
  }
}
function changePage(delta){
  byteOffset+=delta;
  selected={...current.graphemes.find(g=>g.end>byteOffset),kind:'Grapheme'};
  renderMatrix();renderPick();$('matrix').scrollLeft=0;
}
$('earlier').onclick=()=>changePage(-24);$('later').onclick=()=>changePage(24);
function renderPick(){
  const {start,end,kind}=selected;
  const {chars,bytes,graphemes,models}=current;
  const overlaps=s=>s.start<end&&s.end>start;
  const clusters=graphemes.filter(overlaps),affected=chars.filter(overlaps);
  const exact=affected[0].start===start&&affected.at(-1).end===end;
  const raw=affected.map(c=>c.text).join('');
  const host=$('pick');host.replaceChildren();
  host.append(make('h3',kind+(selected.id!==undefined?' #'+selected.id:'')+' · bytes ['+start+', '+end+')'));
  const emoji=exact&&U.emoji.find(e=>e.text===raw);
  const rows=[['Text',exact?clip(glyph(raw),60):'Partial UTF-8 · touches '+clip(glyph(raw),60)],
    ['Emoji',emoji ? emoji.name : undefined],
    ['Hex',Array.from(bytes.slice(start,end),n=>hex(n,2)).join(' ')],
    ['UTF-16',Array.from({length:raw.length},(_,i)=>hex(raw.charCodeAt(i))).join(' ')]];
  for(const k of names)rows.push([k,models[k].tokens.filter(overlaps).map(t=>'#'+t.id).join(' · ')]);
  facts(host,rows);
  const cpList=make('div',undefined,'cpList');
  for(const {text} of affected) {
    const n=text.codePointAt(0),r=U.info(n);
    cpList.append(btn(u(n)+' · '+r.name+' · '+r.script+' / '+r.category,()=>jump(n)));
  }
  host.append(cpList);
  if(!exact)host.append(make('p','This byte range cannot stand alone as text. Copy and Invent use the full surrounding grapheme(s). UTF-16 above shows the touched scalars.'));
  const picked=exact?raw:clusters.map(c=>c.text).join('');
  if(exact){
    const comparison=make('p','Checking the selection in isolation…','muted');
    host.append(comparison);
    request('encode',{texts:[raw]}).then(ids=>{
      if(!comparison.isConnected)return;
      const counts=names.map(k=>ids[k][0].length+' alone / '+models[k].tokens.filter(overlaps).length+' touching the selection in '+k);
      comparison.textContent=counts.join(' · ')+'. Neighbors can change which IDs appear.';
    }).catch(e=>{comparison.textContent=e.message;});
  }
  $('copyPick').onclick=()=>copy(picked);$('usePick').onclick=()=>invent(picked);
}
function renderBudget(){
  const b=$('budget').valueAsNumber,d=$('cuts');
  d.replaceChildren();
  if(!current||!Number.isInteger(b)||b<0||b>20000){d.textContent='Choose 0–20000 tokens.';return;}
  const {graphemes,models,bytes}=current;
  const streams=names.map(k=>models[k].tokens);
  const summarize=k=>k+(k===1?' byte · ':' bytes · ')+(k?clip(display(new TextDecoder('utf-8',{ignoreBOM:true}).decode(bytes.slice(0,k))),28):'empty');
  const lines=names.map((name,i)=>[name,summarize(cut(graphemes,[streams[i]],b))]);
  lines.push(['Both streams',summarize(cut(graphemes,streams,b))]);
  let re=0;
  const costs=names.map(k=>models[k].prefix);
  if(costs[0].length) {
    graphemes.forEach((g,i)=>{if(costs.every(a=>a[i]<=b))re=g.end;});
    lines.push(['Re-encode both',summarize(re)]);
  }else lines.push(['Re-encode both','Use ≤100 graphemes and ≤500 UTF-16 units for this comparison.']);
  facts(d,lines);
}
$('budget').oninput=renderBudget;
$('probe').onclick=()=>invent(current.text);
const provenance={unicode:'18.0.0',implementation:'tiktoken npm 1.0.22',policy:'ordinary, no special tokens, raw text',offsets:'zero-based half-open UTF-8 bytes'};
$('saveTrace').onclick=()=>download('TokenLib-trace.json',JSON.stringify({schema:'TokenLib.Trace.1',...provenance,...current,bytes:bytesOf(current.text)},null,2));
let browseRev=0,recordRev=0,offset=0,limit=48,total=0,cache;
const kind=()=>$('kind').value;
function initFilters(){
  const type=kind(),coding=names.includes(type),emoji=type==='emoji';
  $('filterWrap').hidden=coding;
  const select=$('filter');
  select.replaceChildren(new Option(emoji?'All groups':'All code points',''));
  if(emoji)for(const group of new Set(U.emoji.map(e=>e.group)))select.add(new Option(group,group));
  else if(!coding)for(const [i,b] of U.blocks.entries())select.add(new Option(b.name,String(i)));
  $('lookup').value='';
  $('lookup').placeholder=coding?'#28823, text or hex:F0 9F':emoji?'scientist, flag or 👩‍🔬':'U+1F9EC, snowman, script or 字';
  $('lookupHelp').textContent=coding?'Use # for an exact ID. Text is literal and case sensitive, including spaces. Hex searches a whole byte piece.':
    emoji?'Fully qualified emoji and components, including joined sequences.':
    'Jump to any U+ position. Search names, scripts, blocks and aliases. Blank squares may mean your font lacks a glyph.';
  const presets=coding?['#0','#102','hex:F0 9F',' hello','<|endoftext|>']:emoji?['scientist','family','flag','skin tone']:['U+0000','U+200D','U+E000','U+1F600','snowman','Tamil','infinity'];
  $('shortcuts').replaceChildren(...presets.map(q=>btn(display(q),()=>{$('lookup').value=q;select.selectedIndex=0;browse();})));
}
function jump(n){
  $('kind').value='unicode';initFilters();$('lookup').value=u(n);
  if(location.hash==='#browse')browse();else location.hash='browse';
}
function cpItem(cp) {
  const r=U.info(cp);
  return {...r,text:scalar(cp)?String.fromCodePoint(cp):null,label:u(cp)};
}
const pages=['prevPage','prevBottom','nextPage','nextBottom'];
for (const id of pages) $(id).onclick=()=>{
  browse(offset+(id.startsWith('prev')?-limit:limit));
  if(id.endsWith('Bottom'))$('count').scrollIntoView({block:'center'});
};
function randomIndex(n){return Math.floor(Math.random()*n);}
$('random').onclick=()=>{
  if(kind()==='unicode') {const a=Array.from(U.named());jump(a[randomIndex(a.length)]);}
  else if(total>0)browse(randomIndex(total));
};
$('kind').onchange=()=>{initFilters();browse();};
$('filter').onchange=()=>browse();
$('lookup').oninput=delayed(()=>browse());

async function searchUnicode(q,filter,rev) {
  const key=JSON.stringify([q,filter]);
  if(cache?.key===key)return cache.results;
  const results=[],parts=q.toUpperCase().split(/\s+/);
  let seen=0;
  function* pool(){
    if(filter){
      const {start,end}=U.blocks[+filter];
      for(let i=start;i<=end;i++)yield i;
    }else{
      for(let i=0;i<32;i++)yield i;
      for(let i=127;i<160;i++)yield i;
      yield* U.named();
    }
  }
  for(const cp of pool()) {
    if(++seen%10000===0){
      await new Promise(resolve=>setTimeout(resolve,0));
      if(rev!==browseRev)return [];
    }
    const r=U.info(cp);
    const hay=[r.name,r.script,r.block,...r.aliases].join(' ').toUpperCase().replaceAll('_',' ');
    if(parts.every(p=>hay.includes(p)))results.push(cp);
  }
  cache={key,results};return results;
}
async function browse(start=null) {
  const rev=++browseRev,type=kind(),filter=$('filter').value,raw=$('lookup').value,q=raw.trim();
  $('record').classList.toggle('direct',type==='unicode' && (/^U\+[0-9a-f]{1,6}$/i.test(q)||Array.from(raw).length===1) || names.includes(type)&&(/^#\d+$/.test(raw)||/^hex:/i.test(raw)));
  recordRev++;$('record').replaceChildren();$('tiles').replaceChildren();
  $('count').textContent='Searching…';pages.forEach(id=>$(id).disabled=true);
  let items=[],base=0,n=0,cursor=Math.max(0,start);
  try{
    if(type==='unicode'){
      const block=U.blocks[filter];
      const direct=/^U\+([\dA-F]{1,6})$/i.exec(q);
      const literal=Array.from(raw).length===1;
      if(direct||literal||raw===''){
        base=block?.start??0;
        n=(block?.end??0x10ffff)-base+1;
        if(start===null&&!block&&raw==='')cursor=48;
        if(direct||literal){
          const cp=direct?parseInt(direct[1],16):raw.codePointAt(0);
          if(cp>0x10ffff)throw Error('Highest code point is U+10FFFF.');
          n=0x110000;base=0;
          if(start===null)cursor=cp;
        }
        items=Array.from({length:Math.min(limit,n-cursor)},(_,i)=>cpItem(base+cursor+i));
      }else{
        const result=await searchUnicode(q,filter,rev);
        if(rev!==browseRev)return;
        n=result.length;items=result.slice(cursor,cursor+limit).map(cpItem);
      }
    }else if(type==='emoji'){
      const hits=U.emoji.filter(e=>(!filter||e.group===filter)&&(!q||e.name.toLowerCase().includes(q.toLowerCase())||e.text===q));
      n=hits.length;
      items=hits.slice(cursor,cursor+limit).map(e=>({...e,label:clip(e.name,22)}));
    }else{
      const hit=await request('lookup',{name:type,query:raw,offset:cursor,limit});
      n=hit.total;items=hit.items.map(t=>({...t,label:'#'+t.id,name:t.special?'Special entry':t.text===null?'Byte fragment':'Vocabulary entry'}));
    }
    if(rev!==browseRev)return;
    total=n;offset=cursor;
    $('count').textContent=items.length?fmt(offset+1)+'–'+fmt(offset+items.length)+' of '+fmt(n):'No matching entries';
    for(const id of pages)$(id).disabled=id.startsWith('prev')?offset===0:offset+limit>=n;
    for(const r of items) {
      const b=btn('',()=>selectEntry(r,b,true));
      const symbol=r.status==='surrogate'?'×':r.text===null?'◫':r.status==='unassigned'||r.status==='noncharacter'?'·':glyph(r.text);
      const v=make('bdi',clip(symbol,18));
      if(Array.from(symbol).length>3&&(!r.group||r.text===null))v.className='long';
      b.append(v,make('span',r.label));b.title=r.label+' · '+r.name;
      b.setAttribute('aria-label',b.title);$('tiles').append(b);
    }
    if(items.length)selectEntry(items[0],$('tiles').firstChild,false);
    else $('record').textContent='Try another query or collection.';
  }catch(e){if(rev===browseRev)$('count').textContent=e.message;}
}
async function selectEntry(r,button,scroll){
  const rev=++recordRev,d=$('record'),s=r.text;
  for(const b of $('tiles').children)b.setAttribute('aria-pressed',String(b===button));
  d.replaceChildren(make('div',r.group||r.status||kind(),'kicker'),
    make('bdi',s===null?'—':clip(glyph(s),32),'specimen'),make('h3',r.name));
  const details=[];
  if(r.id!==undefined)details.push(['ID',r.label],['Stored bytes',r.hex||'Special control']);
  if(r.cp!==undefined)details.push(['Code',r.label],['Block',r.block],['Script',r.script],['Category',r.category],['Aliases',r.aliases.join(' · ')]);
  if(s!==null&&!r.special) {
    if(r.cp===undefined)details.push(['Scalars',points(s)]);
    if(r.id===undefined)details.push(['UTF-8',bytesOf(s)]);
  }
  facts(d,details);
  if(scroll&&matchMedia('(max-width:800px)').matches){d.focus({preventScroll:true});d.scrollIntoView({block:'start'});}
  if(s===null){d.append(make('p',r.id===undefined?'A surrogate is a UTF-16 unit, never a standalone Unicode scalar.':'This byte piece requires neighboring bytes. It cannot be inserted alone as valid text.'));
    d.append(btn('Back to grid',()=>{button.focus();button.scrollIntoView({block:'center'});}));return;}
  if(r.special)d.append(make('p','This is a special vocabulary entry. Inspect reads its spelling as ordinary text.'));
  const actions=make('div',undefined,'sample');
  actions.append(btn('Inspect',()=>showText(s),'primary'),btn('Append',()=>showText((verbatim??$('text').value)+s)),
    btn('Copy',()=>copy(s)),btn('Invent',()=>invent(s)));
  if(scroll||matchMedia('(max-width:800px)').matches)actions.append(btn('Back to grid',()=>{button.focus();button.scrollIntoView({block:'center'});}));
  d.append(actions);
  try{
    const ids=await request('encode',{texts:[s]});
    if(rev===recordRev){
      d.append(make('p','In isolation · ordinary text','muted'));
      facts(d,names.map(k=>[k,ids[k][0].map(i=>'#'+i).join(' ')]));
    }
  }catch(e){if(rev===recordRev)d.append(make('p',e.message));}
}

const fields=['alias','definitionText','yes','no','hold','truth','corpus'];
const strokes=[],canvas=$('sketch'),ctx=canvas.getContext('2d');
let active=null;
function point(e){
  const r=canvas.getBoundingClientRect();
  return [e.clientX-r.left,e.clientY-r.top].map((v,i)=>Math.round(Math.min(512,Math.max(0,512*v/(i?r.height:r.width)))));
}
function draw(){
  ctx.clearRect(0,0,512,512);
  ctx.lineWidth=14;ctx.lineCap='round';ctx.lineJoin='round';ctx.strokeStyle='#164e41';
  for(const s of strokes){
    ctx.beginPath();ctx.moveTo(...s[0]);
    for(const pt of s)ctx.lineTo(...pt);
    ctx.stroke();
  }
}
canvas.onpointerdown=e=>{
  if(active!==null)return;
  canvas.setPointerCapture(e.pointerId);active=e.pointerId;strokes.push([point(e)]);draw();
};
canvas.onpointermove=e=>{if(e.pointerId===active){strokes.at(-1).push(point(e));draw();}};
canvas.onlostpointercapture=e=>{if(e.pointerId===active)active=null;};
$('erase').onclick=()=>{strokes.length=0;active=null;draw();};
$('undo').onclick=()=>{strokes.pop();active=null;draw();};
$('svg').onclick=()=>{
  if(!strokes.length)return tell('Draw a shape first.');
  const paths=strokes.map(s=>'<polyline points="'+[s[0],...s].map(p=>p.join(',')).join(' ')+'"/>').join('');
  download('TokenLib-glyph.svg','<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 512 512" fill="none" stroke="#164e41" stroke-width="14" stroke-linecap="round" stroke-linejoin="round">'+paths+'</svg>','image/svg+xml');
};
function resetIdea(sample){
  const surface=sample?'⟦3∧⟧':'';
  const values=sample?['TRILOCK','Only the full set of three distinct objects reaches the target. Every proper subset falls short.',
    'A, B and C each supply 1 unit. Target 3.\nA supplies 2, B supplies 3 and C supplies 4. Target 8.',
    'A, B and C each supply 1 unit. Target 2.\nA supplies 5, B supplies 1 and C supplies 1. Target 5.',
    'A supplies 3, B supplies 3 and C supplies 2. Target 7.','Yes',surface+' '+surface+' '+surface]:['','','','','','Yes',''];
  fields.forEach((id,i)=>$(id).value=values[i]);
  dirty=false;
  $('surface').value=surface;
  $('erase').click();
}
function invent(s){
  if(!s)return;
  if(/[\r\n]/.test(s)||s.length>256)return tell('Choose a single line of up to 256 units.');
  if(dirty&&!confirm('Replace the draft surface and sample text? Your definition and sketch will remain.'))return;
  if(!dirty)resetIdea(false);
  dirty=true;
  $('surface').value=s;$('corpus').value=s+' '+s;
  if(location.hash==='#studio')simulate();else location.hash='studio';
}
$('applySlot').onclick=()=>{
  try{
    const s=String.fromCodePoint(privateSlot($('slot').valueAsNumber));
    if($('corpus').value===Array(3).fill($('surface').value).join(' '))$('corpus').value=[s,s,s].join(' ');
    dirty=true;$('surface').value=s;simulate();
  }catch(e){tell(e.message);}
};
let ideaRev=0,lastSimulation;
function draft() {
  const s=safeText($('surface').value,256);
  if(!s||/[\r\n]/.test(s))throw Error('Enter a nonempty symbol or sequence.');
  return {surface:s,codePoints:points(s),utf8:bytesOf(s),fallback:$('alias').value.trim(),
    definition:$('definitionText').value.trim(),positive:lines('yes'),negative:lines('no'),
    evaluation:{text:$('hold').value.trim(),expected:$('truth').value},corpus:safeText($('corpus').value,2048)};
}
const lines=id=>$(id).value.split('\n').map(s=>s.trim()).filter(Boolean);
async function simulate() {
  const rev=++ideaRev, box=$('idea'),impact=$('impact');
  lastSimulation=null;box.replaceChildren();impact.replaceChildren();
  $('ideaError').textContent='';
  try{
    const d=draft(),s=d.surface;
    await dataReady;
    const meta=Array.from(s,c=>U.info(c.codePointAt(0)));
    const warnings=[];
    if(meta.some(r=>r.status!=='assigned'))warnings.push('Includes '+Array.from(new Set(meta.map(r=>r.status))).join(', ')+'. Check font support and fallback.');
    if(meta.some(r=>r.category==='Cf'||r.category==='Cc'))warnings.push('Contains invisible or control characters. Check the exact code points.');
    if(s.normalize('NFKC')!==s)warnings.push('NFKC changes this to '+clip(display(s.normalize('NFKC')))+'.');
    if(rev!==ideaRev)return;
    facts(box,[['Surface',glyph(s)],['Scalars',d.codePoints],['UTF-8',d.utf8],['Graphemes',U.segment(s).length]]);
    for(const w of warnings)box.append(make('p',w,'warning'));
    const ids=await request('encode',{texts:[s,d.corpus]});
    if(rev!==ideaRev)return;
    const version={};
    for(const k of names){
      const [phrase,old]=ids[k], {stream,saved}=overlay(old,[phrase]);
      version[k]={phrase,old,stream,saved};
      const block=make('div',undefined,'measure');
      block.append(make('strong',k),make('p',phrase.length===1?'Already one ordinary ID · #'+phrase[0]:'Proposed rule · '+phrase.map(n=>'#'+n).join(' + ')),
        make('b',old.length+' → '+stream.length+' symbols · '+saved+' saved'));
      impact.append(block);
    }
    lastSimulation={version,s,corpus:d.corpus,warnings};
  }catch(e){if(rev===ideaRev)$('ideaError').textContent=e.message;}
}
const updateIdea=delayed(simulate);
for(const id of ['surface','corpus'])$(id).oninput=()=>{ideaRev++;lastSimulation=null;updateIdea();};
$('sampleIdea').onclick=()=>{if(confirm('Replace this draft and sketch with the TRILOCK example?')){resetIdea(true);simulate();}};
$('newIdea').onclick=()=>{if(confirm('Clear the draft and sketch?')){resetIdea(false);simulate();}};
let dirty=false;
$('studio').addEventListener('input',()=>dirty=true);
canvas.addEventListener('pointerdown',()=>dirty=true);
function recipe() {
  const d=draft();
  if(!d.fallback||!d.definition||!d.positive.length||!d.negative.length||!d.evaluation.text)
    throw Error('Add a fallback name, meaning, positive and negative examples and a held-out test.');
  const unique=new Set([...d.positive,...d.negative,d.evaluation.text].map(s=>s.normalize('NFKC').toLowerCase()));
  if(unique.size!==d.positive.length+d.negative.length+1)throw Error('Keep the examples and held-out test distinct, including after normalization.');
  return d;
}
const promptFor=(d,example,taught)=>
  'Does the symbol '+JSON.stringify(d.surface)+' apply to this example? Answer Yes or No.'+
  (taught?'\nDefinition\n'+d.definition:'')+'\nExample\n'+example;
function attempt(f){
  try{$('ideaError').textContent='';f(recipe());}catch(e){$('ideaError').textContent=e.message;}
}
$('spec').onclick=()=>attempt(d=>{
  if(!lastSimulation||d.surface!==lastSimulation.s||d.corpus!==lastSimulation.corpus)throw Error('Wait for both measurements, then retry.');
  download('TokenLib-proposal.json',JSON.stringify({schema:'TokenLib.Proposal.1',status:'local proposal',...provenance,...d,
    sketch:{viewBox:[0,0,512,512],strokes},measurements:lastSimulation.version,warnings:lastSimulation.warnings},null,2));
});
$('jsonl').onclick=()=>attempt(d=>{
  const rows=[];
  for(const [label,examples] of [['Yes',d.positive],['No',d.negative]]) for(const example of examples)
    rows.push(JSON.stringify({messages:[{role:'user',content:promptFor(d,example,false)},{role:'assistant',content:label}]}));
  download('TokenLib-examples.jsonl',rows.join('\n')+'\n','application/x-ndjson');
});
$('copyTest').onclick=()=>attempt(d=>copy(promptFor(d,d.evaluation.text,false)));
$('copyTeach').onclick=()=>attempt(d=>copy(promptFor(d,d.evaluation.text,true)));
const openMap=costMap({U,$,make,btn,fmt,glyph,u,showText});
function navigate(){
  if(location.hash==='#sources'){$('sources').open=true;$('sources').scrollIntoView();if(!current)inspect();return;}
  const view=['#browse','#studio','#map'].includes(location.hash)?location.hash.slice(1):'inspect';
  for(const section of document.querySelectorAll('.view'))section.hidden=section.id!==view;
  for(const a of document.querySelectorAll('[data-view]')){
    if(a.dataset.view===view)a.setAttribute('aria-current','page');else a.removeAttribute('aria-current');
  }
  if(view==='inspect')inspect();else if(view==='browse')browse();else if(view==='map')openMap();else simulate();
  if(location.hash)document.querySelector('.tabs').scrollIntoView();
}
resetIdea(true);
dataReady.then(()=>{
  $('loading').hidden=true; initFilters();navigate();window.addEventListener('hashchange',navigate);
}).catch(e=>{$('loading').textContent='Unicode tables unavailable. '+e.message;});
})();
