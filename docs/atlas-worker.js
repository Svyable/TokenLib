// SPDX-License-Identifier: 0BSD
// All user strings stay in the browser. No remote inference or special-token parsing.
import './lexicon-core.js';
import * as wasm from './data/tiktoken_bg.js';
const encoders = new Map();
const bytes = new TextEncoder();
const strict = new TextDecoder('utf-8', {fatal:true,ignoreBOM:true});
const hex = data => Array.from(data, v=>v.toString(16).padStart(2,'0')).join(' ').toUpperCase();
const names = ['o200k_base','cl100k_base'];
const load = async url => {
  const r = await fetch('./data/'+url);
  if (!r.ok) throw Error('Could not load '+url);
  return r;
};
const ready = (async()=>{
  const source = await (await load('tiktoken_bg.wasm')).arrayBuffer();
  const {instance}=await WebAssembly.instantiate(source,{'./tiktoken_bg.js':wasm});
  wasm.__wbg_set_wasm(instance.exports);
  await Promise.all(names.map(async name=>{
    const cfg=await (await load(name+'.json')).json();
    const enc=new wasm.Tiktoken(cfg.bpe_ranks, cfg.special_tokens, cfg.pat_str);
    encoders.set(name,{enc,cfg});
  }));
})();
// Handle a load error through the individual request channel.
ready.catch(()=>{});
function inspect(enc, text) {
  const ids=enc.encode_ordinary(text);
  const raw=bytes.encode(text);
  let at=0;
  const tokens=Array.from(ids,id=>{
    const piece=enc.decode_single_token_bytes(id);
    const start=at;
    for (const b of piece) if (raw[at++] !== b) throw Error('Byte round trip failed');
    let string=null;
    try { string=strict.decode(piece); } catch { /* partial UTF-8 is expected */ }
    return {id,start,end:at,hex:hex(piece),text:string};
  });
  if(at!==raw.length) throw Error('Incomplete byte coverage');
  return tokens;
}
function inventory(model) {
  if (model.rows) return model.rows;
  const {bpe_ranks:ranks,special_tokens:special}=model.cfg;
  const rows=ranks.slice(4).split(' ').map((encoded,id)=>{
    const b=Uint8Array.from(atob(encoded),c=>c.charCodeAt(0));
    let text=null;
    try { text=strict.decode(b); } catch { /* byte fragment */ }
    return {id,text,encoded};
  });
  for(const [text,id] of Object.entries(special)) rows.push({id,text,special:true});
  return model.rows=rows;
}
function lookup({name,query,offset,limit}) {
  const model=encoders.get(name),rows=inventory(model);
  let hits=rows;
  if(query) {
    if(/^#\d+$/.test(query)) hits=rows.filter(r=>r.id===Number(query.slice(1)));
    else if(/^hex:/i.test(query)) {
      const q=query.slice(4).replaceAll(' ','');
      if (!/^([a-f\d]{2})+$/i.test(q)) throw Error('Use whole byte pairs, for example hex:F0 9F.');
      const target=btoa(String.fromCharCode(...q.match(/../g).map(v=>parseInt(v,16))));
      hits=rows.filter(r=>r.encoded===target);
    } else hits=rows.filter(r=>r.text!==null && r.text.includes(query));
  }
  return {size:rows.length,total:hits.length,offset,items:hits.slice(offset,offset+limit).map(r=>({
    id:r.id,text:r.text,special:!!r.special,hex:r.special?'':hex(model.enc.decode_single_token_bytes(r.id))
  }))};
}
self.onmessage=async({data})=>{
  const {seq,op}=data;
  try{
    await ready;
    let value;
    if(op==='bpe') value=Lexicon.bpe(data.text,encoders);
    else if(op==='lookup') value=lookup(data);
    else if(op==='inspect') {
      value=Object.fromEntries(names.map(name=>{
        const {enc}=encoders.get(name);
        const tokens=inspect(enc,data.text);
        const counts=data.forms.map(s=>enc.encode_ordinary(s).length);
        const prefix=data.prefixes.map(s=>enc.encode_ordinary(s).length);
        return [name,{tokens,counts,prefix}];
      }));
    } else if(op==='encode') {
      value=Object.fromEntries(names.map(name=>[name,
        data.texts.map(s=>Array.from(encoders.get(name).enc.encode_ordinary(s)))]));
    } else throw Error('Unexpected operation');
    postMessage({op,seq,value});
  } catch(e) { postMessage({op,seq,error:e.message||'Tokenizer unavailable'}); }
};
