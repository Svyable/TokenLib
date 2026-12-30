// SPDX-License-Identifier: 0BSD
// Enumerate isolated strings once in CI. Never send inspection data off the device.
import { readFileSync, writeFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import assert from 'node:assert/strict';
import { Tiktoken } from 'tiktoken/lite';
const path = file => new URL('../docs/data/' + file, import.meta.url);
const read = file => JSON.parse(readFileSync(path(file)));
const unicode = read('unicode.json'), manifest = read('tokenizers.json');
const names = ['o200k_base','cl100k_base'];
const packed = Buffer.alloc(0x110000);
const report = {version:unicode.version, names, policy:'ordinary isolated raw strings',
  encoding:'high nibble o200k_base, low nibble cl100k_base, zero at surrogates',
  audits:{}, emoji:unicode.emoji.map(()=>[])};
const decoder = new TextDecoder('utf-8', {fatal:true,ignoreBOM:true});
for (const name of names) {
  const cfg=read(name+'.json');
  const enc=new Tiktoken(cfg.bpe_ranks,cfg.special_tokens,cfg.pat_str);
  const pieces=cfg.bpe_ranks.slice(4).split(' ').map(s=>Buffer.from(s,'base64'));
  assert.equal(pieces.length,manifest.encodings[name].ordinary);
  // Independent reverse inventory. A single UTF-8 scalar cannot exceed four bytes.
  const singles=new Map();
  let invalidByte=0;
  for (const [id,bytes] of pieces.entries()){
    if (bytes.length===1 && bytes[0]>=128) invalidByte++;
    if (bytes.length>4) continue;
    let s;
    try { s=decoder.decode(bytes); } catch { continue; }
    if (Array.from(s).length===1) singles.set(s,id);
  }
  assert.equal(invalidByte,128);
  function cost(s){
    const ids=enc.encode_ordinary(s);
    const input=Buffer.from(s);
    let offset=0;
    for(const id of ids){
      const part=pieces[id];
      for(const byte of part) if(byte!==input[offset++]) throw Error('Bad expansion at ID '+id);
    }
    assert.equal(offset,input.length);
    assert(ids.length>0 && ids.length<=input.length);
    if(ids.length===1 && Array.from(s).length===1) {
      assert.equal(singles.get(s),ids[0]);
      singles.delete(s);
    }
    return ids.length;
  }
  const histogram=[0,0,0,0,0], decodable=singles.size;
  for(let cp=0;cp<packed.length;cp++){
    if(cp>=0xd800 && cp<=0xdfff) continue;
    const length=cost(String.fromCodePoint(cp));
    packed[cp]=(packed[cp]<<4)|length;
    histogram[length]++;
  }
  const unreachable=Array.from(singles,([s,id])=>[s.codePointAt(0),id]);
  assert.equal(decodable,histogram[1]+unreachable.length);
  // Emoji can have many IDs. Their costs are stored independently of scalar pairs.
  for(const [i,[s]] of unicode.emoji.entries()){
    const ids=enc.encode_ordinary(s);
    assert.deepEqual(Buffer.concat(Array.from(ids,id=>pieces[id])),Buffer.from(s));
    report.emoji[i].push(ids.length);
  }
  report.audits[name]={histogram,decodable,unreachable,invalidByte,ordinary:pieces.length,
    rankFileSHA256:manifest.encodings[name].rankFileSHA256};
  console.log(name,histogram,decodable,'scalar entries,',unreachable.length,'unused');
  enc.free();
}
report.sha256=createHash('sha256').update(packed).digest('hex');
writeFileSync(path('costs.bin'),packed);
writeFileSync(path('costs.json'),JSON.stringify(report)+'\n');
