// SPDX-License-Identifier: 0BSD
// Use packaged, digest-checked ordinary ranks. Never load a vocabulary supplied by the packet.
'use strict';
const {mkdtempSync,rmSync,readFileSync,writeFileSync,statSync} = require('node:fs');
const {tmpdir} = require('node:os');
const {join,resolve} = require('node:path');
const {execFileSync} = require('node:child_process');
const assert = require('node:assert/strict');
const [input, original, ...extra] = process.argv.slice(2);
if (!input || extra.length || (input==='--test' && original))
  throw Error('Usage: node checks/replay-lexicon.cjs file.json [original-utf8-file] | --test');
for (const f of ['atlas-core','notation-data','notation-core','lexicon-core','design-invention'])
  require('../docs/'+f+'.js');
const cwd=resolve(__dirname,'..'), batch=input==='--test';
const dir=mkdtempSync(join(tmpdir(),'tokenlib-'));
const run=(cmd,args)=>execFileSync(cmd,args,{stdio:'inherit',cwd});
function fixtures(models) {
  const cases=[];
  const valid = packet => {cases.push({ok:true,packet}); return packet;};
  const reject = (x,edit) => {
    const packet=structuredClone(x);
    edit(packet);
    cases.push({ok:false,packet});
  };
  const bpe = text=>valid(Lexicon.bpe(text,models));
  for (const text of ['', 'α', 'xᵢ²', 'x_{i}^{2}', 'a\u0301', 'Á', '漢字', 'أَهْلًا', '👩🏾‍🔬',
    'संस्कृतम्', '\ufeff\u0085\u0000\r\n', '𝕊', 'a'.repeat(512), '<|endoftext|>', "I'M happy."]) bpe(text);
  // Trace each distinct CLDR exemplar in context, separated by a space.
  const exemplars=new Set(require('../docs/language-data.json').sets.join(' ').split(' ').filter(Boolean));
  let sample='';
  for (const item of exemplars) {
    if (Buffer.byteLength(sample+' '+item)>480) { bpe(sample); sample=''; }
    sample+=(sample?' ':'')+item;
  }
  if (sample) bpe(sample);
  console.log('BPE corpus includes all',exemplars.size,'distinct CLDR exemplar strings');
  const a=bpe('aaaaaaaaa');
  const o=x=>x.models.o200k_base[0];
  reject(a,x=>o(x).moves[0][0]=1); // right rank, wrong tie
  reject(a,x=>o(x).moves[0][1]++);
  reject(a,x=>o(x).moves.pop());
  reject(a,x=>x.models.cl100k_base[0].ids.pop());
  reject(a,x=>x.source+='a');
  reject(a,x=>x.models.o200k_base.push({text:'',moves:[],ids:[]}));
  const direct=bpe('hello');
  reject(direct,x=>o(x).moves.push([0,0]));
  const both = (a,b)=>valid(Lexicon.compare(a,b));
  for (const pair of [['',''],['x^12','x^{12}'],['\\alphax','αx'],['%\\alpha\n','%α\n'],
    ['\\_i','ᵢ'],['👩🏿‍🚀','👩‍🚀'],['^{2}'.repeat(82),'²'.repeat(82)],['x'.repeat(512),'']]) both(...pair);
  const m=both('\\alpha_i^{2}\\leq \\mathbb{R}','αᵢ²≤ ℝ');
  reject(m,x=>x.rows[0].rank='0');
  reject(m,x=>x.rows[1].capacity='1');
  reject(m,x=>x.rows[1].heads[1]='i');
  reject(m,x=>x.same=false);
  // Cover every variant while keeping each pair within the public wire limit.
  let source='', target='';
  for (const [label,forms] of Lexicon.dictionary()) for (const form of forms) {
    if (Buffer.byteLength(source+form+' ')>480 || Buffer.byteLength(target+label+' ')>480) {
      assert(both(source,target).same); source=''; target='';
    }
    source+=form+' '; target+=label+' ';
  }
  assert(both(source,target).same);
  const invent=(rows,k)=>valid(VocabularyLab.invent(rows,k).packet);
  for (const rows of [[],[''],['a','b'],['aabb','bbaa'],['xyxy','ab'],['😃👋😃','😃👋'],['α₂','α²','α₂']])
    for (let k=0;k<=3;k++) invent(rows,k);
  const best=invent(['aaaa','aaab','aaba','abaa'],2);
  reject(best,x=>x.count++);
  reject(best,x=>x.slots=1);
  reject(best,x=>{x.count=9; x.dictionary=['aa','aba'];});
  reject(best,x=>x.dictionary.reverse());
  reject(best,x=>x.rows=['a'.repeat(65)]);
  console.log('Lexicon fixtures',cases.length,'including',cases.filter(x=>!x.ok).length,'negative controls');
  return cases;
}
try {
  let raw, packet;
  if (!batch) {
    if (statSync(input).size>256*1024) throw Error('Certificate too large.');
    raw=readFileSync(input);
    packet=JSON.parse(new TextDecoder('utf-8',{fatal:true}).decode(raw));
    if (original) {
      if (packet.schema!=='TokenLib.BPE.1') throw Error('Original-file comparison requires a BPE certificate.');
      assert.deepEqual(Buffer.from(packet.source),readFileSync(original),'Source bytes differ');
    }
  }
  const models=new Map();
  if (batch || packet.schema==='TokenLib.BPE.1') {
    run(process.execPath,['scripts/build_tokenizers.mjs']);
    for (const name of Lexicon.names) {
      const cfg=require('../docs/data/'+name+'.json'), enc=require('tiktoken').get_encoding(name);
      models.set(name,{cfg,enc});
      const rows=cfg.bpe_ranks.slice(4).split(' ').map(v=>Buffer.from(v,'base64'));
      assert(rows.every(bs=>bs.length>0 && bs.length<=255));
      writeFileSync(join(dir,name+'.bin'),Buffer.concat(rows.flatMap(bs=>[Buffer.of(bs.length),bs])));
    }
    // Lean separately verifies the merge policy, complete tables and source partition.
    if (!batch) {
      assert(typeof packet.source==='string' && Buffer.byteLength(packet.source)<=512);
      for (const [name,{enc}] of models)
        assert.deepEqual(packet.models[name].flatMap(x=>x.ids),Array.from(enc.encode_ordinary(packet.source)),
          'Ordinary token IDs differ for '+name);
    }
  }
  if (batch) raw=JSON.stringify(fixtures(models));
  for (const {enc} of models.values()) enc.free();
  const file=join(dir,'packet.json');
  writeFileSync(file,raw);
  run('lake',['env','lean','-DwarningAsError=true','--run','checks/ReplayLexicon.lean',
    ...(batch?['--test-batch']:[]),file,dir]);
} finally {
  rmSync(dir,{recursive:true,force:true});
}
