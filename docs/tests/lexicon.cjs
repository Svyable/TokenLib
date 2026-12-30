// SPDX-License-Identifier: 0BSD
'use strict';
const {test,after} = require('node:test');
const assert = require('node:assert/strict');
const {readFileSync} = require('node:fs');
for (const n of ['atlas-core','notation-data','notation-core','lexicon-core','design-invention'])
  require('../'+n+'.js');
const {bpe,trace,compare,compress,inflate,dictionary}=Lexicon;
const {invent}=VocabularyLab;
const models=new Map(Lexicon.names.map(name=>[name,{
  cfg:require('../data/'+name+'.json'),enc:require('tiktoken').get_encoding(name)
}]));
after(()=>{ for (const m of models.values()) m.enc.free(); });

test('leftmost least rank, direct hit and split UTF-8 scalars',()=>{
  const ranks=new Map([['a',8],['b',9],['ab',1],['aa',2]]);
  assert.deepEqual(trace('aaab',ranks).moves,[[2,1],[0,2]]);
  assert.deepEqual(trace('aaa',ranks).ids,[2,8]);
  assert.deepEqual(trace('aa',ranks).moves,[]);
  const example=bpe('xᵢ²',models).models.o200k_base;
  assert.deepEqual(example.flatMap(c=>c.ids),[87,157,113,95,13848]);
  const repeated=bpe('aaaaaaaaa',models).models.o200k_base[0];
  assert.deepEqual(repeated.moves.slice(0,4),[[0,3545],[1,3545],[2,3545],[3,3545]]);
  assert.deepEqual(repeated.ids,[117525,64]);
  assert.throws(()=>bpe('\ud800',models));
  assert.throws(()=>bpe('²'.repeat(257),models));
  const bad=new Map(models);
  bad.set('o200k_base',{...models.get('o200k_base'),enc:{encode_ordinary:()=>[]}});
  assert.throws(()=>bpe('a',bad),/disagree/);
});

test('every explicit CLDR member and multilingual edge cases match both ordinary encoders',()=>{
  const exemplars=new Set(require('../language-data.json').sets.join(' ').split(' ').filter(Boolean));
  assert.equal(exemplars.size,22437);
  const {sequences,audits}=require('../data/costs.json');
  assert.equal(Object.keys(sequences).length,576);
  assert.deepEqual(audits.o200k_base.named,[0,5220,31394,29373,106821]);
  assert.deepEqual(audits.cl100k_base.named,[0,1321,21737,41484,108266]);
  for (const s of [...exemplars,'','I’d I\'LL ά ۱۲۳۴ \n', '<|endoftext|>', '👩🏾‍🔬','\u0000\ufeff\u0085', '🇲🇽']) {
    for (const [name,chunks] of Object.entries(bpe(s,models).models)) {
      assert.equal(chunks.map(c=>c.text).join(''),s);
      const ids=Uint32Array.from(chunks.flatMap(c=>c.ids));
      assert.deepEqual(models.get(name).enc.decode(ids),Atlas.utf8.encode(s));
      if (exemplars.has(s) && Array.from(s).length>1)
        assert.equal(ids.length,sequences[s][Lexicon.names.indexOf(name)]);
    }
  }
});

test('all spelling menus agree with Lean conventions and recover the full source',()=>{
  assert.equal(dictionary().size,451);
  assert(readFileSync(require.resolve('../../TokenLib/Semantics/MathSpelling.lean'),'utf8')
    .includes('def aliases := "'+Lexicon.aliases+'"'));
  for (const [head,forms] of dictionary()) {
    forms.forEach((s,digit)=>{
      assert.deepEqual(compress(s),{source:s,heads:[head],rank:String(digit),capacity:String(forms.length)});
      assert.equal(inflate([head],digit),s);
    });
    assert.throws(()=>inflate([head],forms.length));
  }
  const a=compare('\\alpha_i^{2}\\leq \\mathbb{R}','αᵢ²≤ ℝ');
  assert(a.same);
  assert.deepEqual(a.rows.map(x=>x.rank),['105','0']);
  assert.equal(a.rows[0].capacity,'108');
  const long=compare('^{2}'.repeat(82),'²'.repeat(82));
  assert.equal(BigInt(long.rows[0].rank),3n**82n-1n);
  assert.equal(BigInt(long.rows[0].rank).toString(2).length,130);
  for (const pair of [['x^12','x^{12}'],['\\alphax','αx'],['µ','μ'],['é','é'],
    ['\\_i','ᵢ'],['%\\pi\n','%π\n'],['x₂','x²']]) assert(!compare(...pair).same);
  assert.throws(()=>compress('a'.repeat(513)));
});

test('global choice, retained first phrase, scalar boundaries and explicit limits',()=>{
  const rows=['aaaa','aaab','aaba','abaa'];
  const {packet,first,anchored,searches,poolSize,parses}=invent(rows,2);
  assert.deepEqual([packet.count,packet.dictionary,first,anchored,poolSize,searches],[8,['aaa','aba'],'aa',9,11,67]);
  assert.equal(invent(rows,1).packet.count,11);
  assert.equal(invent(rows,0).packet.count,16);
  assert.equal(parses.flat().length,8);
  assert.deepEqual(parses.map(r=>r.map(p=>p.text).join('')),rows);
  assert.deepEqual(invent(['😃','👋'],3).packet.dictionary,[]);
  assert.deepEqual(invent(['😃👋'],3).packet.dictionary,['😃👋']);
  assert.deepEqual(invent(['ab','cd'],1).packet.dictionary,['ab']);
  for (const [xs,n] of [[rows,4],[rows,0.5],[['\ud800'],1],[['a'.repeat(65)],2],
    [Array(13).fill(''),1],[['abcdefghijklmnop'],1],[['abcdefghij'],3]]) assert.throws(()=>invent(xs,n));
});
