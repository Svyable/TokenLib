// SPDX-License-Identifier: 0BSD
// npm ci checks the tarball integrity. Additionally reconstruct the official
// byte-rank file from each compact table and check the OpenAI digest.
import {mkdirSync, readFileSync, writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';
const source = new URL('../node_modules/tiktoken/',import.meta.url);
const dest = new URL('../docs/data/',import.meta.url);
mkdirSync(dest,{recursive:true});
const read = path => readFileSync(new URL(path,source));
const save = (path,data) => writeFileSync(new URL(path,dest),data);
const sha = data => createHash('sha256').update(data).digest('hex');
const version = JSON.parse(read('package.json')).version;
assert.equal(version,'1.0.22');
const spec = {
  o200k_base:[199998,'446a9538cb6c348e3516120d7c08b09f57c36495e2acfffe59a5bf8b0cfb1a2d'],
  cl100k_base:[100256,'223921b76ee99bde995b7ff738513eef100fb51d18c93597a113bcffe865b2a7']
};
const meta = {version,files:{},encodings:{}};
for (const file of ['tiktoken_bg.js','tiktoken_bg.wasm']) {
  const bytes=read('lite/'+file);
  meta.files[file]=sha(bytes);
  save(file,bytes);
}
for (const [name,[size,pin]] of Object.entries(spec)) {
  const file=name+'.json', bytes=read('encoders/'+file);
  const {bpe_ranks:ranks,special_tokens:special}=JSON.parse(bytes);
  assert(ranks.startsWith('! 0 '));
  const table=ranks.slice(4).split(' ');
  assert.equal(table.length,size);
  assert.equal(new Set(table).size,size);
  const canonical=table.map((v,i)=>v+' '+i+'\n').join('');
  assert.equal(sha(canonical),pin);
  meta.files[file]=sha(bytes);
  meta.encodings[name]={ordinary:size,special,rankFileSHA256:pin,
    source:'https://openaipublic.blob.core.windows.net/encodings/'+name+'.tiktoken'};
  save(file,bytes);
  console.log('Verified byte ranks',name,size,pin);
}
save('tokenizers.json',JSON.stringify(meta,null,2)+'\n');
