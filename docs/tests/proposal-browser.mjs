// SPDX-License-Identifier: 0BSD
import {chromium} from 'playwright';
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const browser=await chromium.launch(),base='http://127.0.0.1:4173/';
try{for(const width of [320,390,1280]){
 const p=await browser.newPage({viewport:{width,height:900},acceptDownloads:true});
 const errors=[],external=[];p.on('pageerror',e=>errors.push(e.message));p.on('request',r=>{if(!r.url().startsWith(base)&&!r.url().startsWith('blob:'))external.push(r.url())});p.setDefaultTimeout(10000);
 await p.goto(base+'contribute.html');await p.getByRole('link',{name:'Propose tokens & characters'}).click();await p.locator('#kind option[value="semantic"]').waitFor({state:'attached'});
 const fill=async (id,s)=>p.locator('#'+id).fill(s);
 await fill('title','Candidate');await fill('surface','é');await fill('meaning','A precise meaning');await fill('context','Notation context');await fill('example','yes');await fill('counterexample','no');
 assert.match(await p.innerText('#scalarView'),/U\+0065 U\+0301/);
 await p.getByRole('button',{name:'Build proposal'}).click();await p.getByText(/Local proposed record/).waitFor();
 let data=JSON.parse(await p.inputValue('#preview'));assert.equal(data.status,'proposed');assert.equal(data.surface.text,'é');assert.equal(await p.locator('#openIssue').isVisible(),false);
 const dl=await Promise.all([p.waitForEvent('download'),p.getByRole('button',{name:'Download JSON'}).click()]);assert.equal(JSON.parse(readFileSync(await dl[0].path(),'utf8')).localRecordId,data.localRecordId);
 await p.selectOption('#kind','custom-glyph');await fill('fallback','Candidate fallback');await fill('glyphDesign','My design');await fill('privateUse','U+D800');
 await p.getByRole('button',{name:'Build proposal'}).click();await p.getByText(/not a private-use scalar/).waitFor();
 await fill('privateUse','U+E052');await p.selectOption('#license','0BSD');await p.check('#publicShare');await p.getByRole('button',{name:'Build proposal'}).click();await p.getByRole('link',{name:'Review draft on GitHub ↗'}).waitFor();
 let url=new URL(await p.locator('#openIssue').getAttribute('href'));assert.equal(url.pathname,'/Svyable/TokenLib/issues/new');assert.match(url.searchParams.get('body'),/local-candidate-not-Unicode-assigned/);
 // Update invalidates public draft immediately.
 await p.selectOption('#kind','latex-alias');assert.equal(await p.locator('#openIssue').isVisible(),false);await fill('surface','α');await fill('latex','\\alpha_{i}^{2}');await p.getByRole('button',{name:'Build proposal'}).click();await p.getByText(/Local proposed record/).waitFor();data=JSON.parse(await p.inputValue('#preview'));assert.equal(data.detail.latex.text,'\\alpha_{i}^{2}');
 await p.selectOption('#kind','tokenizer-extension');await fill('encoding','cl100k_base');await fill('version','Pinned v1');await fill('oldIds','157,113,95');await fill('testContext','xᵢ');await p.getByRole('button',{name:'Build proposal'}).click();await p.getByText(/Local proposed record/).waitFor();data=JSON.parse(await p.inputValue('#preview'));assert.deepEqual(data.detail.oldIds,[157,113,95]);
 const overflow=await p.evaluate(()=>({width:innerWidth,scroll:document.documentElement.scrollWidth}));assert(overflow.scroll<=overflow.width,JSON.stringify(overflow));assert.deepEqual(errors,[]);assert.deepEqual(external,[]);
 console.log('Proposal type flow, exact ledger, download, consent gate, draft link and responsive passed '+width);await p.close();
}}finally{await browser.close()}
