// SPDX-License-Identifier: 0BSD
import {kinds,scalarData,normalizeProposal,canonicalJSON,withDigest,issueDraft,atlasStarter} from './proposal-core.mjs';
const $=id=>document.getElementById(id);
const textFields=['title','surface','fallback','meaning','context','example','counterexample','privateUse','glyphDesign','latex','encoding','version','oldIds','testContext','evidence','attribution','licenseNote','license','origin','kind'];
let prepared=null,issue=null,revision=0;
for(const [value,label] of Object.entries(kinds))$('kind').add(new Option(label,value));
function showKind(){for(const panel of document.querySelectorAll('.type-panel'))panel.hidden=panel.dataset.kind!==$('kind').value}
function showScalars(){try{const d=scalarData($('surface').value);$('scalarView').textContent=d.scalarCount+' scalars\n'+(d.scalars.join(' ')||'Empty spelling')+'\nUTF-8: '+(d.utf8.join(' ')||'Empty')}catch(e){$('scalarView').textContent=e.message}}
function invalidate(){
 revision++;prepared=null;issue=null;$('preview').value='';$('receipt').textContent='Draft changed; rebuild to review.';
 for(const k of ['save','copy','copyIssue'])$(k).disabled=true;
 $('openIssue').hidden=true;$('openIssue').removeAttribute('href');$('manualIssue').hidden=true;$('issuePanel').hidden=true;$('issueText').value='';
 $('shareStatus').textContent='Offline exports remain available without public consent after building.';
 $('error').textContent='';
}
$('editor').addEventListener('input',()=>{invalidate();showKind();showScalars()});
$('editor').addEventListener('change',()=>{invalidate();showKind();showScalars()});
$('atlasFile').addEventListener('change',async()=>{
 const f=$('atlasFile').files[0];if(!f)return;
 try{if(f.size>200000)throw Error('Atlas export exceeds import limit; copy the relevant fields instead');
  const v=atlasStarter(JSON.parse(await f.text()));for(const [k,s] of Object.entries(v))$(k).value=s;const changed=$('surface').value!==v.surface;
  $('kind').value='custom-glyph';invalidate();showKind();showScalars();
  $('importStatus').textContent='Imported text fields only. Add context, glyph notes, provenance and consent; original sketch/measurements remain in your file.'+(changed?' Browser changed the imported surface line endings; review exact scalars before export.':'');
 }catch(e){$('importStatus').textContent=e.message}
});
function getRaw(){return {...Object.fromEntries(textFields.map(id=>[id,$(id).value])),publicShare:$('publicShare').checked}}
$('editor').addEventListener('submit',async e=>{
 e.preventDefault();invalidate();const rev=revision;$('receipt').textContent='Preparing content digest…';
 try{const p=await withDigest(normalizeProposal(getRaw()));if(rev!==revision)return;
  prepared=p;$('preview').value=canonicalJSON(p);$('receipt').textContent='Local proposed record · '+p.localRecordId;
  $('save').disabled=$('copy').disabled=false;
  try{issue=issueDraft(p);$('copyIssue').disabled=false;$('issueText').value=issue.body;$('issuePanel').hidden=false;
    if(issue.url){$('openIssue').href=issue.url;$('openIssue').hidden=false;$('shareStatus').textContent='Public issue draft ready. Click to review on GitHub; nothing has been submitted.'}
    else{$('manualIssue').hidden=false;$('shareStatus').textContent='Draft is too long for a reliable prefilled URL. Copy issue text and open the blank issue; no content has been silently dropped.'}
  }catch(e){$('shareStatus').textContent=e.message+' Offline JSON is ready.'}
 }catch(e){if(rev===revision){$('error').textContent=e.message;$('receipt').textContent='No valid draft prepared.'}}
});
async function copy(s,id){try{await navigator.clipboard.writeText(s);$('shareStatus').textContent='Copied. Nothing was uploaded.'}catch{if(id==='issueText')$('issuePanel').open=true;$(id).focus();$(id).select();$('shareStatus').textContent='Clipboard unavailable. Select and copy this text manually.'}}
$('copy').onclick=()=>{if(prepared)copy(canonicalJSON(prepared),'preview')};
$('copyIssue').onclick=()=>{if(issue)copy(issue.body,'issueText')};
$('save').onclick=()=>{if(!prepared)return;const url=URL.createObjectURL(new Blob([canonicalJSON(prepared)],{type:'application/json'})),a=document.createElement('a');a.href=url;a.download='TokenLib-proposal-'+prepared.localRecordId.slice(7,19)+'.json';document.body.append(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(url),1000)};
showKind();showScalars();
