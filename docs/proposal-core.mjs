// SPDX-License-Identifier: 0BSD
export const kinds={
 semantic:'Semantic concept', 'unicode-notation':'Existing Unicode notation',
 'custom-glyph':'Custom glyph or private-use candidate', 'latex-alias':'LaTeX alias',
 'tokenizer-extension':'Tokenizer-extension candidate'
};
const licenses=['0BSD','CC0-1.0','CC-BY-4.0','other','undecided'];
const origins=['original','adapted-with-permission','reference-only'];
const ensure=(b,m)=>{if(!b)throw Error(m)};
const trim=(s,n,label)=>{ensure(typeof s==='string'&&s.length<=n,label+' exceeds its limit');return s.trim()};
export function scalarData(s){
 ensure(typeof s==='string'&&s.length<=512,'Exact surface must be at most 512 UTF-16 units');
 const chars=Array.from(s),numbers=chars.map(c=>c.codePointAt(0));
 ensure(numbers.every(n=>!(n>=0xd800&&n<=0xdfff)),'Unpaired UTF-16 surrogate: repair it before proposing');
 return {text:s,scalars:numbers.map(n=>'U+'+n.toString(16).toUpperCase().padStart(4,'0')),utf8:[...new TextEncoder().encode(s)].map(n=>n.toString(16).toUpperCase().padStart(2,'0')),scalarCount:chars.length};
}
export const isPrivateUse=n=>(n>=0xe000&&n<=0xf8ff)||(n>=0xf0000&&n<=0xffffd)||(n>=0x100000&&n<=0x10fffd);
function evidence(raw){
 const list=raw.split(/\r?\n/).map(s=>s.trim()).filter(Boolean);
 ensure(list.length<=5,'At most five evidence URLs');
 return [...new Set(list.map(s=>{ensure(s.length<=1024,'Evidence URL too long');let u;try{u=new URL(s)}catch{throw Error('Evidence must be an absolute https URL')}ensure(u.protocol==='https:'&&!u.username&&!u.password,'Evidence must use HTTPS without credentials');return u.href}))];
}
function ids(raw){
 const words=raw.trim().split(/[\s,]+/);
 ensure(raw.trim()&&words.length<=128&&words.every(s=>/^(0|[1-9][0-9]*)$/.test(s)&&Number.isSafeInteger(Number(s))),'Enter 1–128 nonnegative exact old tokenizer IDs');
 return words.map(Number);
}
export function normalizeProposal(raw){
 const kind=raw.kind;ensure(Object.hasOwn(kinds,kind),'Choose a proposal kind');
 const title=trim(raw.title,100,'Title'),meaning=trim(raw.meaning,1500,'Meaning'),context=trim(raw.context,1000,'Context');
 ensure(title&&!/[\u0000-\u001f\u007f]/.test(title)&&meaning&&context,'Provide a single-line title, meaning and context');
 const surface=scalarData(raw.surface);
 ensure(surface.scalarCount>0||kind==='semantic'||kind==='custom-glyph','Enter the exact source spelling');
 const fallback=trim(raw.fallback,100,'Text fallback');
 const example=trim(raw.example,800,'Example'),counterexample=trim(raw.counterexample,800,'Counterexample');
 ensure(example&&counterexample,'Provide one positive example and one counterexample');
 const urls=evidence(raw.evidence),origin=raw.origin,license=raw.license,attribution=trim(raw.attribution,300,'Attribution'),licenseNote=trim(raw.licenseNote,300,'License note');
 ensure(origins.includes(origin)&&licenses.includes(license),'Choose provenance and licence options');
 if(origin!=='original')ensure(attribution&&urls.length,'Adapted/reference-only proposals need explicit attribution and a source URL');
 if(license==='other')ensure(licenseNote,'Specify the other licence or permission terms');
 let detail={};
 if(kind==='unicode-notation'){
  ensure(surface.scalarCount>0,'Supply the existing notation');
  detail={assignment:'not-verified-by-proposal',interpretation:'contextual'};
 }
 if(kind==='custom-glyph'){
  ensure(fallback,'A custom glyph needs a portable text fallback');
  let slot=null;
  const provided=raw.privateUse.trim();
  if(provided){
   ensure(/^U\+[0-9A-Fa-f]{4,6}$/.test(provided),'Enter a private-use position as U+E000');
   const n=parseInt(provided.slice(2),16);
   ensure(isPrivateUse(n),'This is not a private-use scalar (plane-end noncharacters excluded)');
   slot='U+'+n.toString(16).toUpperCase().padStart(4,'0');
  }
  const design=trim(raw.glyphDesign,800,'Glyph design');
  ensure(design||urls.length,'Describe your design or include a public reference');
  detail={privateUseCandidate:slot,design,assignment:'local-candidate-not-Unicode-assigned',font:'not-provided-by-this-record'};
 }
 if(kind==='latex-alias'){
  const latex=scalarData(raw.latex);
  ensure(latex.scalarCount>0,'Supply the exact LaTeX source spelling');
  detail={latex,claim:'proposed-contextual-alias-not-semantic-equivalence'};
 }
 if(kind==='tokenizer-extension'){
  const encoding=trim(raw.encoding,100,'Encoding name'),version=trim(raw.version,100,'Version'),testContext=trim(raw.testContext,800,'Test context');
  ensure(encoding&&version&&testContext,'Supply the tokenizer, version and exact context used');
  detail={encoding,version,oldIds:ids(raw.oldIds),testContext,registration:'proposed-local-tag-only',verification:'supplied-ID-claim-not-externally-reproduced'};
 }
 return {schema:'TokenLib.PublicProposal.1',status:'proposed',kind,title,meaning,context,surface,fallback: fallback||null,example,counterexample,detail,evidence:urls,provenance:{origin,attribution:attribution||null,license,licenseNote:licenseNote||null,publicShareConfirmed:raw.publicShare===true}};
}
export function canonicalJSON(p){return JSON.stringify(p,null,2)+'\n'}
export async function withDigest(p){
 const bytes=new TextEncoder().encode(canonicalJSON(p)),hash=await crypto.subtle.digest('SHA-256',bytes);
 return {...p,localRecordId:'sha256:'+Array.from(new Uint8Array(hash),n=>n.toString(16).padStart(2,'0')).join('')};
}
export function issueDraft(p){
 ensure(p.provenance.publicShareConfirmed===true&&p.provenance.license!=='undecided','Choose a sharing licence and explicitly approve a public draft');
 const title='Proposal ['+p.kind+']: '+p.title;
 // Indent every line so user-supplied Markdown cannot break the JSON code block.
 const body='Proposed TokenLib record for review (not an assigned Unicode character, registered dictionary identifier, or external model token).\n\n'+canonicalJSON(p).trimEnd().split('\n').map(s=>'    '+s).join('\n');
 const u=new URL('https://github.com/Svyable/TokenLib/issues/new');
 u.searchParams.set('title',title);u.searchParams.set('body',body);
 return {title,body,url:u.href.length<=7000?u.href:null};
}
export function atlasStarter(d){
 ensure(d?.schema==='TokenLib.Proposal.1'&&typeof d.surface==='string','Choose a TokenLib Atlas proposal JSON file');
 scalarData(d.surface);
 return {surface:d.surface,fallback:typeof d.fallback==='string'?d.fallback.slice(0,100):'',title:typeof d.fallback==='string'?d.fallback.slice(0,100):'',meaning:typeof d.definition==='string'?d.definition.slice(0,1500):'',example:Array.isArray(d.positive)&&typeof d.positive[0]==='string'?d.positive[0].slice(0,800):'',counterexample:Array.isArray(d.negative)&&typeof d.negative[0]==='string'?d.negative[0].slice(0,800):''};
}
