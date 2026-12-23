const vm=require('vm'),fs=require('fs'),assert=require('node:assert/strict');
let html=fs.readFileSync('public/index.html','utf8');
assert(!/data-add=|data-edit=|data-go="add"|data-go="upload"|localStorage/.test(html));
let src=[...html.matchAll(/<script>([\s\S]*?)<\/script>/g)].map(t=>t[1]).join('\n');
const make=()=>({dataset:{},children:[],append(){},insertAdjacentHTML(){},remove(){},lastElementChild:{},close(){},showModal(){},hidden:false,addEventListener(){},setAttribute(){},style:{setProperty(){}},clientWidth:1920,clientHeight:812,classList:{add(){},remove(){},toggle(){},contains(){return false}}});
let tags=new Map,env={console,assert,window:{matchMedia(){return {}}},document:{body:make(),createElement:make,querySelector(q){if(!tags.has(q))tags.set(q,make());return tags.get(q)},querySelectorAll:()=>[],addEventListener(){}}};
vm.runInNewContext(src+`
let cnt=0; for(let p of db.people){
 root=p.id;
 for(let m of ['all','line']){
  showMode(m);assert.equal(positions.size,m==='all'?kin.related.size:kin.up.size+1);
  for(const [id] of positions){if(id!==root)assert(routeTo(id).length);cnt++}
 }
 profile(p.id);assert(!D.innerHTML.includes('data-edit'));dismiss();
}
showMode('all');for(let id of db.people.filter(p=>parents(p.id).some(i=>by(i).sex==='M')).map(p=>p.id)){
 const p=by(id);assert.equal(missingMiddle(p),'');assert(p.surname);
}
console.log('routes',cnt,db.people.length,db.fams.length);
`,env);