'use strict';
const esc=s=>String(s??'').replace(/[<>"'&]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'})[c]), ids=a=>[...new Set(a)], by=id=>peopleById.get(id);
function patronymic(given){
 const a=given.trim().split(/\s+/);
 return /(?:ович|евич|овна|евна|ична|инична|ич|кызы|оглы|ныч)$/iu.test(a.at(-1))?a.at(-1):''
}
function missingMiddle(p){return p.given&&!patronymic(p.given)?'(отчество неизвестно)':''}

const sky=$('#sky'),surface=$('#surface'),D=$('#drawer');
const db=SEED,peopleById=new Map(db.people.map(p=>[p.id,p]));
// Household connections extend the canvas, never the list of biological parents.
const bridges=db.bridges||[];
const across=id=>bridges.flatMap(b=>b.fromId===id?[b.toId]:b.toId===id?[b.fromId]:[]);
let root=db.start,mode='all',positions=new Map(),edges=[],tx=0,ty=0,z=1,bb,prev=null,toast;
const fam=id=>db.fams.find(f=>f.children.includes(id)),parents=id=>fam(id)?.parents||[],siblings=id=>(fam(id)?.children||[]).filter(i=>i!==id),marriages=id=>db.fams.filter(f=>f.parents.includes(id)),mates=id=>ids(marriages(id).flatMap(f=>f.parents)).filter(i=>i!==id),children=id=>ids(marriages(id).flatMap(f=>f.children));
const full=p=>p.label||[p.noGiven?'… '+p.given:p.given,p.surname].filter(Boolean).join(' ')||nick(p);
function nick(p){if(p.label)return p.label;if(p.noGiven)return [p.surname,p.caption].filter(Boolean).join(' · ');if(!p.given&&!p.surname){
 if(p.notes?.includes('Отец Дарьи'))return 'Отец Дарьи';
 if(p.notes?.includes('Мать Натальи'))return 'Мать Натальи';
 if(p.notes?.includes('Муж сестры'))return 'Муж сестры';
 if(p.notes?.includes('Сестра бабушки'))return 'Сестра бабушки';return 'Имя неизвестно'
 }return [p.given.split(' ')[0],p.surname].filter(Boolean).join(' ')}
const year=v=>v?.match(/\d{4}/)?.[0]||'';
function life(p){
 const t=v=>v?(/^(ок\.|до |после |~)/.test(v)?'≈':'')+(year(v)||v):'';
 return [t(p.birth),t(p.death)].filter(Boolean).join(' – ')
}
const coParents=(id,other)=>marriages(id).some(f=>f.coParentsOnly&&f.parents.includes(other));
const divorced=(id,other)=>marriages(id).some(f=>f.divorced&&f.parents.includes(other));
const sharedSiblings=id=>ids(parents(id).flatMap(children)).filter(q=>q!==id);
const possibleParent=(parent,child)=>by(child).possibleParent===parent||!!by(child).possibleParents?.includes(parent);
const uncertainParent=(parent,child)=>by(parent).inferred||possibleParent(parent,child);
// One established common parent is enough, even when the other is uncertain.
const uncertainSiblings=(a,b)=>!parents(a).some(p=>parents(b).includes(p)&&!uncertainParent(p,a)&&!uncertainParent(p,b));
function relatives(id){
 const pair=mates(id);
 return [['Родители',parents(id)],['Братья и сёстры',sharedSiblings(id)],
  ['Партнёры',pair.filter(q=>!coParents(id,q)&&!divorced(id,q))],
  ['Бывшие супруги',pair.filter(q=>divorced(id,q))],
  ['Предполагаемая связь по детям',pair.filter(q=>coParents(id,q))],['Дети',children(id)]]
}
function photoOK(value){
 return typeof value==='string'&&value.length<=180000&&/^data:image\/jpeg;base64,[a-zA-Z0-9+/]+=*$/.test(value)
}
function avatar(p){
 if(p.memorial)return '<span class="portrait memorial" role="img" aria-label="Памяти ребёнка"><svg viewBox="0 0 64 64" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"><path d="M21 51Q24 35 42 17M25 40Q13 35 17 24Q27 29 25 40M30 33Q41 26 48 31Q43 39 30 33M34 27Q28 19 34 13Q39 18 34 27M40 20Q42 11 51 12Q49 21 40 20"/></svg></span>'
 return photoOK(p.photo)?'<span class="portrait"><img src="'+p.photo+'" alt=""></span>':portrait(p)
}
function word(n,a,b,c){return n%100>=11&&n%100<=14?c:n%10===1?a:n%10>=2&&n%10<=4?b:c}
function msg(t){clearTimeout(toast);$('#status').textContent=t;toast=setTimeout(()=>$('#status').textContent='',3700)}
function showMode(m){mode=m;draw();fit(true)}
function garden(){document.body.dataset.theme='garden';$('#illustration').innerHTML=gardenArt()}
function component(){
 const seen=new Set(),queue=[root];
 for(let id of queue){if(seen.has(id))continue;seen.add(id);
 let others=mode==='line'?parents(id):relatives(id).flatMap(x=>x[1]).concat(across(id));
 for(let a of others)if(!seen.has(a))queue.push(a)
 }
 return seen
}
// Treat a couple as one unit. Traverse each fork in family order, so an
// ancestor's entire branch stays on the same side even as new children arrive.
const mean=a=>a.reduce((s,n)=>s+n,0)/a.length;
const mid=a=>(Math.min(...a)+Math.max(...a))/2;
let cardW=312;const cardH=146;
let links=[],activeTrail=null,choosing=false;
// Give broad sibling groups extra space above and below their shared rail.
const spacingY={base:80,turn:80,extra:80};
// A second tier consumes one card and one ordinary gap. Only
// generation boundaries get the extra gap, independent of family size.
const ordinaryGap=()=>1.22*spacingY.base;
const rowGap=()=>ordinaryGap()+.82*spacingY.extra;
const shownParents=id=>parents(id).filter(p=>!by(p).inferred);
// The routes to Semyon differ by a generation. Render him once, with
// a separate connector between the two branches on the same display tier.
function separateZemlyakovs(){
 return parents('I218').includes('I216') && (mode==='all' || kin.up.has('I171') && kin.up.has('I218'));
}
function onCanvas(parent,child){
 return !(parent==='I216'&&child==='I218'&&separateZemlyakovs());
}
function ancestorGrid(){
 const pitch=cardW+42,levels=[[root]],slots=new Map();
 for(let depth=0;depth<levels.length;depth++){
  const next=[];
  for(const id of levels[depth]){
   const ps=shownParents(id).filter(p=>onCanvas(p,id));
   if(!ps.length)continue;
   const pair=[null,null];
   for(const p of ps){
    const side=by(p).sex==='F'?1:0;
    pair[pair[side]?1-side:side]=p;
   }
   slots.set(id,pair);
   next.push(...ps);
  }
  if(next.length)levels.push(next);
 }
 // Build from the oldest households down, allocating only known parents.
 positions.clear();edges=[];
 positions.set(root,{x:0,row:0});
 function branch(id,depth,bound=0){
  const pair=slots.get(id);
  if(!pair)return null;
  const half=pair.every(Boolean) ? .5 : 0;
  // A single parent stays over the child. Apply the side limit to the
  // next complete couple instead of moving the single-parent stem.
  const [left,right]=pair.map((p,i)=>p&&branch(p,depth+1,half ? (slots.has(pair[1-i]) ? i*2-1 : 0) : bound));
  // The inward edge of each subtree belongs above its own partner.
  // Reserve only actual ancestors, plus a partner slot and the stepfather.
  const step=id==='I67';
  const inward=(tree,dir)=>dir<0?-tree.hi:-tree.lo;
  const shift=(tree,side)=>{
   if(!tree?.half)return 0;
   if(half)return inward(tree,side);
   return bound?inward(tree,bound):0;
  };
  const dxL=-half+shift(left,-1),dxR=half+shift(right,1);
  const lo=Math.min(-half,left?left.lo+dxL:0,right?right.lo+dxR:0);
  const hi=Math.max(step?1.5:half,right?right.hi+dxR:0,left?left.hi+dxL:0);
  return {id,pair,depth,left,right,dxL,dxR,half,step,lo,hi};
 }
 function place(tree,cx){
  if(!tree)return;
  const {id,pair,depth,left,right,dxL,dxR,half}=tree;
  for(const [i,p] of pair.entries())if(p&&!positions.has(p))
   positions.set(p,{x:(cx+(i?half:-half))*pitch,row:-depth-1});
  edges.push({p:pair.filter(Boolean),c:[id],row:0-depth,coParentsOnly:fam(id).coParentsOnly,divorced:fam(id).divorced});
  if(tree.step&&!positions.has('I107'))positions.set('I107',{x:(cx+1.5)*pitch,row:-depth-1});
  place(left,cx+dxL);place(right,cx+dxR);
 }
 place(branch(root,0),0);
 updateCounts(levels.length);
}
// The stepfather's forebears have their own view. Keep the underlying relationships intact.
let archView=false;
const archOnly=new Set([109,110,116,119,120,121,122,123,124,125,126,130,131,132].map(n=>'I'+n));
const archRows=[
 [-3,-2,[130]],[-2,-2,[131]],[-1,-5,[123]],[-1,-3,[116,122]],[-1,.5,[109,110]],
 [0,-6.5,[124,125,126,132]],[0,-1,[108,107,119,120,121]],
 [1,-3,[112,113,129,111,172,127,128]],
 [2,-3,[154,114,156,115,151,150,173]],[3,-2.5,[155]],[3,-1,[157,158]],[3,1,[152,153]]
];
const archIds=new Set(archRows.flatMap(([, ,ns])=>ns.map(n=>'I'+n)));
function extraLayout(vis,grid=archRows){
 positions.clear();
 for(const [row,start,ns] of grid){
  ns.forEach((n,i)=>positions.set('I'+n,{x:(start+i)*(cardW+54),row}));
 }
 edges=db.fams.filter(f=>f.parents.length&&f.parents.every(i=>vis.has(i))).map(f=>({p:f.parents,c:f.children.filter(i=>vis.has(i)),row:pos(f.parents[0]).row+1,coParentsOnly:f.coParentsOnly}));
 updateCounts(new Set(grid.map(r=>r[0])).size);
}
let lastMap;
function layout(){
 const all=mode==='all',vis=component(),of=new Map();
 kin=classify(root);cardW=sky.clientWidth<=600?Math.max(168,Math.min(218,Math.floor((sky.clientWidth-48)/1.77))):312;
 sky.classList.toggle('whole',all);
 sky.style.setProperty('--card-w',cardW+'px');sky.style.setProperty('--card-h',cardH+'px');
 if(!all){ancestorGrid();return}
 if(archOnly.has(root)||archView&&root==="I107"){extraLayout(archIds);return}
 for(const id of archOnly)vis.delete(id);
 const pairStep=cardW+34,half=cardW/2,compact=cardW<240;
 // The all-branches layout has the same coordinates from every entry point.
 if(all&&lastMap?.width===cardW&&lastMap.ids.has(root)){
  positions=new Map(lastMap.positions.map(([id,p])=>[id,{...p}]));
  edges=lastMap.edges;updateCounts(lastMap.gens);return;
 }
 const home=all?(vis.has(db.start)?db.start:[...vis].find(id=>by(id).branchHome)||root):root;
 const data=db.fams.map(f=>({p:f.parents.filter(i=>vis.has(i)),c:f.children.filter(i=>vis.has(i)&&f.parents.every(p=>onCanvas(p,i))),coParentsOnly:f.coParentsOnly,divorced:f.divorced})).filter(f=>f.p.length||f.c.length>1);
 for(const id of vis)if(!of.has(id)){
  const members=[id],u={members,x:0,before:[],after:[]};
  for(const p of members){
   of.set(p,u);
   for(const q of mates(p))if(vis.has(q)&&!members.includes(q))members.push(q);
  }
  members.sort((a,b)=>(by(a).sex==='F')-(by(b).sex==='F'));
  u.radius=(members.length-1)*pairStep/2+half;
 }
 const offset=id=>{const a=of.get(id).members;return (a.indexOf(id)-(a.length-1)/2)*pairStep};
 const ordered=[],seen=new Set(),forks=[];
 const hasInlaws=id=>mates(id).some(i=>parents(i).some(k=>vis.has(k)));
 const outer=(a,b)=>Number(hasInlaws(a))-Number(hasInlaws(b));
 const visibleKids=id=>children(id).filter(c=>onCanvas(id,c));
 const sibs=id=>sharedSiblings(id).filter(s=>vis.has(s)&&parents(id).some(p=>onCanvas(p,id)&&onCanvas(p,s)&&parents(s).includes(p))).sort(outer);
 function put(u,row){u.row=row;u.rank=ordered.length;ordered.push(u)}
 // Keep a sibling's partner on the outer edge, and their children underneath.
 function collateral(id,row,dir){
  const u=of.get(id);if(!u||seen.has(u))return;
  seen.add(u);
  if(u.members.length===2&&u.members[dir<0?1:0]!==id)u.members.reverse();
  put(u,row);
  for(const c of ids(u.members.flatMap(visibleKids)).sort(outer))collateral(c,row+1,dir)
 }
 function ascend(id,row){
  if(all)for(const b of bridges){
   if(!vis.has(b.toId)||b.fromId!==id||seen.has(of.get(b.toId)))continue;
   const level=row+(b.label==='Пасынок'?2:0);
   ascend(b.toId,level-1);
   for(const q of sibs(b.toId))collateral(q,level,-1);
   collateral(b.toId,level,-1);
  }
  const first=parents(id).find(p=>vis.has(p)&&onCanvas(p,id));
  if(!first)return;
  const u=of.get(first);if(seen.has(u))return;
  seen.add(u);u.direct=true;
  // The inward sibling is adjacent to the direct couple.
  const [a,b]=u.members;
  const start=ordered.length;
  ascend(a,row-1);
  for(const q of sibs(a))collateral(q,row,-1);
  put(u,row);
  if(b){
   for(const q of sibs(b))collateral(q,row,1);
   ascend(b,row-1);
   forks.push({u,around:ordered.slice(start).filter(q=>q!==u&&q.row<row)});
  }
  u.branch=ordered.slice(start);
 }
 const brothers=sibs(home),split=Math.floor(brothers.length/2);
 ascend(home,-1);
 // Cousins reached via the ancestors must stay outside the home sibling rail.

 for(const q of brothers.slice(0,split))collateral(q,0,-1);
 const self=of.get(home);seen.add(self);put(self,0);
 for(const q of brothers.slice(split))collateral(q,0,1);
 // Complete connected branches reached through a single known parent or partner.
 for(const u of seen)for(const id of u.members){
  ascend(id,u.row-1);
  for(const q of sibs(id))collateral(q,u.row,1);
  for(const q of visibleKids(id))collateral(q,u.row+1,1);
 }
 // The inner coming-down lines sit just before the maternal fork.
 // Order whole subtrees, then apply the same spacing rules on every row.
 if(all){
  function insertBefore(head,tail,boundary){
   if(![head,tail,boundary].every(id=>of.has(id)))return;
   const start=ordered.indexOf(of.get(head)),end=ordered.indexOf(of.get(tail));
   const span=ordered.splice(start,end-start+1);
   ordered.splice(ordered.indexOf(of.get(boundary)),0,...span);
  }
  insertBefore('I105','I106','I103');
  insertBefore('I121','I106','I69');
  insertBefore('I139','I139','I138');
  insertBefore('I136','I136','I37');
  insertBefore('I203','I203','I136');
  insertBefore('I41','I42','I30');
  insertBefore('I121','I121','I119');
  ordered.forEach((unit,i)=>unit.rank=i);
 }
 // When only one parent is documented, keep that stem on the side
 // occupied by those children. Never assign a second parent for layout.
 for(const u of ordered){
  if(u.members.length!==2)continue;
  const families=data.filter(f=>f.c.length&&f.p.some(id=>of.get(id)===u));
  const solo=families.find(f=>f.p.length===1),both=families.find(f=>f.p.length===2);
  if(!solo||!both)continue;
  const left=of.get(solo.c[0]).rank<of.get(both.c[0]).rank;
  if((u.members[0]===solo.p[0])!==left)u.members.reverse();
 }
 const rows=new Map();
 for(const u of ordered){
  const band=u.row;
  if(!rows.has(band))rows.set(band,[]);
  rows.get(band).push(u)
 }
 function separate(a,b,d){
  if(a===b)return;
  a.after.push([b,d]);b.before.push([a,d])
 }
 for(const [row,units] of rows){

  for(let n=1;n<units.length;n++){
   const a=units[n-1],b=units[n];
   const related=a.members.some(i=>sibs(i).some(j=>of.get(j)===b));
   const core=a.direct||b.direct||a===self||b===self||
    (related&&a.members.some(q=>sibs(q).some(i=>of.get(i).direct&&parents(i).some(p=>children(p).length<=3))));
   const cousins=a.members.some(i=>parents(i).some(p=>sharedSiblings(p).some(q=>children(q).some(c=>b.members.includes(c)))));
   const gap=related?(core?48:78):cousins?84:core?104:138;
   separate(a,b,a.radius+b.radius+gap*(compact?.75:1))
  }
 }
 // The central axis of a couple is a boundary only for its own two subtrees.
 // Ancestors further up may share columns with descendants on their side.
 const anchor=of.get(parents(home).find(i=>vis.has(i)))||self;
 const mainFamily=new Set([home]);
 for(const q of mainFamily)for(const [,list] of relatives(q))for(const i of list)mainFamily.add(i);
 for(const {u,around} of forks){
  for(const v of around){
   if(u!==anchor||!v.members.some(i=>mainFamily.has(i)))continue;
   const space=v.radius+(compact?38:60)+Math.max(0,-v.row-2)*(compact?13:22);
   if(v.rank<u.rank)separate(v,u,space);else separate(u,v,space)
  }
 }
 for(const f of data){
  f.row=f.c.length?of.get(f.c[0]).row:of.get(f.p[0]).row+1;

  f.c.sort((a,b)=>of.get(a).rank-of.get(b).rank);
 }
 // Keep the entire horizontal rail clear of its neighbours, including
 // the vertical drops at either end. Rank determines the safe direction.
 for(const r of rows.keys()){
  const groups=data.filter(f=>f.row===r&&f.c.length&&f.p.length)
   .sort((a,b)=>of.get(a.c[0]).rank-of.get(b.c[0]).rank||offset(a.c[0])-offset(b.c[0]));
  for(let n=1;n<groups.length;n++){
   const a=groups[n-1],b=groups[n],last=a.c.at(-1),first=b.c[0];
   const left=of.get(a.p[0]),right=of.get(b.p[0]);
   const gap=(compact?40:76)+Math.abs(r)*9;
   if(left.rank>right.rank||of.get(last).rank>of.get(first).rank){(left.direct?b:a).inward=true;continue} // An inward cousin group crosses on its own track.
   separate(left,of.get(first),gap+mean(a.p.map(offset))-offset(first));
   separate(of.get(last),right,gap+offset(last)-mean(b.p.map(offset)))
  }
 }
 const x=id=>of.get(id).x+offset(id);
 // Solve the row clearances and the centring equations together. Each
 // constraint moves its free endpoints by the smallest possible amount.
 const rules=[],goals=[];
 function rule(terms,goal=0,inequality=false,soft=false){
  const coefs=new Map();
  for(const [u,k] of terms)if(u!==anchor&&u!==self)coefs.set(u,(coefs.get(u)||0)+k);
  const vars=[...coefs].filter(([,k])=>k);
  const den=vars.reduce((sum,[,k])=>sum+k*k,0);
  if(!den)return;
  (soft?goals:rules).push((weight=1)=>{
   let amount=goal;
   for(const [u,k] of vars)amount-=k*u.x;
   if(inequality&&amount<0)return 0;
   for(const [u,k] of vars)u.x+=amount*k/den*weight;
   return Math.abs(amount);
  });
 }
 for(const u of ordered)for(const [v,d] of u.after)rule([[v,1],[u,-1]],d,true);
 const eq=(a,b,d,soft)=>rule([[a,-1],[b,1]],d,false,soft);
 if(anchor.members.length===2){
  const [left,right]=anchor.members.map(id=>of.get(parents(id)[0]));
  if(left&&right)rule([[left,1],[right,1]]);
 }
 for(const family of data){
  const {p,c}=family;
  if(!p.length||!c.length)continue;
  const u=of.get(p[0]),first=c[0],last=c.at(-1);
  const x0=mean(p.map(offset));
  if(c.length>=7){
   // Share the remaining width among the outer children, including partners.
   const units=c.slice(1).map(id=>of.get(id));
   for(let i=1;i<units.length-1;i++){
    const [a,b,t]=units.slice(i-1,i+2);
    rule([[a,1],[b,-2],[t,1]],t.radius-a.radius);
   }
  }
  if(c.length===1&&(u.row<-7||u.row===-7&&p.length===2&&!sharedSiblings(first).length))eq(u,of.get(first),x0-offset(first),false);
  const shared=data.some(g=>g!==family&&g.c.length&&g.p.some(id=>p.includes(id)));
  const crossing=data.some(g=>g.row===family.row&&g.inward&&g.p.some(id=>p.some(q=>sibs(q).includes(id))));
  const exact=c.length>1&&!family.inward&&(!crossing||c.length>=3)&&(!shared||p.length===2&&u.direct&&c.length>2);
  rule([[u,1],[of.get(first),-.5],[of.get(last),-.5]],(offset(first)+offset(last))/2-x0,false,!exact);
 }
 for(const units of rows.values()){
  for(let n=1;n<units.length;n++){
   const a=units[n-1],b=units[n],d=a.after.find(([q])=>q===b)?.[1];
   if(!d)continue;
   const siblings=a.members.some(q=>sibs(q).some(s=>of.get(s)===b));
   const together=a.members.some(i=>b.members.some(j=>fam(i)&&fam(i)===fam(j)&&parents(i).some(p=>of.get(p)?.direct)));
   const small=together&&!a.members.concat(b.members).some(i=>by(i).possibleParent)&&(a.direct||b.direct||a.members.some(q=>parents(q).some(t=>children(t).some(j=>of.get(j)?.direct))))&&a.members.some(i=>parents(i).some(p=>children(p).length<=3&&children(p).filter(j=>children(j).length).length<=1));
   if(siblings||a.direct&&b.direct)eq(a,b,d,!small&&!a.members.some(q=>data.some(f=>f.inward&&f.c.includes(q))));
   if(a.row===-2&&b.direct&&!a.direct&&of.get(parents(a.members[0])[0])?.rank>of.get(parents(b.members[0])[0])?.rank)eq(a,b,d,false);
   if(a.members.some(i=>fam(i)?.children.length>=7)&&siblings)eq(a,b,d+cardW*.22,true);

  }
 }
 for(const r of rows.keys()){
  const a=rows.get(r);
  let x=0;
  for(const u of a.filter(q=>q.rank>anchor.rank&&q!==self)){x+=u.radius+40;u.x=x;x+=u.radius+40}
  x=0;
  for(const u of a.filter(q=>q.rank<anchor.rank).reverse()){x-=u.radius+40;u.x=x;x-=u.radius+40}
 }
 // The main canvas has independent surname corridors. Coordinates are
 // card pitches, with Zinaida as the left edge of the Babkin households.
 const chart=new Map(),pitch=cardW+42;
 function run(start,list,stride=1){
  list.forEach((n,i)=>chart.set('I'+n,(start+i*stride)*pitch));
 }
 if(all&&vis.has(db.start)){
  run(-(brothers.length/2),[...brothers.slice(0,split),home,...brothers.slice(split)].map(i=>Number(i.slice(1))));run(-.5,[4,5]);
  // Each fork owns a horizontal span. Grow outward from the central couple.
  const strip=(start,group,gap=1.28)=>{
   run(start,group);
   return start+group.length-1+gap;
  };
  const west=(end,group,gap=1.28)=>{run(end-group.length+1,group);return end-group.length+1-gap};
  const chek=west(-.65,[22,23,24,25]);
  const guestEnd=west(west(chek,[9,15]),[19,18]);
  const mat=west(guestEnd,[84,85,86,87,88,89]);
  const at=n=>chart.get('I'+n)/pitch;
  const middle=(a,b)=>(at(a)+at(b))/2;
  west(mat,[8,13]);west(mat-2.25,[79,78,83,82]);
  chart.set('I20',mid([chart.get('I19'),chart.get('I18')]));run(at(79),[80,81]);
  run(at(8)-1,[90,14]);run(at(90)-1.5,[92,91,95,94]);
  run(at(90),[93,97,96]);
  for(const [left,right,pair,older] of [[78,8,[27,76],[98,99]],[13,89,[28,77],[100,101]],[18,9,[16,17],[]]]){
   const start=middle(left,right)-.5;
   run(start,pair);run(start,older);
  }
  run(middle(15,25),[26]);run(at(26),[29]);
  // Keep the Gostev siblings on Vyacheslav's side of the couple.
  run(at(89),[6,7,21]);
  // The brothers share a father. Fyodor's descendants extend away from Lavrenty.
  west(at(79)-1.4,[256,255,254,253,252,251]);
  run(at(256),[257,258]);run(at(253)-.5,[259,260]);
  run(middle(256,251),[249]);run(middle(249,27),[250]);
  run(middle(249,27),[98]);
  run(.65,[31,32]);run(.65,[69,61]);
  // Natalya over Nadezhda. The Fomichev children stay on their parents' columns.
  run(2.2,[30,10]);
  const peter=strip(at(10),[38],1.38);
  const vasily=strip(peter,[70,39],1.32);
  const ivan=strip(vasily,[40],1.35);
  strip(ivan,[34,35]);
  run(middle(38,34),[36]);
  run(peter,[41,42]);
  run(at(10)+1.08,[33,11,12]);
  const edge=chart.get('I35')/pitch;
  const east=(x,list,stride)=>run(edge+x,list,stride);
  // Each run is a household. Keep spouses close and leave a wider gap between sibling groups.
  east(5.55,[104,67]);
  // Ivan is the right edge of his father's household. Keep the space
  // above Arina and Arkhip free of Ivan's collateral relatives.
  const brothersOfIvan=visibleKids('I216').filter(id=>id!=='I171').map(id=>Number(id.slice(1)));
  const ivanEdge=edge+6.05;
  run(ivanEdge-brothersOfIvan.length,brothersOfIvan);
  run(ivanEdge,[171,108,107]);
  run(ivanEdge-brothersOfIvan.length/2,[216]);
  east(13.45,[112,113,129,111,172,127,128]);
  east(14.45,[154,114,156,115,151,150,173]);
  east(14.95,[155]);east(16.5,[157,158]);east(18.9,[152,153]);
  east(.5,[141,105,106]);east(6.7,[102,117]);east(8.72,[103]);east(11.98,[63,64]);
  east(0,[142,143,144,146,145]);east(2.85,[148,149,147]);
  east(5.36,[140,139]);east(7.52,[138,137,118]);
  // The Babkin–Starikov marriage is the cut between both full pedigrees,
  // including the raised grandchildren of Matvey and all lateral households.
  const westLimit=Math.max(...chart.values())/pitch;
  const husband=westLimit+.72;
  const michael=at(63);
  run(michael-1,[203,136]);
  const step=(husband-michael)/4;
  run(michael+step,[65,66,135],step);
  run(husband,[37,62]);
  // Pack Foma's two collateral households before the direct Starikov line.
  // Reserve the entire space above Irina for her Zemlyakov ancestors.
  const lateral=(start,father,wife)=>{
   const kids=children('I'+father).map(id=>Number(id.slice(1)));
   const next=strip(start,kids,1.35);
   run(start+(kids.length-1)/2,[father,wife]);
   return next;
  };
  const mainStart=lateral(lateral(at(62)+.24,190,191),196,197);
  run(mainStart,[187,186,188,167,289]);
  run(middle(187,167),[168,185]);
  run(middle(190,168),[182,183]);run(at(182),[184]);
  const stem=at(167);
  run(stem-2,[189]);run(stem-.75,[169,292,290,291,206,207,165,166]);
  run(at(169)-1,[208,209,293,294,295]);
  run(at(165)-.75,[204,205,161,162]);
  run(at(161)-2.5,[261,163,262,164]);
  // Bound the entire Gorekin household between Dmitry and Irina's family.
  const g=at(162);
  run(g+.45,[263,264,273,274,271,272]);
  run(g+1.6,[265,266]);run(middle(265,266),[267]);
  run(at(272)+1.28,[285,286,287,288]);
  run(g+1,[270,268,269]);
  run(middle(285,288)-.5,[276,284]);run(middle(268,276),[275]);
  run(at(275)+1.2,[278,281]);run(at(284)+1.25,[279,282]);
  run(at(279),[280]);run(at(282),[283]);
  run(middle(275,282),[277]);
  const gorekinEnd=Math.max(...Array.from({length:26},(_,j)=>at(263+j)));
  run(gorekinEnd,[68,159]);
  run(middle(68,159),[160,174,210,239]);
  const isay=at(159)+.32;
  run(isay,[180,222,178,179,181]);
  run(middle(180,181)-.5,[176,177]);
  // Use Irina's left boundary at every level of the Zemlyakov branch.
  run(at(176)-1,[175,227]);
  run(at(177)+1.2,[296,297,298]);
  run(middle(177,298),[218,299]);
  run(at(299)+1.4,[229,230,231,228]);
  // Leave a clear approach to Prokofiy above the right-hand branch.
  run(at(175)+.55,[223,224]);
  run(at(223)-.5,[225,226]);
  run(at(228)-1,[232]);run(at(228)+1,[233]);
  run(at(232),[234]);run(at(233)-.5,[235,236]);
  run(at(234)-.5,[237,238]);
  // Fit each household, including a partner, between the first child
  // and the far end of the rail. Recompute the span on family updates.
  const households=children('I37').filter(i=>i!=='I35').map(i=>
   [i,...mates(i)].map(key=>Number(key.slice(1))));
  const occupied=households.reduce((n,list)=>n+list.length-1,0);
  const end=2*mean(parents('I35').map(i=>chart.get(i)/pitch))-edge;
  const spacing=Math.min(2.4,(end-edge-occupied)/households.length);
  let col=edge+.65;
  for(const group of households){
   col+=spacing;run(col,group);col+=group.length-1;
  }
  run(edge+spacing+.49,children('I43').map(id=>Number(id.slice(1))),1.12);
  for(const [a,b] of [[44,56],[45,57],[46,58]])run(chart.get('I'+a)/pitch+.5,[b]);
  const gal=chart.get('I47')/pitch-1;
  run(gal,[59,73,60,72]);run(gal,[74,75]);
 }
 const curated=all&&[...vis].every(id=>Number.isFinite(chart.get(id)))&&new Set(children('I37').map(id=>chart.get(id))).size===children('I37').length;
 if(curated)for(const f of data)f.c.sort((a,b)=>chart.get(a)-chart.get(b));
 if(!curated)for(let pass=0;pass<3100;pass++){
  if(pass<640)for(const apply of goals)apply(.36*(1-pass/640));
  let residual=0;
  for(const apply of rules)residual=Math.max(residual,apply(1.60));
  if(pass>640&&residual<.025)break;
 }
 positions.clear();
 for(const id of vis)positions.set(id,{x:curated?chart.get(id):Math.round(x(id)*2)/2,row:of.get(id).row,curated});
 edges=data;
 if(all)lastMap={ids:vis,width:cardW,positions:[...positions].map(([id,p])=>[id,{...p}]),edges,gens:rows.size};
 updateCounts(rows.size)
}

let kin;
function classify(id,scope=mode){
 function walk(next){
  const found=new Set([id]);
  for(let q of found)for(let n of next(q))found.add(n);
  found.delete(id);return found
 }
 const up=walk(scope==="line"?shownParents:parents),down=walk(children);
 const related=new Set([id]);
 for(let q of related){
  for(let [,ids] of relatives(q))for(let n of ids)related.add(n);
  for(const n of across(q))related.add(n);
 }
 if(scope==='all'&&(archOnly.has(id)||archView&&id==="I107")){
  related.clear();for(const q of archIds)related.add(q);
 }else if(scope==='all')for(const q of archOnly)related.delete(q);
 // Partition this view before building its counters and lists. A person in
 // another tree must not also appear in this view's direct relatives.
 for(const group of [up,down])for(const q of group)if(!related.has(q))group.delete(q);
 const direct=new Set([...up,...down]);
 const documented=walk(q=>parents(q).filter(n=>!uncertainParent(n,q)));
 const documentedDown=walk(q=>children(q).filter(n=>!uncertainParent(q,n)));
 const tentative=new Set([...up].filter(i=>!documented.has(i)));
 const tentativeDown=new Set([...down].filter(i=>!documentedDown.has(i)));
 const others=[...related].filter(q=>q!==id&&!direct.has(q));
 return {up,down,direct,others,related,tentative,tentativeDown}
}
function kindText(id){
 if(mode==='line'&&id==='I107'&&pos('I67')&&!kin.up.has(id)&&root!==id)return 'Отчим Филата';
 if(id===root)return 'В центре дерева';
 if(kin.tentative.has(id))return 'Возможная линия предков';
 if(kin.tentativeDown.has(id))return 'Возможная линия потомков';
 if(kin.up.has(id))return 'Прямая линия · Предок';
 if(kin.down.has(id))return 'Прямая линия · Потомок';
 if(!kin.related.has(id))return 'Отдельная ветвь · откройте на дереве';
 if(coParents(root,id))return 'Предполагаемая связь по детям';
 if(divorced(root,id))return by(id).sex==='M'?'Бывший муж':'Бывшая жена';
 return mates(root).includes(id)?'Другая ветвь · Партнёр':'Другая ветвь'
}
function classifyForMap(id){return classify(id,'all').related.size}
function updateCounts(gens){
 const all=mode==='all',anc=all?classify(root,'line').up.size:kin.up.size,n=all?kin.related.size:archOnly.has(root)||archView&&root==='I107'?archIds.size:classifyForMap(root);
 const count=all?n+' '+word(n,'человек','человека','человек'):anc+' '+word(anc,'предок','предка','предков');
 $('#count').innerHTML=count+'<b></b>'+gens+' '+word(gens,'поколение','поколения','поколений')+(db.example?'<b></b>Пример':'')+icon('more');
 const guessed=kin.tentative.size;
 if(guessed&&!all)$('#count').insertAdjacentHTML('beforeend','<span class="hypothesisCount">Из них по версии — '+guessed+'</span>');
 $('#count').title='Состав дерева. В центре — '+nick(by(root))+(guessed?'. Возможных предков — '+guessed:'');
 $('#lineCount').textContent=anc;$('#allCount').textContent=n;
 $('#branches').hidden=!all;
 $('#directCount').textContent=kin.direct.size;$('#otherCount').textContent=kin.others.length;
 $('#branches').title='В центре — '+nick(by(root))+'. В счётчики ветвей этот человек не входит.';
}
function showBreakdown(group){
 const names=db.people.filter(p=>p.given||p.surname).length;
 const block=(s,arr)=>arr.length?'<h3>'+s+' · '+arr.length+'</h3>'+arr.map(q=>row(by(q))).join(''):'';
 const all=group==='all';
 const parts=all||group==='direct',others=all||group==='other';
 let html='<div class="summary-root"><small>В центре дерева</small>'+row(by(root))+'</div>';
 if(all)html+='<p class="minor">Всего в дереве '+db.people.length+' '+word(db.people.length,'человек','человека','человек')+'. С известным именем или фамилией — '+names+'. В число предков сам человек не входит.</p>';
 const guesses=db.people.filter(t=>t.inferred&&(all||(parts?kin.direct.has(t.id):kin.others.includes(t.id)))).length;
 if(guesses)html+='<p class="minor">Записей по отчеству — '+guesses+'. Они отмечены знаком «?» и требуют проверки.</p>';
 if(parts)html+=block('Прямые предки',[...kin.up].filter(i=>!kin.tentative.has(i)))+block('Возможная линия предков',[...kin.tentative])+
  block('Прямые потомки',[...kin.down].filter(i=>!kin.tentativeDown.has(i)))+block('Возможная линия потомков',[...kin.tentativeDown]);
 if(others)html+=block('Другие ветви',kin.others);
 if(all)html+=block('Вне текущего дерева',db.people.map(p=>p.id).filter(i=>!kin.related.has(i)));
 if(!all&&!(parts?kin.direct.size:kin.others.length))html+='<p class="minor">В этой группе пока нет записей.</p>';
 dialog(all?'Состав дерева':parts?'Прямая линия':'Другие ветви',html)
}
function dates(p){
 const yr=v=>v?.endsWith('(?)')?year(v)+' (?)':year(v)||v;
 const date=v=>v?(/^(ок\.|~|ABT|≈)/i.test(v)?'ок. ':/^до /i.test(v)?'до ':/^после /i.test(v)?'после ':'')+yr(v):'';
 const b=date(p.birth),d=date(p.death);
 return b&&d?b+' — '+d:b?'род. '+b:d?'ум. '+d:''
}
function zoomName(p){
 const token=v=>'<span class="namePart">'+esc(v)+'</span>';
 if(p.label)return '<strong>'+token(p.label)+'</strong>';
 const family=p.surname?'<strong>'+token(p.surname)+'</strong>':'';
 const words=(p.noGiven?'… ':'').concat(p.given.trim()).split(/\s+/);
 const given=p.given?'<span class="given">'+words.map(token).join(' ')+'</span>':'';
 return family+given||'<strong>'+token(nick(p))+'</strong>'
}
// Overview labels describe branches, never modify the personal names in the archive.
const branchesById=new Map();
function familyPlural(value){
 return value.trim().replace(/\s*\(\?\)$/,'').replace(/(ов|ев|ёв|ин|ын)а?$/iu,'$1ы').replace(/([сц]к)(ий|ая)$/iu,'$1ие')
}
function collectBranches(){
 branchesById.clear();
 const hues=new Map([['горекины',191],['шатарины',9],['матасовы',153],['гостевы',263],['курбатовы',32],['шакины',354],['раскосовы',200],['дюковы',208],['радины',315],['пятковы',28],['чекаловы',210],['алимовы',185],['бабкины',348],['стариковы',35],['земляковы',104],['глазуновы',279],['сидоровы',117],['скогоревы',325],['захаровы',45],['фалины',88],['чибисовы',234],['фомичёвы',307],['ивановы',16]]);
 function branch(id,seen=new Set()){
  if(branchesById.has(id))return branchesById.get(id);
  if(seen.has(id))return '';
  seen.add(id);
  const own=familyPlural(by(id).surname||by(id).maiden);
  const ps=parents(id).slice().sort((a,b)=>(by(b).sex==='M')-(by(a).sex==='M'));
  const name=own||ps.map(i=>branch(i,seen)).find(Boolean)||'';
  branchesById.set(id,name);
  return name
 }
 for(const p of db.people)branch(p.id);
 const colors=new Map();
 for(const name of new Set([...branchesById.values(), ...db.people.flatMap(p=>[familyPlural(p.maiden),familyPlural(p.married)])])){
  const k=name.toLowerCase();
  let hue=hues.get(k);
  if(hue==null){
   hue=Array.from(k).reduce((a,c)=>(a*31+c.codePointAt(0))%360,0);
   for(let j=0;j<20&&[...hues.values()].some(h=>180-Math.abs(180-Math.abs(h-hue))<37);j++)hue=(hue+137)%360;
   hues.set(k,hue)
  }
  colors.set(name,name?'--paper:hsl('+hue+' 50% 90%);--letter:hsl('+hue+' 53% 23%);--branch:hsl('+hue+' 44% 42%)':'--paper:#efeee8;--letter:#67685f;--branch:#93958a')
 }

 for(const [id,name] of branchesById){
  const p=by(id),obj={name,style:colors.get(name)};
  if(p.sex==='F'&&p.wed==='Y'){
   const husband=mates(id).map(by).find(m=>m.sex==='M'&&positions.has(m.id))||mates(id).map(by).find(m=>m.sex==='M');
   const married=familyPlural(p.married||(!p.marriedUnknown&&husband?.surname)||''),birth=familyPlural(p.maiden);
   obj.halves=[married,birth];
   if(husband&&pos(husband.id)&&pos(id)&&pos(husband.id).x>pos(id).x)obj.halves.reverse();
   obj.legend='В браке — '+(p.married||married||'—')+', девичья — '+(p.maiden||'—');
   obj.style+=';'+obj.halves.map((key,i)=>colors.get(key).replaceAll('--','--side'+i+'-')).join(';')
  }
  branchesById.set(id,obj)
 }

}
// Native text. Only the camera scales. All label layers share the same card.
function compactLabel(p){
 const first=p.noGiven?'Имя не установлено':p.given.split(' ')[0]||p.label||'Имя неизвестно';
 const words=p.label?p.label.split(' '):[p.surname,...(p.noGiven?'… '+p.given:p.given).split(' ')].filter(Boolean);
 const lines=words.map((w,i)=>'<span'+(!i&&p.surname?' class="headline"':'')+'>'+esc(w)+'</span>').join('');
 return '<span class="short-name" aria-hidden="true"><b>'+esc(first)+'</b></span><span class="read-name" aria-hidden="true">'+lines+'</span>'
}
function branchLabel(id){
 const {halves,name}=branchesById.get(id);
 if(halves)return '<span class="surnamePair" aria-hidden="true">'+halves.map((s,i)=>'<span class="side side'+i+'">'+esc(s?s[0]:'—')+'</span>').join('')+'</span>';
 return '<span class="mono" aria-hidden="true">'+esc(name?name[0].toUpperCase():'—')+'</span>'
}
function wireColor(a){
 const id=[...a.p,...a.c].find(i=>branchesById.get(i)?.name);
 return id?branchesById.get(id).style:'--branch:#93958a'
}
// Read natural widths once after layout, then write sizes in a separate pass.
// These sizes stay constant throughout pan, hover, and wheel events.
function prepareLabels(){
 const narrow=cardW<240, available=cardW-(narrow?24:110);
 const sizes=$$('#nodes .person').map(button=>{
  const short=button.querySelector('.short-name b'),name=button.querySelector('.read-name');
  const w=Math.max(1,...Array.from(name.children,part=>part.offsetWidth));
  const size=Math.floor(Math.min(narrow?26:29,32*available/w,(button.clientHeight-(narrow?84:22))/(name.children.length*1.1)));
  const fit=width=>Math.floor(32*width/Math.max(1,short.offsetWidth));
  return {short,name,size,wide:Math.min(58,fit(cardW-26)),small:Math.min(40,fit(available))}
 });
 for(const {short,name,size,wide,small} of sizes){
  name.style.fontSize=Math.max(10,size)+'px';
  short.style.setProperty('--wide-name',wide+'px');
  short.style.setProperty('--small-name',small+'px');
 }
}
const blend=(a,b,f)=>a+(b-a)*f;
let labelMode=-1;
let wireZoom=0;
function refreshLabels(){
 // Keep inherited SVG variables off the thousands of card descendants.
 if(!wireZoom||Math.abs(z-wireZoom)>.085*wireZoom){
  const lines=$('#links').style;
  wireZoom=z;
  lines.setProperty('--wire-width',(Math.min(3.6,1.65+z*1.85)/z).toFixed(2)+'px');
  lines.setProperty('--halo-width',(Math.min(9,4.7+z*4.4)/z).toFixed(2)+'px');
  lines.setProperty('--trace-width',(Math.min(6.3,3.2+z*3.1)/z).toFixed(2)+'px');
  lines.setProperty('--dash-unit',Math.max(1,.46/z).toFixed(2)+'px');
 }
 const next=z<.185?0:z<.345?1:z<.375?2:z<.76?3:4;
 if(next===labelMode)return;
 labelMode=next;
 sky.classList.toggle('initials',next===0);
 sky.classList.toggle('family-view',next<=1);
 sky.classList.toggle('names-only',next===1||next===2);
 sky.classList.toggle('reading',next===3);
 sky.classList.toggle('simple',next<4);
}

function cardText(p){
 const subtitle=[p.occupation,p.caption].filter(Boolean).join(" · "),years=[p.memorial?life(p):dates(p),p.memorial].filter(Boolean).join(' · ');
 const identity=zoomName(p)+(p.hypothesis?'<span class="approx" title="'+esc(p.hypothesis)+'">?</span>':p.reconstructed?'<span class="approx" title="'+esc(p.reconstructed)+'">≈</span>':'');
 return identity+(missingMiddle(p)?'<span class="missing">(отчество неизвестно)</span>':'')+(subtitle?'<span class="work">'+esc(subtitle)+'</span>':'')+(years?'<small>'+esc(years)+'</small>':'');

}
// Include people outside the current view so switching modes never changes the card size.
function measureRows(){
 // Measure the full card even if the current zoom uses a compact overlay.
 const nodes=$('#nodes');
 const cards=$$('#nodes .node');
 const test=document.createElement('div');
 test.setAttribute('aria-hidden','true');test.style.visibility='hidden';
 test.innerHTML=db.people.filter(t=>!positions.has(t.id)).map(t=>'<div class="node'+(!t.given&&!t.surname?' unknown':'')+'"><button class="person" disabled><span class="portrait"></span><span class="txt">'+cardText(t)+'</span></button></div>').join('');
 nodes.classList.add('measuring');
 nodes.append(test);
 const tallest=Math.max(cardH,...[...cards,...test.children].map(el=>el.offsetHeight));
 const h=Math.ceil(tallest/2)*2;
 test.remove();
 nodes.classList.remove('measuring');
 arrangeRows(h,cards);
}
function arrangeRows(h,cards){
 const lift=new Map(),tier=h+ordinaryGap();
 if(pos(db.start)?.curated){
  for(const n of [155,157,158,152,153,148,149,147,20,41,42,267])lift.set('I'+n,tier);
 }
 const rows=[...new Set([...positions.values()].map(p=>p.row))].sort((a,b)=>a-b);
 const expanded=new Set([...lift.keys()].map(id=>pos(id).row));
 const ys=new Map();
 let y=0;
 for(const row of rows){
  if(expanded.has(row))y+=tier;
  ys.set(row,y);
  y+=h+rowGap();
 }
 const origin=ys.get(0)??ys.get(pos(root).row);
 for(const [row,y] of ys)ys.set(row,y-origin);
 for(const [id,pt] of positions){
  pt.h=h;pt.lift=pt.curated?(lift.get(id)||0):0;
  pt.y=ys.get(pt.row)-pt.lift;
 }
 for(const el of cards){
  const pt=positions.get(el.dataset.id);
  el.style.height=h+'px';el.style.top=pt.y+'px'
 }
 const pts=[...positions.values()],xs=pts.map(p=>p.x);
 bb={x1:Math.min(...xs)-cardW/2-18,x2:Math.max(...xs)+cardW/2+18,y1:Math.min(...pts.map(p=>p.y-p.h/2))-14,y2:Math.max(...pts.map(p=>p.y+p.h/2))+18};
 if(separateZemlyakovs()&&pos('I216')&&pos('I218'))bb.y1-=Math.max(60,rowGap()*.52);
}
const pathsHeart='M0 5S-6 1-6-2a3.3 3.3 0 016-1.6A3.3 3.3 0 016-2Q6 1 0 5Z';

const pos=id=>positions.get(id);
function planWires(){
 const routes=edges.map((f,k)=>{
  const stepY=pos((f.c[0]||f.p[0])).h+rowGap(f.row);
  const xs=f.c.map(id=>pos(id).x);
  const x=f.p.length?mean(f.p.map(id=>pos(id).x)):mid(xs);
  const y=f.p.length?pos(f.p[0]).y:pos(f.c[0]).y-stepY;
  const left=Math.min(x,...xs),right=Math.max(x,...xs);
  const low=f.c.length?Math.min(...f.c.map(i=>pos(i).y-pos(i).h/2)):y+stepY-cardH/2;
  const floor=f.p.length?y+pos(f.p[0]).h/2:low-rowGap(f.row);
  const span=low-floor;
  // The target tier defines the shared rail. Only overlapping runs
  // need separate lanes. Keep the centre clear of unrelated cards.
  const stacked=span>rowGap()+1;
  const obstacle=stacked&&[...positions.values()].some(p=>p.y>floor&&p.y<low&&p.x+cardW/2>left-20&&p.x-cardW/2<right+20);
  const lane=obstacle?ordinaryGap():Math.min(span,rowGap());
  const ratio=Math.max(.4,Math.min(.6,.5+(spacingY.turn-80)*.002));
  let rail=low-lane*ratio;
  return {...f,x,y,left,right,k,rail,from:f.p.length===2?y+11:floor,to:low}
 });
 // Disjoint horizontal spans use the same height. A shared interval uses separate lanes.
 for(const level of new Set(routes.map(a=>a.row))){
  const group=routes.filter(a=>a.row===level).sort((a,b)=>a.x-b.x);
  const sorted=group.filter(a=>a.c.length);

  const packed=[];
  for(const a of sorted.filter(a=>a.right-a.left>=1).sort((a,b)=>a.left-b.left)){
   const tail=packed[packed.length-1];
   if(!tail||a.left>tail.end+14||Math.abs(a.to-tail.items[0].to)>1)packed.push({end:a.right,items:[a]});
   else{tail.items.push(a);tail.end=Math.max(tail.end,a.right)}
  }
  for(const {items} of packed){
   if(items.length===1){if(!items[0].p.length)items[0].rail-=8;continue}
   const lanes=[];
   for(const a of items.sort((a,b)=>a.x-b.x)){
    if(!a.p.length||a.x<mid(a.c.map(id=>pos(id).x)))lanes.unshift(a);
    else lanes.push(a);
   }
   const pitch=Math.min(48,(rowGap(level)-76)/(lanes.length-1));
   lanes.forEach((a,i)=>a.rail+=(i-(lanes.length-1)/2)*pitch);
  }
 }
 return routes
}
// Each family has one trunk and one sibling bar. Render only the selected arms when following a path.
// Snap close taps onto one vertical. This avoids two tiny opposing
// bends while keeping the attachment inside the child's top edge.
function tapX(f,id){
 const x=pos(id).x;
 return Math.abs(x-f.x)<Math.min(52,cardW/4)?f.x:x;
}
function branchGeometry(a,ports=null){
 const {x,y,from,to,rail}=a;
 let d='',marks='';
 const pair=a.p.length===2,pa=ports?a.p.filter(id=>ports.includes(id)):a.p;
 const ch=ports?a.c.filter(id=>ports.includes(id)):a.c;
 const xs=ch.map(id=>tapX(a,id)).sort((a,b)=>a-b);
 if(pair&&pa.length){
  for(const id of pa){
   let X=pos(id).x;
   d+='M'+(X+Math.sign(x-X)*cardW/2)+' '+y+'H'+x;
  }
  const marker=a.divorced?'<path d="M-5 5L1 -5M-1 5L5 -5" fill="none" stroke="currentColor" stroke-width="1.6"><title>Брак расторгнут</title></path>':a.coParentsOnly?'<text y="4.5" text-anchor="middle" fill="currentColor" font-size="14"><title>Родители. Венчание не установлено</title>·</text>':P(pathsHeart,.55,'var(--gold)','var(--gold)');
  marks+='<g transform="translate('+x+' '+y+')"><circle r="11.5" fill="var(--bar)" stroke="currentColor" stroke-opacity=".4"/>'+marker+'</g>'
 }
 if(!xs.length)return {d,marks};
 const taps=pa.length?[...xs,x]:xs;
 let lo=Math.min(...taps),hi=Math.max(...taps);
 const stem=(at,yy,sign)=>{
  const dir=at===lo?1:at===hi?-1:0;
  let bend=dir&&lo!==hi&&taps.filter(v=>v===at).length===1?
   Math.min(18,...taps.filter(v=>v!==at).map(v=>Math.abs(at-v)/2),Math.abs(yy-rail)/2):0;
  d+='M'+at+' '+yy+'V'+(rail-sign*bend);
  if(bend)d+='Q'+at+' '+rail+' '+(at+dir*bend)+' '+rail;
  return at+dir*bend
 };
 const joint=ch.map(id=>stem(tapX(a,id),pos(id).y-pos(id).h/2,-1));
 if(pa.length)joint.push(stem(x,from,1));
 if(hi>lo)d+='M'+Math.min(...joint)+' '+rail+'H'+Math.max(...joint);
 return {d,marks}
}
// The two routes to a stepson enter on separate ports. They do not
// share the heart of a couple, or a junction with the biological rail.
function householdLink(a){
 const [older,younger]=a.p.slice().sort((i,j)=>pos(i).y-pos(j).y);
 const top=pos(older),low=pos(younger),guess=a.bridge.kind==='guess';
 const start=top.y+top.h/2,end=low.y-low.h/2;
 const dir=low.x>=top.x?1:-1,x1=top.x+cardW*.24*dir,x2=low.x+cardW*(guess?.23:-.23*dir);
 const r=Math.min(19,Math.abs(x2-x1)/3),s=Math.sign(x2-x1),y=blend(start,end,end-start>520?(guess?.69:.88):(guess?.23:.77));
 const d='M'+x1+' '+start+' V'+(y-r)+' q0 '+r+' '+(s*r)+' '+r+' H'+(x2-s*r)+' q'+(s*r)+' 0 '+(s*r)+' '+r+' V'+end;
 const title=guess?'Возможный отец':older==='I107'?'Архип · отчим Филата':'Отчим и пасынок';
 const cx=blend(x1,x2,guess?.54:.5),w=guess?220:older==='I107'?248:210;
 return '<g class="household '+(guess?'guess':'step')+'"><title>'+title+'</title><path class="halo" d="'+d+'"/><path class="wire" d="'+d+'"/>'+
  '<g class="bond" transform="translate('+cx+' '+y+')"><rect x="'+(-w/2)+'" y="-19" width="'+w+'" height="38" rx="19"/><text y="7" text-anchor="middle">'+title+'</text></g></g>';
}
// Keep the shared pedigree outside the generation bands. The right drop
// crosses a sibling bar, so leave a small knockout there to avoid a junction.
function sharedLink(){
 const father=pos('I216'),son=pos('I218');
 const y=bb.y1+18,x=father.x+cardW/2,r=21;
 const turn=x+Math.min(cardW*.32,68);
 const d='M'+x+' '+father.y+' H'+(turn-r)+' Q'+turn+' '+father.y+' '+turn+' '+(father.y-r)+
  ' V'+(y+r)+' Q'+turn+' '+y+' '+(turn+r)+' '+y+
  ' H'+(son.x-r)+' Q'+son.x+' '+y+' '+son.x+' '+(y+r)+' V'+(son.y-son.h/2);
 return '<title>Семён Петрович Земляков → сын Прокофий → дочь Марина</title>'+
  '<path class="wire-gap" d="'+d+'"/><path class="wire" d="'+d+'"/>';
}
function inkRoute(a,ports){
 if(a.bridge?.kind==='shared')return sharedLink();
 if(a.bridge)return householdLink(a);
 const {d,marks}=branchGeometry(a,ports);
 let out='<path class="halo" d="'+d+'"/><path class="wire" d="'+d+'"/>';
 for(const id of a.c){
  if(ports&&!ports.includes(id))continue;
  const selected=ports&&a.p.filter(p=>ports.includes(p));
  const uncertain=!ports?a.p.some(p=>uncertainParent(p,id)):
   selected.length?selected.some(p=>uncertainParent(p,id)):
   ports.some(q=>q!==id&&a.c.includes(q)&&uncertainSiblings(id,q));
  if(!uncertain||(a.coParentsOnly&&id==='I67'))continue;
  const x=tapX(a,id),top=a.rail+18,end=pos(id).y-pos(id).h/2;
  const part='M'+x+' '+top+' V'+end;
  out+='<path class="halo" d="'+part+'"/><path class="wire maybe" d="'+part+'"/>'+
   '<g class="query" transform="translate('+x+' '+(end-24)+')"><title>Родство требует проверки</title><circle r="15"/><text y="7" text-anchor="middle">?</text></g>';
 }
 return out+marks;
}
function wires(){
 links=planWires();
 if(separateZemlyakovs()&&pos('I216')&&pos('I218')){
  links.push({k:links.length,p:['I218','I216'],c:[],bridge:{kind:'shared',fromId:'I218',toId:'I216',label:'Отец',back:'Сын'}});
 }
 for(const bridge of bridges){
  const pair=[bridge.fromId,bridge.toId];
  if(pair.every(pos))links.push({k:links.length,p:pair,c:[],bridge});
 }
 $('#links').innerHTML=links.map(a=>'<g class="knot" data-group="'+a.k+'" style="'+wireColor(a)+';color:var(--branch)">'+inkRoute(a)+'</g>').join('')+'<g id="traced"></g>'
}
function routeTo(id){
 if(!positions.has(id)||id===root)return [];
 let todo=[root],back=new Map([[root,null]]);
 for(let q of todo){
  if(back.has(id))break;
  for(let f of links){
   const ids=f.p.concat(f.c);
   if(!ids.includes(q))continue;
   for(const other of ids)if(!back.has(other)){
    back.set(other,{from:q,to:other,f});todo.push(other)
   }
  }
 }
 let steps=[];
 for(let s=back.get(id);s;s=back.get(s.from))steps.unshift(s);
 return steps
}
function relation(s){
 if(s.f.bridge)return s.from===s.f.bridge.fromId?s.f.bridge.label:s.f.bridge.back;
 const child=s.f.c.includes(s.to),startChild=s.f.c.includes(s.from);
 const sex=by(s.to).sex;
 if(s.f.coParentsOnly&&!child&&!startChild)return 'Связь по детям';
 if(s.f.divorced&&!child&&!startChild)return sex==='M'?'Бывший муж':'Бывшая жена';
 if(startChild&&!child&&uncertainParent(s.to,s.from))return sex==='F'?'Возможная мать':'Возможный отец';
 if(child&&!startChild&&uncertainParent(s.from,s.to))return sex==='F'?'Возможная дочь':'Возможный сын';
 if(child&&startChild&&uncertainSiblings(s.from,s.to))return sex==='F'?'Возможная сестра':'Возможный брат';
 const label=child?(startChild?['Брат','Сестра','Брат или сестра']:['Сын','Дочь','Ребёнок']):
  (startChild?['Отец','Мать','Родитель']:['Партнёр','Партнёрша','Партнёр']);
 return label[sex==='M'?0:sex==='F'?1:2]
}
function light(ids,groups,steps=[]){
 const enabled=ids.size>0;
 sky.classList.toggle('lit',enabled);
 $$('#nodes .node').forEach(el=>{
  const id=el.querySelector('[data-person]').dataset.person;
  el.classList.toggle('lit-person',ids.has(id));
  el.classList.toggle('endpoint',id===activeTrail)
 });
 $$('#links .knot').forEach(el=>el.classList.toggle('lit-group',groups.has(Number(el.dataset.group))));
 $('#traced').innerHTML=steps.map(s=>inkRoute(s.f,[s.from,s.to])).join('');
}
function emphasize(group){
 cancelHover();
 if(choosing||activeTrail||moving)return;
 const ids=new Set(group==='direct'?kin.direct:kin.others);
 const groups=new Set();
 if(ids.size)for(const f of links)if(f.p.concat(f.c).some(i=>ids.has(i)))groups.add(f.k);
 if(group==='direct')ids.add(root);
 light(ids,groups);
 if(group==='direct'){
  light(ids,new Set());
  $('#traced').innerHTML=links.map(f=>{const keep=f.p.concat(f.c).filter(i=>ids.has(i));return (f.bridge?.kind==='shared' ? keep.length===2 : f.p.some(i=>ids.has(i))&&f.c.some(i=>ids.has(i)))?inkRoute(f,keep):''}).join('')
 }
}
for(const btn of $$('[data-group-view]')){
 btn.onpointerenter=e=>{if(e.pointerType!=='touch')emphasize(btn.dataset.groupView)};
 btn.onpointerleave=()=>peek(null);
 btn.onfocus=()=>emphasize(btn.dataset.groupView);btn.onblur=()=>peek(null)
}
// Commit the latest pointer hit once per paint, without a dwell timer.
let hoverFrame=0,hoverTarget=null;
function cancelHover(){
 if(hoverFrame)cancelAnimationFrame(hoverFrame);
 hoverFrame=0;hoverTarget=null;
}
function hoverIntent(id,e){
 if(motion||moving||choosing||activeTrail||D.open||e.pointerType==='touch')return;
 hoverTarget=id;
 if(hoverFrame||id===guidePerson)return;
 hoverFrame=requestAnimationFrame(()=>{
  hoverFrame=0;
  if(hoverTarget!==guidePerson&&!motion&&!moving&&!activeTrail&&!choosing&&!D.open&&guideRow===null)peek(hoverTarget);
 });
}
function peek(id){
 cancelHover();
 sky.classList.toggle('preview-kin',!!id&&!activeTrail&&!choosing);
 guidePerson=id;scalePaint();
 if(activeTrail||choosing||moving)return;
 let ids=new Set(),groups=new Set();
 if(id){
  ids.add(id);
  for(let a of links){
   const members=a.p.concat(a.c);
   if(!members.includes(id))continue;
   groups.add(a.k);members.forEach(q=>ids.add(q))
  }
 }
 light(ids,groups)
}
function pathBar(){
 const bar=$('#lineage'),toggle=$('#pathToggle');
 toggle.setAttribute('aria-pressed',String(!!(activeTrail||choosing)));
 toggle.lastElementChild.textContent=choosing||activeTrail?'Сбросить':'Путь родства';
 bar.hidden=!choosing&&!activeTrail;
 if(bar.hidden){bar.innerHTML='';return}
 if(choosing){bar.innerHTML='Выберите человека на дереве';return}
 const steps=routeTo(activeTrail);
 bar.innerHTML='<div class="routeKind">'+esc(kindText(activeTrail))+'</div><div class="chain">'+[root,...steps.map(s=>s.to)].map((q,i)=>'<button data-hop="'+q+'"><small>'+esc(i?relation(steps[i-1]):'Начало')+'</small>'+esc(nick(by(q)))+'</button>').join('<span class="dash"></span>')+'</div>';
}
function resetTrail(){
 cancelHover();sky.classList.remove('preview-kin');
 activeTrail=null;choosing=false;
 sky.classList.remove('choose');
 light(new Set(),new Set());pathBar()
}
function trace(id){
 cancelHover();sky.classList.remove('preview-kin');
 stopZoom();
 if(id===root){resetTrail();return}
 if(!kin.related.has(id)){msg('Между этими людьми пока нет связи');return}
 if(!positions.has(id)){mode='all';draw()}
 const steps=routeTo(id);
 if(!steps.length){resetTrail();msg('Между этими людьми пока нет связи');return}
 activeTrail=id;choosing=false;sky.classList.remove('choose');
 const selected=new Set([root,...steps.map(s=>s.to)]);
 light(selected,new Set(),steps);
 pathBar();
 const pts=[...selected].map(pos);
 if(steps.some(s=>s.f.bridge?.kind==='shared'))pts.push({x:pos('I218').x,y:bb.y1+18});
 for(let s of steps)if(s.f.c.includes(s.from)&&s.f.c.includes(s.to))
  pts.push({x:pos(s.from).x,y:s.f.rail});
 const xx=pts.map(p=>p.x),yy=pts.map(p=>p.y);
 const {left,top,w,h}=treeViewport();
 const hh=Math.max(...pts.map(t=>t.h||0),cardH);
 z=clamp(Math.min(1.13,(w-16)/(Math.max(...xx)-Math.min(...xx)+cardW),(h-12)/(Math.max(...yy)-Math.min(...yy)+hh+18)));
 tx=left+w/2-mid(xx)*z;ty=top+h/2-mid(yy)*z;paint()
}
function togglePath(){
 if(choosing||activeTrail){resetTrail();fit(true);return}
 resetTrail();choosing=true;sky.classList.add('choose');pathBar()
}
// Keep the entry view intact while browsing other households.
const branchViews=[];
function rememberView(){
 stopZoom();
 const w=sky.clientWidth,h=sky.clientHeight;
 const [anchor,p]=[...positions].reduce((a,b)=>{
  const distance=q=>Math.hypot(q.x*z+tx-w/2,q.y*z+ty-h/2);
  return distance(a[1])<=distance(b[1])?a:b
 });
 branchViews.push({archView,root,mode,z,anchor,x:(p.x*z+tx)/w,y:(p.y*z+ty)/h,trail:activeTrail,overview:lastOverview,w,h});
 if(branchViews.length>24)branchViews.splice(1,1);
}
function returnView(home=false){
 if(D.open)dismiss();
 const v=home?branchViews[0]:branchViews.pop();
 if(home)branchViews.length=0;
 if(!v){archView=false;root=db.start;mode='all';draw();fit(true);return}
 archView=v.archView;root=v.root;mode=v.mode;draw();
 if(v.trail)trace(v.trail);
 if(v.w!==sky.clientWidth||v.h!==sky.clientHeight){
  if(v.trail)return;
  if(v.overview){fit();return}
 }
 stopZoom();
 const p=pos(v.anchor);
 if(!p){fit(true);return}
 z=clamp(v.z);tx=sky.clientWidth*v.x-p.x*z;ty=sky.clientHeight*v.y-p.y*z;paint();
}
function visitBranch(id){
 if(D.open)dismiss();
 rememberView();
 archView=archOnly.has(id);root=archView?'I107':classify(db.start).related.has(id)?db.start:id;
 mode='all';draw();
 center(id,sky.clientWidth<600?.78:.92);
}
// These shortcuts only move the camera. The complete canvas stays intact.
const scenes={
 foma:['I182','I183','I168','I190','I196','I167','I202'],
 zem:['I218','I296','I297','I298','I299','I225','I226','I223','I224','I175','I227','I176','I177','I178','I179','I180','I181','I222','I159'],
 ivans:['I116','I122','I109','I107'],
 archip:['I107','I108','I109','I110','I111','I112','I113','I127','I128','I172'],
 babkin:['I107','I108','I171','I67','I104','I105','I106','I103'],
 children:['I37','I62',...children('I37'),...children('I37').flatMap(children)],
 alimov:['I30','I10','I33','I11','I34','I35','I36','I38','I39','I40','I41','I42','I70'],
 filat:['I67','I104',...children('I67')]
};
function visitScene(key){
 if(D.open)dismiss();
 rememberView();archView=['archip','ivans'].includes(key);root=archView?'I107':key==='zem'?'I176':db.start;mode='all';draw();
 const {left,top:inset,w,h}=treeViewport();
 let points=scenes[key].map(pos).filter(Boolean);
 const width=pts=>Math.max(...pts.map(q=>q.x))-Math.min(...pts.map(q=>q.x))+cardW+80;
 // At phone widths start on the two people named by the shortcut.
 if(w<(key==='alimov'?600:980)&&(w-84)/width(points)<.345){
  const pair={foma:['I182','I183'],zem:['I180','I222'],ivans:['I116','I122','I109'],archip:['I107','I109','I111'],babkin:['I107','I67'],children:['I37','I62'],alimov:['I10','I33','I11'],filat:['I67','I104']};
  points=pair[key].map(pos);
 }
 const top=Math.min(...points.map(q=>q.y-q.h/2)),bottom=Math.max(...points.map(q=>q.y+q.h/2));
 z=clamp(Math.min(.94,(w-84)/width(points),(h-24)/(bottom-top+50)));
 tx=left+w/2-mid(points.map(q=>q.x))*z;ty=inset+h/2-(top+bottom)*z/2;paint();
}
function branchMenu(){
 const jump=(id,title,sub)=>'<button class="row branch-choice" data-visit="'+id+'">'+avatar(by(id))+'<span><strong>'+esc(title)+'</strong><small>'+esc(sub)+'</small></span>'+icon('more')+'</button>';
 let html='<button class="row branch-home" data-go="returnHome">'+icon('back')+(branchViews.length?'К моей ветке · прежний вид':'К началу дерева')+'</button>';
 if(branchViews.length>1)html+='<button class="row" data-go="backView">'+icon('back')+'На шаг назад</button>';
 html+='<h3>Отдельные деревья</h3><div class="scene-list"><button data-go="archip">Архип и Арина · семья и предки</button><button data-visit="I211">Земляковы · семья Афанасия</button><button data-visit="I244">Козловы · версия об Улите</button><button data-visit="I133">Иван Игнатович · запись 1822 года</button></div><h3>На основном дереве</h3>'+
 '<div class="scene-list"><button data-go="babkin">Архип и Филат</button><button data-go="filat">Дети Филата</button><button data-go="children">Девять детей Бабкиных</button><button data-go="alimov">Алимовы и Глазуновы</button><button data-go="zem">Земляковы · родители Ирины</button></div>'+
 '<p class="minor">Прямые предки выделены зелёной рамкой. Пунктир с вопросом отмечает предполагаемое родство. Связь с отчимом подписана отдельно.</p>'+
 '<h3>Матасовы · Белозеро и Донской</h3>'+
 jump('I27','Лаврентий и его братья','Три брата и общая маслобойня')+
 jump('I249','Фёдор Матасов','Пятеро детей · семейный рассказ')+
 jump('I255','Мария Матасова и Виктор Шатарин','Дочери Валентина и Галина')+
 '<h3>Бабкины · Осинов Куст</h3>'+
 jump('I37','Иван и Прасковья','Семья Бабкиных · начало XX века')+
 jump('I65','Афанасий Иванович','Брат Ивана · родился в 1900 году')+
 jump('I171','Иван Земляков и Арина Матвеевна','Родители Филата')+
 jump('I67','Филат и Матрёна','Вместе в ведомости 1848 года')+
 '<h3>Семья отчима Филата</h3>'+
 jump('I107','Архип Панкратович','Отчим Филата · двор № 17 в 1858 году')+
 jump('I131','Игнат Андреевич','Отец Панкрата, Ивана и Аникея · 1811 год')+
 jump('I109','Панкрат и Прасковья','Родители Архипа · двор № 57 в 1816 году')+
 jump('I111','Матвей и Татьяна','Венчание в феврале 1850 года')+
 jump('I116','Иван Игнатович и Федора','Брат Панкрата и его жена')+
 jump('I133','Иван Игнатович · запись 1822 года','Прежняя версия отцовства. Сверить с ревизией')+
 jump('I123','Аникей Игнатович','Брат Панкрата · ревизия 1816 года')+
 '<h3>Родство и источники</h3><section class="kin-lead"><strong>Бабкины · дворы № 46–48</strong><p>В венчании Григория назван его отец Феофилакт Иванов Бабкин. В семейном дереве Иван и Григорий приняты братьями по совокупности записей. Фёдор может оказаться повторным чтением имени Феодосия.</p>'+
 jump('I102','Григорий · двор № 46','Брат Ивана по семейной версии')+
 jump('I63','Иван · двор № 47','Сопоставить отчества Филатов и Феофилактов')+
 jump('I103','Фёдор · двор № 48','Проверить имя по метрике и состав двора')+'</section>'+
 '<section class="kin-lead"><strong>Стариковы · Старяковы</strong><p>В метриках Александры и Василия мать записана как Параскева Васильева. Её родители Василий Стариков и Ирина Землякова обвенчались в 1889 году.</p>'+
 jump('I62','Прасковья · жена Ивана','В девичестве Старикова')+
 jump('I68','Василий и Ирина','Венчание № 39 в 1889 году')+
 jump('I167','Никифор Стариков и Марья Моисеевна','Семья в ревизиях 1834, 1850 и 1858 годов')+
 jump('I165','Филипп Никифорович','Дмитрий в ревизиях 1850 и 1858 годов.')+'</section>'+
 '<section class="kin-lead"><strong>Горекины · семья Иустинии</strong>'+
 jump('I162','Иустиния и Дмитрий Стариковы','Родители Василия · семейная реконструкция')+
 jump('I263','Макар и Елена','Устинья и Иван в ревизии 1858 года')+
 jump('I275','Ермолай Евтеевич','Тихон и Ананий в 1811 и 1816 годах')+'</section>'+
 '<section class="kin-lead"><strong>Земляковы · семья Ирины Исаевны</strong>'+
 jump('I180','Исай Земляков и Екатерина','Родители Ирины · семейная версия')+
 jump('I177','Марина и Савелий Земляковы','Венчание 1844 года и рождение Никифора')+
 jump('I218','Прокофий Семёнович','Отец Марины · брат Ивана')+
 jump('I216','Семён Петрович','Общий предок по двум линиям Земляковых')+
 jump('I175','Герасим и Ирина','Родители Савелия · ревизии 1816 и 1834 годов')+
 jump('I223','Михаил и Улита','Родители Герасима · ревизия 1795 года')+
  jump('I228','Лаврентий Земляков','Сыновья Иван и Евтей · дворы 62 и 63')+
  jump('I239','Ксения Старикова','Вероятная дочь Василия и Ирины · 1896 год')+
 jump('I225','Дементий и Мавра','Родители Михаила · ревизия 1782 года')+'</section>';
 dialog('Доп. деревья',html);
}

function draw(){

 stopZoom();
 layout();collectBranches();
 const away=branchViews.length>0||root!==db.start;
 $('#treeTitle').hidden=away;$('#branchReturn').hidden=!away;
 const focus=by(db.start);
 $('#surname').textContent=focus.surname?focus.surname.replace(/ова$/,'ов').replace(/ева$/,'ев').replace(/(ов|ев|ин)$/,'$1ы'):'Моя семья';
 document.title=$('#surname').textContent+' — Семейное древо';
 $$('[data-mode]').forEach(b=>b.setAttribute('aria-pressed',String(b.dataset.mode===mode)));
 let html='';
 for(let [id,{x,y,row}] of positions){
 const p=by(id),label=p.given?full(p):nick(p),peers=siblings(id).filter(i=>!positions.has(i)),active=id===root;
 const subtitle=[p.occupation,p.caption].filter(Boolean).join(" · "),years=dates(p),type=active?'focus':kin.direct.has(id)?'direct':'other';
 const text=cardText(p);
 const detail=[label,p.reconstructed,branchesById.get(id).legend||(branchesById.get(id).name?'Ветвь '+branchesById.get(id).name:'Ветвь не установлена'),missingMiddle(p),subtitle,years,p.memorial,p.inferred?'Предположение по отчеству':'',kindText(id)].filter(Boolean).join(', ');
 html+='<div data-id="'+id+'" class="node '+type+(p.inferred||p.hypothesis?' inferred':'')+(p.memorial?' remembrance':'')+(!p.given&&!p.surname?' unknown':'')+'" style="'+branchesById.get(id).style+';left:'+x+'px"><button class="person '+(p.sex==='F'?'f ':'')+(active?'root':'')+'" data-person="'+id+'" aria-label="'+esc(detail)+'" title="'+esc(detail)+'">'+avatar(p)+'<span class="txt">'+text+'</span>'+branchLabel(id)+compactLabel(p)+(p.inferred?'<span class="assumed" aria-label="Предположение по отчеству">?</span>':'')+'</button>';
 if(separateZemlyakovs()&&pos('I216')&&pos('I218')&&(id==='I216'||id==='I218')){
  const target=id==='I216'?'I218':'I216';
  const label=id==='I216'?'Сын · Прокофий →':'← Отец · Семён';
  html+='<button class="kin-jump" data-locate="'+target+'" title="Перейти на другую сторону дерева · '+esc(full(by(target)))+'">'+label+'</button>';
 }
 if(peers.length)html+='<button class="peers" data-peers="'+id+'" title="Показать братьев и сестёр" aria-label="Братья и сёстры — '+esc(nick(p))+'">'+icon('people')+peers.length+'</button>';
 html+='</div>'
 }
 $('#nodes').innerHTML=html;measureRows();prepareScale();prepareLabels();wires();resetTrail();
}
// One ruler mark per generation, including generations spanning several rows.
let guideFrame=0,tiers=[],guidePerson=null,guideY=null,guideRow=null;
function generationLabel(g){
 if(!g)return '0';
 const n=Math.abs(g);
 const units=['','I','II','III','IV','V','VI','VII','VIII','IX'];
 return (g>0?'+':'−')+'X'.repeat(Math.floor(n/10))+units[n%10];
}
function prepareScale(){
 sky.classList.remove('tier-hover');
 const levels=new Map();
 for(const p of positions.values()){
  if(!levels.has(p.row))levels.set(p.row,[]);
  levels.get(p.row).push(p.y);
 }
 const base=pos(root).row;
 tiers=[...levels].sort(([a],[b])=>a-b).map(([row,ys])=>({row,g:base-row,y:Math.max(...ys),top:Math.min(...ys)}));
 const pad=pos(root).h/2+34;
 for(const t of tiers){t.top-=pad;t.y+=pad}
 guidePerson=null;guideY=null;guideRow=null;
 $('#guides').innerHTML='<i></i>'.repeat(tiers.length);
 $('#generation').innerHTML=tiers.map(({g,row})=>'<span data-tier="'+row+'"><b>'+generationLabel(g)+'</b></span>').join('');
}
function rulerSlots(bands,h){
 // Keep the guide bands on the exact tree coordinates. Only the labels need
 // extra room when the whole tree is compressed to a few pixels per row.
 const slots=bands.map(({top,height})=>{
  const end=Math.min(h,top+height),start=Math.max(0,top);
  return end>start?{top:start,height:end-start}:null;
 });
 const visible=slots.filter(Boolean);
 if(!visible.length)return slots;
 const step=Math.min(19,Math.floor(h/visible.length));
 const gap=step<15?0:2;
 const min=Math.max(1,step-gap);
 const room=h-gap*(visible.length-1)-min*visible.length;
 const extra=visible.reduce((sum,s)=>sum+Math.max(0,s.height-min),0);
 const ratio=extra?Math.min(1,room/extra):1;
 // Merge colliding groups at their mean position, without pushing an entire
 // column off-centre. The result is independent of the hovered generation.
 const groups=[];
 let offset=0;
 for(const s of visible){
  const mid=s.top+s.height/2;
  s.height=min+Math.floor(Math.max(0,s.height-min)*ratio);
  s.top=offset;
  groups.push({sum:mid-s.height/2-offset,count:1});
  offset+=s.height+gap;
  while(groups.length>1){
   const a=groups.at(-2),b=groups.at(-1);
   if(a.sum/a.count<=b.sum/b.count)break;
   a.sum+=b.sum;a.count+=b.count;groups.pop();
  }
 }
 let i=0;
 for(const group of groups){
  const shift=Math.max(0,Math.min(h-offset+gap,Math.round(group.sum/group.count)));
  for(let n=0;n<group.count;n++)visible[i++].top+=shift;
 }
 return slots;
}
function scalePaint(){
 const person=pos(guidePerson);
 const near=person?.y??(guideY==null?null:(guideY-ty)/z);
 let closest=null;
 const dist=t=>Math.max(0,t.top-near,near-t.y);
 if(near!=null)for(const t of tiers)if(closest===null||dist(t)<dist(closest))closest=t;
 if(guideRow!==null)closest=tiers.find(t=>t.row===guideRow);
 const marks=$('#generation').children;
 const viewportH=sky.clientHeight;
 const bands=tiers.map(t=>{
  const top=Math.round(ty+z*t.top);
  return {top,height:Math.max(2,Math.round(ty+z*t.y)-top)};
 });
 const slots=rulerSlots(bands,viewportH);
 const guides=$('#guides');

 for(const [i,t] of tiers.entries()){
  const el=marks[i];if(!el)continue;
  const active=t===closest,slot=slots[i];
  const {top,height}=bands[i];
  el.hidden=!slot;
  const cls=active?'lit':t.g===0?'base':'';
  if(el.className!==cls)el.className=cls;
  if(slot){
   el.style.height=slot.height+'px';
   el.style.transform='translateY('+slot.top+'px)';
   if(el.firstElementChild)el.firstElementChild.style.top='50%';
  }
  const band=guides.children[i];
  if(band){
   band.style.top=top+'px';band.style.height=height+'px';
   band.classList.toggle('visible',active&&(!!person||guideRow!==null));
  }
 }

}
function selectTier(row){
 if(row===guideRow)return;
 cancelHover();if(guidePerson)peek(null);
 guideRow=row;guidePerson=null;guideY=null;
 sky.classList.toggle('tier-hover',row!==null);
 for(const el of $$('#nodes .node'))el.classList.toggle('in-tier',pos(el.dataset.id)?.row===row);
 scalePaint();
}
$('#generation').addEventListener('pointerover',e=>{
 const mark=e.target.closest('[data-tier]');
 if(mark)selectTier(Number(mark.dataset.tier));
});
$('#generation').addEventListener('pointerout',e=>{
 if(!e.relatedTarget?.closest?.('[data-tier]'))selectTier(null);
});
$('#generation').addEventListener('pointerleave',()=>selectTier(null));
sky.addEventListener('pointermove',e=>{
 if(e.pointerType==='touch'||moving||motion||guideRow!==null)return;
 if(!guidePerson){
  guideY=e.clientY-sky.getBoundingClientRect().top;
  if(!guideFrame)guideFrame=requestAnimationFrame(()=>{guideFrame=0;scalePaint()});
 }
});
sky.addEventListener('pointerleave',()=>{guideY=null;if(guidePerson||hoverFrame)peek(null);else scalePaint()});
let lastOverview=null,lastPercent='',dragFrame=0;
// The ruler, floating buttons and (on small screens) path bar cover the canvas.
function treeViewport(){
 const left=$('#generation').offsetWidth||0,bar=$('#lineage'),tools=$('.bottom');
 const top=bar.hidden?0:Math.max(0,(bar.offsetTop+bar.offsetHeight-sky.offsetTop)||0);
 const bottom=tools.offsetHeight?Math.min(sky.clientHeight,tools.offsetTop-sky.offsetTop):sky.clientHeight;
 return {left,top,w:Math.max(1,sky.clientWidth-left),h:Math.max(1,bottom-top)};
}
function overviewScale({w,h}){
 return Math.min(Math.max(1,w-16)/(bb.x2-bb.x1),Math.max(1,h-12)/(bb.y2-bb.y1),1.1);
}
function inOverview(){
 if(z>=.83||(bb.x2-bb.x1)*z>sky.clientWidth+1||(bb.y2-bb.y1)*z>sky.clientHeight+1)return false;
 const {left,top,w,h}=treeViewport();
 return tx+bb.x1*z>=left-1&&tx+bb.x2*z<=left+w+1&&ty+bb.y1*z>=top-1&&ty+bb.y2*z<=top+h+1;
}
function queuePaint(){
 if(!dragFrame)dragFrame=requestAnimationFrame(()=>{dragFrame=0;paint()});
}
function paint(){
 const overview=inOverview();
 scalePaint();
 refreshLabels();
 sky.classList.toggle('compact',z<.79);
 sky.classList.toggle('tiny',z<.53);

 if(overview!==lastOverview){
 lastOverview=overview;
 sky.classList.toggle('overview',overview);
 const fitBtn=$('[data-go="fit"]');
 $('#fitLabel').textContent=overview?'Крупнее':'Обзор';
 fitBtn.title=overview?'Вернуться к крупным карточкам':'Показать дерево целиком';
 fitBtn.setAttribute('aria-label',fitBtn.title);fitBtn.setAttribute('aria-pressed',String(overview));
 }
 surface.style.transform='translate('+tx+'px,'+ty+'px) scale('+z+')';
 const percent=Math.round(100*z)+'%';
 if(percent!==lastPercent){lastPercent=percent;$('#scale').textContent=percent}
}
const clamp=v=>v>=.09?Math.min(2.5,v):Math.max(Math.min(.09,overviewScale(treeViewport())),v);
function zoom(v,x=sky.clientWidth/2,y=sky.clientHeight/2,defer=false){
 let nz=clamp(v);tx=x-(x-tx)*nz/z;ty=y-(y-ty)*nz/z;z=nz;if(defer)queuePaint();else paint()
}
function fit(open=false){
 stopZoom();
 const view=treeViewport(),{left,top:inset,w,h}=view,focus=pos(root);
 const auto=overviewScale(view);
 const scale=w<=600?.86:.81;
 z=auto;
 let top=bb.y1,bottom=bb.y2;
 if(open&&h<(focus.h+42)*scale){
  z=Math.min(scale,Math.max(1,h-12)/focus.h);
  tx=left+w/2-focus.x*z;ty=inset+h/2-focus.y*z;paint();return;
 }
 const fork=[...positions.entries()].filter(([id,t])=>t.row===-2&&kin.up.has(id));
 if(open&&w>=900&&root===db.start&&fork.length===4){
  const extent=Math.max(...fork.map(([,p])=>Math.abs(p.x)))+cardW/2+54;
  z=Math.max(mode==='line'?.35:.49,Math.min(.94,w/(2*extent)));
  if(mode==='all'&&2*extent*z>w){
   const parent=pos(parents(root)[0]);
   z=Math.min(.91,Math.max(.35,(h-70)/(bb.y2-parent.y+parent.h/2)));
   tx=left+w/2;ty=inset+(h-(parent.y-parent.h/2+bb.y2)*z)/2;paint();return;
  }
  const high=Math.min(focus.y-focus.h/2,...[...positions.values()].filter(q=>q.y>=bb.y1&&
      (bb.y2-q.y+q.h/2+24)*z<=h).map(q=>q.y-q.h/2));
  tx=left+w/2;
  ty=inset+h/2-(high+bb.y2)*z/2;
  paint();return
 }
 if(open&&auto<scale){
  // Select complete generations around the focus at a comfortable reading size.
  const rows=[...new Map([...positions.values()].map(q=>[q.row,q])).values()].sort((a,b)=>a.y-b.y);
  let lo=rows.indexOf(rows.find(q=>q.row===focus.row)),hi=lo;
  const height=(l,r)=>rows[r].y-rows[l].y+(rows[l].h+rows[r].h)/2+42;
  while(true){
   const up=lo>0&&height(lo-1,hi)*scale<=h,down=hi+1<rows.length&&height(lo,hi+1)*scale<=h;
   if(!up&&!down)break;
   if(up&&(!down||focus.row-rows[lo].row<=rows[hi].row-focus.row))lo--;else hi++
  }
  top=rows[lo].y-rows[lo].h/2-21;bottom=rows[hi].y+rows[hi].h/2+21;
  z=Math.max(scale,Math.min(w<=600?.91:1.04,h/(bottom-top)));
  if(mode==='line'&&(w-12)/(bb.x2-bb.x1)>=scale)z=Math.min(z,(w-12)/(bb.x2-bb.x1));
  if(w<=600&&w<2*cardW+34)z=Math.min(z,w/(2*cardW+48))
 }
 tx=w/2-(bb.x1+bb.x2)*z/2;
 if((bb.x2-bb.x1)*z>w){
  tx=Math.min(-bb.x1*z,Math.max(w-bb.x2*z,w/2-focus.x*z));
  // Where possible, bring both partners on screen.
  const spouse=mates(root).map(pos).find(Boolean);
  if(spouse&&(Math.abs(spouse.x-focus.x)+cardW+10)*z<=w){
   const l=Math.min(focus.x,spouse.x)-cardW/2-5,r=Math.max(focus.x,spouse.x)+cardW/2+5;
   tx=Math.min(Math.max(tx,-l*z),w-r*z)
  }
 }
 tx+=left;
 ty=inset+h/2-(top+bottom)*z/2;
 paint()
}
function center(id,level=1){
 stopZoom();
 if(!positions.has(id)){mode='all';draw()}
 if(!positions.has(id)){root=id;mode='line';draw()}
 let a=positions.get(id);
 z=level;tx=sky.clientWidth/2-a.x*z;ty=sky.clientHeight/2-a.y*z;paint()
}
// Smooth the logarithm of the scale. The point under the cursor is stationary.
const reduceZoom=window.matchMedia('(prefers-reduced-motion: reduce)');
let motion=null;
function stopZoom(){
 sky.classList.remove('zooming');
 if(motion){cancelAnimationFrame(motion.frame);motion=null;refreshLabels()}
}
function stepZoom(time){
 const q=motion;if(!q)return;
 const dt=Math.max(1,Math.min(50,time-q.tick));
 q.tick=time;
 const diff=Math.log(q.target/z);
 const done=Math.abs(diff)<.0008||time-q.started>340;
 const next=done?q.target:z*Math.exp(diff*(1-Math.exp(-dt/59)));
 zoom(next,q.x,q.y);
 if(done){sky.classList.remove('zooming');motion=null;refreshLabels()}
 else q.frame=requestAnimationFrame(stepZoom)
}
function smoothZoom(value,x=sky.clientWidth/2,y=sky.clientHeight/2){
 const target=clamp(value);
 if(reduceZoom.matches){stopZoom();peek(null);zoom(target,x,y);return}
 const now=performance.now();
 if(!motion){
  peek(null);
  sky.classList.add('zooming');
  motion={tick:now,frame:requestAnimationFrame(stepZoom)}
 }
 Object.assign(motion,{target,x,y,started:now})
}
function zoomBy(factor,x,y){
 const ref=motion&&Math.sign(motion.target-z)===Math.sign(factor-1)?motion.target:z;
 smoothZoom(ref*factor,x,y)
}
sky.addEventListener('wheel',e=>{
 e.preventDefault();if(!e.deltaY||moving)return;
 const b=sky.getBoundingClientRect();
 const unit=e.deltaMode===1?32:e.deltaMode===2?sky.clientHeight:1;
 const delta=Math.max(-220,Math.min(220,e.deltaY*unit));
 zoomBy(Math.exp(-delta*(e.ctrlKey ? .0055 : .0016)),e.clientX-b.left,e.clientY-b.top)
},{passive:false});
let pointers=new Map(),moving=false,disarm=0;
function sample(){
 let [a,b]=[...pointers.values()];return b?{x:(a.x+b.x)/2,y:(a.y+b.y)/2,d:Math.hypot(a.x-b.x,a.y-b.y)}:a
}
sky.onpointerdown=e=>{
 if(e.target.closest('#generation'))return;
 stopZoom();
 if(e.button&&e.button!==1)return;
 if(!pointers.size){moving=false;disarm=0}
 const v={x:e.clientX,y:e.clientY-sky.getBoundingClientRect().top};pointers.set(e.pointerId,v);
 if(!e.target.closest('button'))sky.setPointerCapture(e.pointerId)
};
sky.onpointermove=e=>{
 if(!pointers.has(e.pointerId))return;let a=sample(),o=pointers.get(e.pointerId),v={x:e.clientX,y:e.clientY-sky.getBoundingClientRect().top};
 if(!moving&&Math.hypot(v.x-o.x,v.y-o.y)<4)return;
 if(!moving)peek(null);moving=true;sky.classList.add('grab');sky.setPointerCapture(e.pointerId);
 pointers.set(e.pointerId,v);let b=sample();tx+=b.x-a.x;ty+=b.y-a.y;if(a.d&&b.d)zoom(z*b.d/a.d,b.x,b.y,true);else queuePaint()
};
function end(e){pointers.delete(e.pointerId);if(!pointers.size){sky.classList.remove('grab');if(moving)disarm=Date.now()+240;moving=false}}
sky.onpointerup=end;sky.onpointercancel=end;
let canvasWidth=sky.clientWidth,canvasHeight=sky.clientHeight;
window.onresize=()=>{
 const w=sky.clientWidth,h=sky.clientHeight;
 if(w===canvasWidth&&h===canvasHeight)return;
 const trail=activeTrail,overview=lastOverview;
 const nearest=[...positions].reduce((a,b)=>{
  const distance=p=>Math.hypot(p.x*z+tx-canvasWidth/2,p.y*z+ty-canvasHeight/2);
  return distance(a[1])<=distance(b[1])?a:b;
 });
 const [id,p]=nearest,x=(p.x*z+tx-canvasWidth/2)/cardW,y=(p.y*z+ty-canvasHeight/2)/p.h;
 canvasWidth=w;canvasHeight=h;draw();
 if(trail){trace(trail);return}
 if(overview){fit();return}
 z=clamp(z);tx=w/2+cardW*x-pos(id).x*z;ty=h/2+pos(id).h*y-pos(id).y*z;paint();
};
function pointed(target){return target?.closest?.('.node')?.dataset.id||null}
sky.addEventListener('pointerover',e=>{
 const id=pointed(e.target);
 if(id&&id!==pointed(e.relatedTarget))hoverIntent(id,e);
});
sky.addEventListener('pointermove',e=>{
 if(e.buttons||moving||motion||guideRow!==null||e.pointerType==='touch')return;
 const id=pointed(e.target);
 if(id||guidePerson||hoverFrame)hoverIntent(id,e);
});
sky.addEventListener('pointerout',e=>{
 if(pointed(e.target)&&!pointed(e.relatedTarget))hoverIntent(null,e);
});
sky.addEventListener('focusin',e=>{if(e.target.matches(':focus-visible'))peek(pointed(e.target))});
sky.addEventListener('focusout',()=>peek(null));
sky.addEventListener('click',e=>{
 if(!e.target.closest('button')&&Date.now()>=disarm&&(activeTrail||choosing)){resetTrail();fit(true)}
});
function dismiss(){D.close()}
function dialog(title,content,back=''){
 stopZoom();
 peek(null);
 D.dataset.card="";D.innerHTML='<div class="dhead">'+(back?'<button class="round" data-person="'+back+'" aria-label="Назад">'+icon('back')+'</button>':'')+'<h2 id="dtitle">'+esc(title)+'</h2><button class="round" aria-label="Закрыть" data-go="close">'+icon('close')+'</button></div><div class="inside">'+content+'</div>';
 if(!D.open)D.showModal();D.scrollTop=0
}
D.addEventListener('click',e=>{if(e.target===D&&e.clientX<D.getBoundingClientRect().left)dismiss()});
function row(p,sub){
 return '<button class="row" data-person="'+p.id+'">'+avatar(p)+'<span><strong>'+esc(p.given?full(p):nick(p))+(p.inferred||p.hypothesis?' (?)':p.reconstructed?' ≈':'')+'</strong><small>'+esc(sub||[p.occupation,life(p),p.place,p.memorial,p.label?p.caption:null].filter(Boolean).join(', ')||'')+'</small></span>'+icon('more')+'</button>'
}
function people(){
 dialog('Люди в дереве','<input type="search" aria-label="Поиск по имени или месту" placeholder="ФИО, занятие или место"><div id="results"></div>');
 const field=$('#drawer input');
 const norm=s=>s.toLowerCase().replace(/ё/g,'е');
 function filter(){
 let terms=norm(field.value.trim()).split(/\s+/);
 let list=db.people.filter(p=>terms.every(t=>norm([full(p),nick(p),p.birth,p.place,p.other,p.maiden,p.married,p.occupation,p.notes,p.versionNote,p.caption,p.aliases].join(' ')).includes(t))).sort((a,b)=>a.surname.localeCompare(b.surname,'ru')||a.given.localeCompare(b.given,'ru'));
 $('#results').innerHTML=list.map(p=>row(p)).join('')||'<p class="minor">Совпадений нет. Попробуйте часть фамилии.</p>'
 }
 field.oninput=filter;filter();field.focus()
}
function history(){
 const events=db.people.flatMap(p=>['birth','death'].map(k=>({p,k,d:year(p[k])}))).filter(a=>a.d);
 for(const f of db.fams)if(year(f.marriage))events.push({f,d:year(f.marriage)});
 const html=events.sort((a,b)=>a.d-b.d).map(({p,k,f})=>{
  if(f)return '<h3>Свадьба · '+esc(f.marriage)+'</h3>'+f.parents.map(i=>row(by(i))).join('');
  return '<h3>'+esc(p[k])+'</h3>'+row(p,k==='death'?'Уход из жизни':['Рождение',p.place].filter(Boolean).join(', '));
 });
 dialog('Семейная хроника','<p class="minor">Рождения, браки и даты ухода из жизни по годам.</p>'+html.join(''))
}
const cardHistory=[];
function profile(id,follow=false,back=false){
 if(!back){
  if(follow&&D.dataset.card)cardHistory.push(D.dataset.card);
  else cardHistory.length=0;
 }
 const previous=cardHistory.at(-1)||'';
 const p=by(id);
 let info=[['Гипотеза',p.hypothesis],['Память',p.memorial],['Как восстановлено имя',p.reconstructed],['Девичья фамилия',p.maiden],['Фамилия в браке',p.married],['Версия для проверки',p.versionNote],['Занятия',p.occupation],['Рождение',[p.birth,p.place].filter(Boolean).join(', ')],['Брак',marriages(id).find(f=>f.marriage)?.marriage],['Смерть',p.death],['Другие места и годы',p.other],['Сведения',p.notes]];
 let html='<div class="profile">'+avatar(p)+'<h2>'+esc(p.given?full(p):nick(p))+'</h2>'+(missingMiddle(p)?'<div class="minor">(отчество неизвестно)</div>':'')+'<p>'+(p.hypothesis?esc(p.hypothesis)+'<br>':p.inferred?'Предположение по отчеству<br>':'')+esc(kindText(id))+'</p></div><div class="bline"><button class="primary" data-locate="'+id+'">'+icon('target')+'На дереве</button></div>';
 if(id!==root&&kin.related.has(id)&&positions.has(id))html+='<button class="row find-path" data-trace="'+id+'">'+icon('branch')+'<span><strong>Показать путь родства</strong><small>'+esc(nick(by(root)))+' и '+esc(nick(p))+'</small></span></button>';
 if(id!==root)html+='<button class="row" data-root="'+id+'">'+icon('tree')+'Показать предков</button>';
 if(branchViews.length||root!==db.start||!kin.related.has(id))html+='<button class="row branch-home" data-go="'+(branchViews.length||root!==db.start?'returnHome':'close')+'">'+icon('back')+'К моей ветке</button>';
 html+='<button class="row" data-go="branchMenu">'+icon('branch')+'Перейти к другой ветви</button>';
 html+=info.filter(x=>x[1]).map(([a,b])=>'<h3>'+a+'</h3><p>'+esc(b)+'</p>').join('');
 for(const [label,q] of p.extraKin||[])html+='<h3>'+esc(label)+'</h3>'+row(by(q));
 for(const [label,arr] of relatives(id))if(arr.length)html+='<h3>'+label+'</h3>'+arr.map(q=>{
  let note='';
  if(parents(id).includes(q)&&uncertainParent(q,id))note=by(q).sex==='F'?'Возможная мать':'Возможный отец';
  else if(parents(q).includes(id)&&uncertainParent(id,q))note='Родство требует уточнения';
  else if(sharedSiblings(id).includes(q)&&uncertainSiblings(id,q))note='Родство предположительное';
  return row(by(q),note);
 }).join('');
 if(p.source)html+='<h3>Источники</h3><p class="minor">'+esc(p.source)+'</p>';
 dialog('Карточка',html,previous);D.dataset.card=id
}
let heightFrame=0;
function adjustHeight(){
 heightFrame=0;
 stopZoom();
 const overview=lastOverview;
 const center=sky.clientHeight/2;
 const anchor=[...positions.values()].reduce((a,b)=>Math.abs(ty+a.y*z-center)<=Math.abs(ty+b.y*z-center)?a:b);
 const before=anchor.y;
 arrangeRows(anchor.h,$$('#nodes .node'));
 ty+=(before-anchor.y)*z;
 prepareScale();wires();
 if(activeTrail){trace(activeTrail);return}
 if(overview){fit();return}
 paint();
}
function updateHeight(key,value){
 spacingY[key]=Number(value);
 $('#height-'+key).value=value;
 $('#value-'+key).textContent=value+'%';
 if(!heightFrame)heightFrame=requestAnimationFrame(adjustHeight);
}
for(const key of Object.keys(spacingY)){
 $('#height-'+key).addEventListener('input',e=>updateHeight(key,e.target.value));
}
for(const n of [80,100])$('#preset-'+n).addEventListener('click',()=>{
 for(const key of Object.keys(spacingY))updateHeight(key,n);
});
const actions={
 stats:()=>showBreakdown('all'),
 path:togglePath,
 ...Object.fromEntries(Object.keys(scenes).map(k=>[k,()=>visitScene(k)])),
 branchMenu,returnHome:()=>returnView(true),backView:()=>returnView(),
 tree:()=>{branchViews.length=0;archView=false;root=db.start;mode='all';draw();fit(true)},people,search:people,history,
 plus:()=>zoomBy(1.18),minus:()=>zoomBy(1/1.18),one:()=>smoothZoom(1),fit:()=>fit($('#sky').classList.contains('overview')),focus:()=>center(root),close:dismiss,

};
document.addEventListener('click',e=>{
 let button=e.target.closest('button');if(!button)return;
 if(button.closest('#sky')&&Date.now()<disarm)return;
 const t=button.dataset;
 if(t.go){actions[t.go]?.();return}

 if(t.visit){visitBranch(t.visit);return}
 if(t.mode)showMode(t.mode);
 if(t.groupView)showBreakdown(t.groupView);
 if(t.person){
  if(choosing&&button.closest('#sky')){if(t.person!==root)trace(t.person);else msg('Выберите другого человека');return}
  if(button.closest('.dhead')&&D.dataset.card){cardHistory.pop();profile(t.person,false,true)}
  else profile(t.person,!!button.closest('#drawer'))
 }
 if(t.hop)profile(t.hop);
 if(t.family){dismiss();if(!kin.related.has(t.family)){visitBranch(t.family);return}rememberView();mode='all';draw();fit(true);center(t.family,Math.max(z,.9));peek(t.family)}
 if(t.trace){dismiss();trace(t.trace)}

 if(t.locate){
  dismiss();rememberView();resetTrail();
  if(!positions.has(t.locate)){
   archView=archOnly.has(t.locate);root=archView?'I107':classify(db.start).related.has(t.locate)?db.start:t.locate;
   mode='all';draw();fit(false)
  }
  center(t.locate);$('#treeTitle').hidden=true;$('#branchReturn').hidden=false
 }
 if(t.root){dismiss();rememberView();root=t.root;mode='line';draw();fit(true)}
 if(t.peers){let arr=siblings(t.peers);dialog('Братья и сёстры','<p class="minor">'+esc(nick(by(t.peers)))+'</p>'+arr.map(id=>row(by(id))).join('')+'<div class="bline"><button class="primary" data-family="'+t.peers+'">Раскрыть ветвь</button></div>',t.peers)}
});
document.addEventListener('keydown',e=>{
 if(D.open||e.target.closest?.('#heightPanel'))return;
 if(e.key==='Escape'&&(activeTrail||choosing)){resetTrail();fit(true);return}
 if((e.ctrlKey||e.metaKey)&&e.key.toLowerCase()==='k'){e.preventDefault();people();return}
 if(e.ctrlKey||e.altKey||e.metaKey)return;
 const ds={ArrowDown:[0,-48],ArrowUp:[0,48],ArrowRight:[-48,0],ArrowLeft:[48,0]};
 if(ds[e.key]){stopZoom();e.preventDefault();tx+=ds[e.key][0];ty+=ds[e.key][1];paint()}
 if(['=','+'].includes(e.key))actions.plus();if(e.key==='-')actions.minus();if(e.key==='0')actions.fit();
});
garden();draw();fit(true);
function openSceneHash(){
 const key=location.hash.slice(1);
 if(Object.hasOwn(scenes,key))visitScene(key);
}
if(typeof location!=='undefined'){
 openSceneHash();
 window.addEventListener('hashchange',openSceneHash);
}
