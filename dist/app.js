'use strict';
const esc=s=>String(s??'').replace(/[<>"'&]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'})[c]), ids=a=>[...new Set(a)], by=id=>db.people.find(q=>q.id===id);
function patronymic(given){
 const a=given.trim().split(/\s+/);
 return /(?:ович|евич|овна|евна|ична|инична|ич|кызы|оглы|ныч)$/iu.test(a.at(-1))?a.at(-1):''
}
function missingMiddle(p){return p.given&&!patronymic(p.given)?'(отчество неизвестно)':''}

const sky=$('#sky'),surface=$('#surface'),D=$('#drawer');
const db=SEED;
let root=db.start,mode='line',positions=new Map(),edges=[],tx=0,ty=0,z=1,bb,prev=null,toast;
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
const possibleParent=(parent,child)=>by(child).possibleParent===parent;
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
 let others=mode==='line'?parents(id):relatives(id).flatMap(x=>x[1]);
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
const rowGap=row=>(cardW<240?72:84)+Math.max(0,-row)*(cardW<240?24:32);
function layout(){
 const all=mode==='all',vis=component(),of=new Map();
 kin=classify(root);cardW=sky.clientWidth<=600?Math.max(168,Math.min(218,Math.floor((sky.clientWidth-48)/1.77))):312;
 sky.classList.toggle('whole',all);
 sky.style.setProperty('--card-w',cardW+'px');sky.style.setProperty('--card-h',cardH+'px');
 const pairStep=cardW+34,half=cardW/2,compact=cardW<240;
 const home=all?(vis.has(db.start)?db.start:[...vis].find(id=>by(id).branchHome)||root):root;
 const data=db.fams.map(f=>({p:f.parents.filter(i=>vis.has(i)),c:f.children.filter(i=>vis.has(i)),coParentsOnly:f.coParentsOnly,divorced:f.divorced})).filter(f=>f.p.length||f.c.length>1);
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
 const sibs=id=>sharedSiblings(id).filter(s=>vis.has(s)).sort(outer);
 function put(u,row){u.row=row;u.rank=ordered.length;ordered.push(u)}
 // Keep a sibling's partner on the outer edge, and their children underneath.
 function collateral(id,row,dir,inward=false,shelf=false){
  const u=of.get(id);if(!u||seen.has(u))return;
  seen.add(u);
  if(u.members.length===2&&u.members[dir<0?1:0]!==id)u.members.reverse();
  put(u,row);u.shelf=shelf||!!fam(id)?.separateLane;
  for(const c of ids(u.members.flatMap(children)).sort(outer))collateral(c,row+1,dir,false,inward)
 }
 function ascend(id,row){
  const first=parents(id).find(p=>vis.has(p));
  if(!first)return;
  const u=of.get(first);if(seen.has(u))return;
  seen.add(u);u.direct=true;
  // Descendants of inner siblings occupy a short upper lane in their
  // generation. The main family can then pass beneath them without crossing.
  const child=of.get(id),side=child.members.length===2?Math.sign(offset(id)):0;
  const [a,b]=u.members;
  const start=ordered.length;
  ascend(a,row-1);
  const crowded=i=>sibs(i).length>3||children(i).filter(k=>vis.has(k)&&children(k).some(t=>vis.has(t))).length>1;
  for(const q of sibs(a))collateral(q,row,-1,side>0||crowded(a));
  put(u,row);
  if(b){
   for(const q of sibs(b))collateral(q,row,1,side<0||crowded(b));
   ascend(b,row-1);
   forks.push({u,around:ordered.slice(start).filter(q=>q!==u&&q.row<row)});
  }
  u.branch=ordered.slice(start);
 }
 const brothers=sibs(home),split=Math.floor(brothers.length/2);
 ascend(home,-1);
 // Cousins reached via the ancestors must stay outside the home sibling rail.
 const relativesAbove=new Set(seen);
 for(const q of brothers.slice(0,split))collateral(q,0,-1);
 const self=of.get(home);seen.add(self);put(self,0);
 for(const q of brothers.slice(split))collateral(q,0,1);
 // Complete connected branches reached through a single known parent or partner.
 for(const u of seen)for(const id of u.members){
  ascend(id,u.row-1);
  for(const q of sibs(id))collateral(q,u.row,1);
  for(const q of children(id))collateral(q,u.row+1,1);
 }
 const rows=new Map();
 for(const u of ordered){
  const band=u.row-(u.shelf?.5:0);
  if(!rows.has(band))rows.set(band,[]);
  rows.get(band).push(u)
 }
 function separate(a,b,d){
  if(a===b)return;
  a.after.push([b,d]);b.before.push([a,d])
 }
 for(const [row,units] of rows){
  const depth=Math.max(0,-row);
  for(let n=1;n<units.length;n++){
   const a=units[n-1],b=units[n];
   const related=a.members.some(i=>sibs(i).some(j=>of.get(j)===b));
   const gap=(related?52:110)+depth*(related?12:26);
   separate(a,b,a.radius+b.radius+gap*(compact?.7:1))
  }
 }
 // The central axis of a couple is a boundary only for its own two subtrees.
 // Ancestors further up may share columns with descendants on their side.
 const anchor=of.get(parents(home).find(i=>vis.has(i)))||self;
 for(const {u,around} of forks){
  for(const v of around){
   if(u!==anchor&&(!v.direct||v.row!==u.row-1))continue;
   const space=v.radius+(compact?38:60)+Math.max(0,-v.row-2)*(compact?13:22);
   if(v.rank<u.rank)separate(v,u,space);else separate(u,v,space)
  }
 }
 for(const f of data){
  f.row=f.c.length?of.get(f.c[0]).row:of.get(f.p[0]).row+1;
  f.shelf=!!of.get(f.c[0])?.shelf;
  f.c.sort((a,b)=>of.get(a).rank-of.get(b).rank);
 }
 // Keep the entire horizontal rail clear of its neighbours, including
 // the vertical drops at either end. Rank determines the safe direction.
 for(const r of rows.keys()){
  const groups=data.filter(f=>f.row-(f.shelf?.5:0)===r&&f.c.length&&f.p.length)
   .sort((a,b)=>of.get(a.p[0]).rank-of.get(b.p[0]).rank);
  for(let n=1;n<groups.length;n++){
   const a=groups[n-1],b=groups[n],last=a.c.at(-1),first=b.c[0];
   const left=of.get(a.p[0]),right=of.get(b.p[0]);
   const gap=(compact?40:76)+Math.abs(r)*9;
   if(left.rank<of.get(first).rank)separate(left,of.get(first),gap-offset(first));
   if(of.get(last).rank<right.rank)separate(of.get(last),right,gap+offset(last))
  }
 }
 // Reserve the vertical stem of every main couple crossing an upper lane.
 for(const f of data.filter(t=>t.shelf)){
  const origin=of.get(f.p[0]);
  for(const g of data.filter(t=>t.row===f.row&&!t.shelf&&t.p.length&&t.c.length)){
   const trunk=of.get(g.p[0]);
   for(const id of f.c){
    const u=of.get(id),d=u.radius+(compact?34:60);
    if(origin.rank<trunk.rank)separate(u,trunk,d);else separate(trunk,u,d)
   }
  }
 }
 const x=id=>of.get(id).x+offset(id);
 const floor=u=>Math.max(-Infinity,...u.before.map(([a,d])=>a.x+d));
 const ceiling=u=>Math.min(Infinity,...u.after.map(([b,d])=>b.x-d));
 const forward=ordered.slice(anchor.rank+1),back=ordered.slice(0,anchor.rank).reverse();
 for(const u of back)u.x=-Infinity;
 for(const u of forward)if(u!==self)u.x=Math.max(0,floor(u));
 for(const u of back)u.x=Math.min(0,ceiling(u));
 // Relax within the fixed order. Short vertical drops for single children,
 // centred sibling rails for large families, and an unmoving origin.
 const target=new Map(ordered.map(u=>[u,[]]));
 for(const f of data)if(f.c.length&&f.p.length){
  const parent=of.get(f.p[0]);
  target.get(parent).push(()=>mid(f.c.map(x))-mean(f.p.map(offset)));
  for(const [n,id] of f.c.entries()){
   const u=of.get(id);
   target.get(u).push(()=>mean(f.p.map(x))+(n-(f.c.length-1)/2)*(cardW+64)-offset(id))
  }
 }
 const reverse=ordered.slice().reverse();
 for(let pass=0;pass<30;pass++){
  for(const u of pass%2?reverse:ordered){
   if(u===anchor||u===self)continue;
   const aims=target.get(u);
   if(aims.length)u.x=Math.max(floor(u),Math.min(ceiling(u),mean(aims.map(fn=>fn()))));
  }
 }
 // Translate a half as a whole so cousins stay aligned after balancing.
 if(anchor.members.length===2){
  const [left,right]=anchor.members.map(id=>of.get(parents(id)[0]));
  if(left&&right){
   const span=Math.max(-left.x,right.x);
   const dl=-span-left.x,dr=span-right.x;
   for(const u of forward)if(relativesAbove.has(u))u.x+=dr;
   for(const u of back)if(relativesAbove.has(u))u.x+=dl;
  }
 }
 // Centre the parent stem on the outermost children. Move the entire
 // upper branch with it, keeping every clearance across its boundary.
 const stems=data.filter(f=>f.c.length>1&&f.p.length).sort((a,b)=>b.row-a.row);
 const movable=stems.map(f=>({f,u:of.get(f.p[0])}))
  .filter(({u})=>u!==anchor&&u!==self&&u.row<-1)
  .map(({u,f})=>({f,group:new Set(u.branch||[u])}));
 function shiftGroup(group,dx){
  for(const v of group){
   for(const [a,d] of v.before)if(!group.has(a))dx=Math.max(dx,a.x+d-v.x);
   for(const [b,d] of v.after)if(!group.has(b))dx=Math.min(dx,b.x-d-v.x);
  }
  if(Math.abs(dx)<.01)return false;
  for(const v of group)v.x+=dx;
  return true;
 }
 // A neighbouring branch can release room on the next sweep.
 for(let pass=0;pass<=movable.length;pass++){
  let changed=false;
  for(const {f,group} of movable){
   if(shiftGroup(group,mid(f.c.map(x))-mean(f.p.map(x))))changed=true;
  }
  if(!changed)break;
 }
 // When the parent is pinned by another branch, spread free siblings
 // towards the open side without displacing a couple with descendants.
 for(const {f} of movable){
  const centre=mean(f.p.map(x)),xs=f.c.map(x),delta=centre-mid(xs);
  if(Math.abs(delta)<.01)continue;
  const list=delta>0?f.c.slice().reverse():f.c;
  // An outer sibling with a family can move together with that entire
  // family. Never pull a direct ancestor or the home group off its axis.
  const edge=of.get(list[0]);
  if(!edge.direct&&edge!==self&&edge.members.some(i=>children(i).some(c=>vis.has(c)))){
   const group=new Set([edge]);
   for(const unit of group)for(const member of unit.members)
    for(const c of children(member))if(vis.has(c))group.add(of.get(c));
   if(![...group].some(v=>v.direct||v===self))shiftGroup(group,2*delta);
   continue;
  }
  const fixed=x(list.at(-1)),step=2*(centre-fixed)/(list.length-1);
  for(const [i,id] of list.entries()){
   const v=of.get(id);
   if(v.direct||v===self||v.members.some(k=>children(k).some(c=>vis.has(c))))break;
   const aim=fixed+step*(list.length-1-i)-offset(id);
   v.x=Math.max(floor(v),Math.min(ceiling(v),aim));
  }
 }
 // Bring a lone cousin onto the main row when the adjacent gap fits.
 for(const f of data){
  if(!f.shelf||f.c.length!==1||!f.p.length)continue;
  const child=of.get(f.c[0]),parent=of.get(f.p[0]);
  if(child.members.length!==1||child.direct||children(f.c[0]).length||fam(f.c[0])?.separateLane)continue;
  const peers=data.filter(g=>!g.shelf&&g.row===f.row&&g.c.length&&g.p.some(id=>f.p.some(q=>siblings(q).includes(id))));
  if(peers.length!==1)continue;
  const g=peers[0],dir=parent.rank<of.get(g.p[0]).rank?-1:1;
  const near=of.get(dir<0?g.c[0]:g.c.at(-1));
  const dest=near.x+dir*(near.radius+child.radius+(compact?56:84));
  if(ordered.some(u=>u!==child&&u.row===f.row&&!u.shelf&&Math.abs(u.x-dest)<u.radius+child.radius+34))continue;
  const stem=mean(f.p.map(x));
  const lo=Math.min(stem,dest),hi=Math.max(stem,dest);
  if(data.some(k=>k!==f&&k.row===f.row&&!k.shelf&&k.c.length&&Math.max(...k.c.map(x),mean(k.p.map(x)))+16>=lo&&Math.min(...k.c.map(x),mean(k.p.map(x)))-16<=hi))continue;
  // Keep the couple close to their child, without displacing other families.
  if(!parent.direct&&parent.members.length===f.p.length&&parent.members.every(i=>children(i).length===1)&&!parent.members.some(i=>mates(i).some(m=>!vis.has(m)))){
   const aim=Math.max(floor(parent),Math.min(ceiling(parent),dest));
   if(aim>=lo&&aim<=hi)parent.x=aim;
  }
  child.x=dest;child.shelf=false;f.shelf=false;
 }
 positions.clear();
 for(const id of vis)positions.set(id,{x:Math.round(x(id)*2)/2,row:of.get(id).row,shelf:!!of.get(id).shelf});
 edges=data;
 updateCounts(new Set(ordered.map(u=>u.row)).size)
}

let kin;
function classify(id){
 function walk(next){
  const found=new Set([id]);
  for(let q of found)for(let n of next(q))found.add(n);
  found.delete(id);return found
 }
 const up=walk(parents),down=walk(children),direct=new Set([...up,...down]);
 const related=new Set([id]);
 for(let q of related)for(let [,ids] of relatives(q))for(let n of ids)related.add(n);
 const others=[...related].filter(q=>q!==id&&!direct.has(q));
 return {up,down,direct,others,related}
}
function kindText(id){
 if(id===root)return 'В центре дерева';
 if(kin.up.has(id))return 'Прямая линия · Предок';
 if(kin.down.has(id))return 'Прямая линия · Потомок';
 if(!kin.related.has(id))return 'Отдельная ветвь · откройте на дереве';
 if(coParents(root,id))return 'Предполагаемая связь по детям';
 if(divorced(root,id))return by(id).sex==='M'?'Бывший муж':'Бывшая жена';
 return mates(root).includes(id)?'Другая ветвь · Партнёр':'Другая ветвь'
}
function updateCounts(gens){
 const n=kin.related.size,anc=kin.up.size,all=mode==='all';
 const count=all?n+' '+word(n,'человек','человека','человек'):anc+' '+word(anc,'прямой предок','прямых предка','прямых предков');
 $('#count').innerHTML=count+'<b></b>'+gens+' '+word(gens,'поколение','поколения','поколений')+(db.example?'<b></b>Пример':'')+icon('more');
 const guessed=[...kin.up].filter(i=>by(i).inferred).length;
 if(guessed&&!all)$('#count').insertAdjacentHTML('beforeend','<span class="hypothesisCount">Из них по отчеству — '+guessed+'</span>');
 $('#count').title='Состав дерева. В центре — '+nick(by(root))+(guessed?'. Предков по отчеству — '+guessed:'');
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
 if(parts)html+=block('Прямые предки',[...kin.up])+block('Прямые потомки',[...kin.down]);
 if(others)html+=block('Другие ветви',kin.others);
 if(all)html+=block('Связь пока не указана',db.people.map(p=>p.id).filter(i=>!kin.related.has(i)));
 if(!all&&!(parts?kin.direct.size:kin.others.length))html+='<p class="minor">В этой группе пока нет записей.</p>';
 dialog(all?'Состав дерева':parts?'Прямая линия':'Другие ветви',html)
}
function dates(p){
 const yr=v=>v?.endsWith('(?)')?year(v)+' (?)':year(v)||v;
 const date=v=>v?(/^(ок\.|~|ABT|≈)/i.test(v)?'ок. ':/^до /i.test(v)?'до ':/^после /i.test(v)?'после ':'')+yr(v):'';
 const b=date(p.birth),d=date(p.death);
 return b&&d?b+' — '+d:b?'род. '+b:d?'ум. '+d:''
}
// All poses use the same measured card, so zooming never changes the graph layout.
let labelPoses=[],lastDetailScale=0;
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
 return value.trim().replace(/(ов|ев|ёв|ин|ын)а?$/iu,'$1ы').replace(/([сц]к)(ий|ая)$/iu,'$1ие')
}
function collectBranches(){
 branchesById.clear();
 const hues=new Map([['матасовы',153],['гостевы',263],['курбатовы',32],['шакины',354],['раскосовы',200],['дюковы',208],['радины',315],['пятковы',28],['чекаловы',210],['алимовы',185],['бабкины',348],['глазуновы',279],['сидоровы',117],['скогоревы',325],['захаровы',45],['фалины',88],['чибисовы',234],['фомичёвы',307],['ивановы',16]]);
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
function branchLabel(id){
 const halves=branchesById.get(id).halves;
 if(halves)return '<span class="surnamePair" aria-hidden="true">'+halves.map((s,i)=>'<span class="side side'+i+'"><b>'+esc(s||'—')+'</b><i>'+esc(s?s[0]:'—')+'</i></span>').join('')+'</span>';
 const name=branchesById.get(id).name;
 return '<span class="family-name" aria-hidden="true">'+esc(name||'—')+'</span><span class="mono" aria-hidden="true">'+esc(name?name[0].toUpperCase():'—')+'</span>'
}
function wireColor(a){
 const id=[...a.p,...a.c].find(i=>branchesById.get(i)?.name);
 return id?branchesById.get(id).style:'--branch:#93958a'
}
function prepareLabels(){
 const rect=el=>({el,x:el.offsetLeft,y:el.offsetTop,w:el.offsetWidth,h:el.offsetHeight});
 labelPoses=$$('#nodes .person').map(button=>{
  const w=button.clientWidth,h=button.clientHeight,mobile=w<240;
  const pic=rect(button.querySelector('.portrait')),parts=[...button.querySelectorAll('.namePart')].map(rect);
  const initials=button.querySelector('.mono')?rect(button.querySelector('.mono')):null;
  if(initials){
  const surname=rect(button.querySelector('.family-name'));
  const size=Math.min((w-34)/surname.w,Math.min(h-32,80)/surname.h);
  const target=[(w-size*surname.w)/2,(h-size*surname.h)/2,size];
  pose(surname,target,target,1);
  }else{
   for(let tag of button.querySelectorAll('.side b,.side i')){
    let k=Math.min(tag.textContent==='—'?1:3,(w/2-13)/tag.offsetWidth,(h-18)/tag.offsetHeight);
    tag.style.transform='translate(-50%,-50%) scale('+k+','+Math.min(k*1.24,(h-18)/tag.offsetHeight)+')'
   }
  }
  const anchor=(t,cx,cy,scale)=>[cx-t.x-t.w*scale/2,cy-t.y-t.h*scale/2,scale];
  const face=mobile?Math.min(58,h*.27):72;
  const left=mobile?12:face+30;
  const capacity=w-left-12;
  pic.near=anchor(pic,mobile?w/2:face/2+15,mobile?face/2+12:h/2,face/pic.w);
  const stacked=(target,sizes,x,y,space,available,centered)=>{
   const scales=parts.map((t,i)=>Math.min(sizes[i?1:0]/t.h,space/t.w));
   const budget=parts.reduce((sum,t,i)=>sum+t.h*scales[i],0);
   const ratio=Math.min(1,available/budget);
   let head=y-budget*ratio/2;
   parts.forEach((t,i)=>{
    const s=scales[i]*ratio;
    t[target]=anchor(t,centered?x:x+t.w*s/2,head+t.h*s/2,s);
    head+=t.h*s;
   })
  };
  const top=mobile?face+18:0;
  stacked('near',mobile?[29,25]:[32,28],mobile?w/2:left,(h+top)/2,capacity,h-top-16,mobile);
  stacked('mid',mobile?[32,28]:[38,33],mobile?w/2:left,(h+top)/2,capacity,h-top-16,mobile);
  stacked('far',mobile?[37,34]:[46,41],w/2,h/2,w-36,h-18,true);
  const name=parts[0];
  name.solo=anchor(name,w/2,h/2,Math.min((w-48)/name.w,(h-18)/name.h,(mobile?64:76)/name.h));
  if(initials)initials.far=anchor(initials,w/2,h/2,Math.min((w-44)/initials.w,(h-14)/initials.h));
  if(initials)pose(initials,initials.far,initials.far,1);
  return {pic,parts}
 });
 lastDetailScale=0
}
function ramp(begin,end,v){
 const k=Math.max(0,Math.min(1,(v-begin)/(end-begin)));
 return k*k*(3-2*k)
}
const blend=(a,b,f)=>a+(b-a)*f;
function pose(t,from,to,amount,yAmount=amount){
 const x=blend(from[0],to[0],amount),y=blend(from[1],to[1],yAmount),s=blend(from[2],to[2],amount);
 t.el.style.transform=x||y||s!==1?'translate('+x.toFixed(2)+'px,'+y.toFixed(2)+'px) scale('+s.toFixed(4)+')':''
}
const rest=[0,0,1];
// Aim for whole levels. Even a wheel stop right on a boundary resolves into a readable label.
function readableLevel(scale){
 if(scale>=.76)return .81;
 if(scale>=.435)return Math.max(.47,Math.min(.635,scale));
 if(scale>=.335)return .385;
 return .29
}
function refreshLabels(){
 const level=motion?.level??readableLevel(z);
 const ink=sky.style;
 ink.setProperty('--wire-width',(Math.min(3,1.35+z*2)/z).toFixed(2)+'px');
 ink.setProperty('--halo-width',(Math.min(7,3.2+z*4)/z).toFixed(2)+'px');
 ink.setProperty('--trace-width',(Math.min(4.5,2.4+z*2.6)/z).toFixed(2)+'px');
 ink.setProperty('--stripe',Math.min(16,Math.max(4,3.8/z)).toFixed(2)+'px');
 sky.classList.toggle('initials',z<.225);
 sky.classList.toggle('family-view',z<.335);
 if(level===lastDetailScale)return;
 lastDetailScale=level;
 const detail=ramp(.769,.81,level),photo=ramp(.426,.47,level);
 const spread=ramp(.71,.635,level),stack=ramp(.769,.707,level),grow=ramp(.635,.47,level);
 const alone=ramp(.345,.296,level),more=ramp(.345,.385,level);
 ink.setProperty('--details',detail.toFixed(3));
 ink.setProperty('--photo',photo.toFixed(3));
 ink.setProperty('--additional',more.toFixed(3));
 sky.classList.toggle('simple',detail<.1);
 for(const {pic,parts} of labelPoses){
  pose(pic,rest,pic.near,spread);
  for(let i=0;i<parts.length;i++){
   const t=parts[i];
   if(level>.635)pose(t,rest,t.near,spread,stack);
   else if(level>.47)pose(t,t.near,t.mid,grow);
   else if(!i&&level<.345)pose(t,t.far,t.solo,alone);
   else pose(t,t.mid,t.far,ramp(.435,.39,level))
  }
 }
}

function cardText(p){
 const subtitle=[p.occupation,p.caption].filter(Boolean).join(" · "),years=[p.memorial?life(p):dates(p),p.memorial].filter(Boolean).join(' · ');
 const identity=zoomName(p)+(p.hypothesis?'<span class="approx" title="'+esc(p.hypothesis)+'">?</span>':p.reconstructed?'<span class="approx" title="Имя восстановлено по семейным сведениям">≈</span>':'');
 return identity+(missingMiddle(p)?'<span class="missing">(отчество неизвестно)</span>':'')+(subtitle?'<span class="work">'+esc(subtitle)+'</span>':'')+(years?'<small>'+esc(years)+'</small>':'');

}
// Include people outside the current view so switching modes never changes the card size.
function measureRows(){
 const cards=$$('#nodes .node');
 const test=document.createElement('div');
 test.setAttribute('aria-hidden','true');test.style.visibility='hidden';
 test.innerHTML=db.people.filter(t=>!positions.has(t.id)).map(t=>'<div class="node'+(!t.given&&!t.surname?' unknown':'')+'"><button class="person" disabled><span class="portrait"></span><span class="txt">'+cardText(t)+'</span></button></div>').join('');
 $('#nodes').append(test);
 const tallest=Math.max(cardH,...[...cards,...test.children].map(el=>el.offsetHeight));
 const h=Math.ceil(tallest/2)*2;
 test.remove();
 const minRow=Math.min(...[...positions.values()].map(q=>q.row));
 const maxRow=Math.max(...[...positions.values()].map(q=>q.row));
 const ys=new Map([[0,0]]);
 const shelves=new Set(edges.filter(f=>f.shelf).map(f=>f.row));
 const extra=r=>shelves.has(r)?h+44:0;
 for(let r=0;r>minRow;r--)ys.set(r-1,ys.get(r)-h-rowGap(r)-extra(r));
 for(let r=1;r<=maxRow;r++)ys.set(r,ys.get(r-1)+h+rowGap(r)+extra(r));
 for(const pt of positions.values()){
  pt.h=h;pt.y=ys.get(pt.row)-(pt.shelf?extra(pt.row)+rowGap(pt.row)*.32:0)
 }
 for(const el of cards){
  const pt=positions.get(el.dataset.id);
  el.style.height=h+'px';el.style.top=pt.y+'px'
 }
 const pts=[...positions.values()],xs=pts.map(p=>p.x);
 bb={x1:Math.min(...xs)-cardW/2-18,x2:Math.max(...xs)+cardW/2+18,y1:Math.min(...pts.map(p=>p.y-p.h/2))-14,y2:Math.max(...pts.map(p=>p.y+p.h/2))+18};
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
  const low=f.c.length?pos(f.c[0]).y-pos(f.c[0]).h/2:y+stepY-cardH/2;
  const floor=f.p.length?y+pos(f.p[0]).h/2:low-rowGap(f.row);
  const high=low-floor>rowGap(f.row)?low-rowGap(f.row)*.68:floor;
  return {...f,x,y,left,right,k,rail:(high+low)/2,from:f.p.length===2?y+11:floor,to:low}
 });
 // Disjoint horizontal spans use the same height. A shared interval uses separate lanes.
 for(const level of new Set(routes.map(a=>a.row-(a.shelf?.5:0)))){
  const group=routes.filter(a=>a.row-(a.shelf?.5:0)===level).sort((a,b)=>a.x-b.x);
  const sorted=group.filter(a=>a.c.length);

  const packed=[];
  for(const a of sorted.filter(a=>a.right-a.left>=1).sort((a,b)=>a.left-b.left)){
   const tail=packed[packed.length-1];
   if(!tail||a.left>tail.end+14)packed.push({end:a.right,items:[a]});
   else{tail.items.push(a);tail.end=Math.max(tail.end,a.right)}
  }
  for(const {items} of packed){
   if(items.length===1){if(!items[0].p.length)items[0].rail-=8;continue}
   const lanes=[];
   for(const a of items.sort((a,b)=>a.x-b.x)){
    if(!a.p.length||a.x<mid(a.c.map(id=>pos(id).x)))lanes.unshift(a);
    else lanes.push(a);
   }
   const pitch=Math.min(26,(rowGap(level)-30)/(lanes.length-1));
   lanes.forEach((a,i)=>a.rail+=(i-(lanes.length-1)/2)*pitch);
  }
 }
 return routes
}
// Each family has one trunk and one sibling bar. Render only the selected arms when following a path.
function branchGeometry(a,ports=null){
 const {x,y,from,to,rail}=a;
 let d='',marks='';
 const pair=a.p.length===2,pa=ports?a.p.filter(id=>ports.includes(id)):a.p;
 const ch=ports?a.c.filter(id=>ports.includes(id)):a.c;
 const xs=ch.map(id=>pos(id).x).sort((a,b)=>a-b);
 if(pair&&pa.length){
  for(const id of pa){
   let X=pos(id).x;
   d+='M'+(X+Math.sign(x-X)*cardW/2)+' '+y+'H'+x;
  }
  const marker=a.divorced?'<path d="M-5 5L1 -5M-1 5L5 -5" fill="none" stroke="currentColor" stroke-width="1.6"><title>Брак расторгнут</title></path>':a.coParentsOnly?'<text y="4.5" text-anchor="middle" fill="currentColor" font-size="14">?</text>':P(pathsHeart,.55,'var(--gold)','var(--gold)');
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
 const joint=xs.map(cx=>stem(cx,to,-1));
 if(pa.length)joint.push(stem(x,from,1));
 if(hi>lo)d+='M'+Math.min(...joint)+' '+rail+'H'+Math.max(...joint);
 if(xs.length>1&&pa.length)marks+=circle(x,rail,5);
 for(let cx of xs){
  if(cx>lo&&cx<hi&&cx!==x)marks+=circle(cx,rail,4.2);
  marks+=circle(cx,to,3.3)
 }
 return {d,marks}
}
function inkRoute(a,ports){
 const {d,marks}=branchGeometry(a,ports);
 return '<path class="halo" d="'+d+'"/><path class="wire" d="'+d+'"/>'+marks
}
function wires(){
 links=planWires();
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
 const child=s.f.c.includes(s.to),startChild=s.f.c.includes(s.from);
 const sex=by(s.to).sex;
 if(s.f.coParentsOnly&&!child&&!startChild)return 'Связь по детям';
 if(s.f.divorced&&!child&&!startChild)return sex==='M'?'Бывший муж':'Бывшая жена';
 if(startChild&&!child&&(by(s.to).inferred||possibleParent(s.to,s.from)))return 'Возможный отец';
 if(child&&!startChild&&possibleParent(s.from,s.to))return sex==='F'?'Возможная дочь':'Возможный сын';
 if(child&&startChild&&by(s.from).possibleParent&&by(s.from).possibleParent===by(s.to).possibleParent)return sex==='F'?'Возможная сестра':'Возможный брат';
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
 if(choosing||activeTrail||moving)return;
 const ids=new Set(group==='direct'?kin.direct:kin.others);
 const groups=new Set();
 if(ids.size)for(const f of links)if(f.p.concat(f.c).some(i=>ids.has(i)))groups.add(f.k);
 if(group==='direct')ids.add(root);
 light(ids,groups);
 if(group==='direct'){
  light(ids,new Set());
  $('#traced').innerHTML=links.map(f=>{const keep=f.p.concat(f.c).filter(i=>ids.has(i));return f.p.some(i=>ids.has(i))&&f.c.some(i=>ids.has(i))?inkRoute(f,keep):''}).join('')
 }
}
for(const btn of $$('[data-group-view]')){
 btn.onpointerenter=e=>{if(e.pointerType!=='touch')emphasize(btn.dataset.groupView)};
 btn.onpointerleave=()=>peek(null);
 btn.onfocus=()=>emphasize(btn.dataset.groupView);btn.onblur=()=>peek(null)
}
function peek(id){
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
 activeTrail=null;choosing=false;
 sky.classList.remove('choose');
 light(new Set(),new Set());pathBar()
}
function trace(id){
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
 for(let s of steps)if(s.f.c.includes(s.from)&&s.f.c.includes(s.to))
  pts.push({x:pos(s.from).x,y:s.f.rail});
 const xx=pts.map(p=>p.x),yy=pts.map(p=>p.y);
 let w=sky.clientWidth,h=sky.clientHeight,top=10,bottom=12;
 const hh=Math.max(...pts.map(t=>t.h||0),cardH);
 z=clamp(Math.min(1.13,(w-54)/(Math.max(...xx)-Math.min(...xx)+cardW),(h-top-bottom)/(Math.max(...yy)-Math.min(...yy)+hh+18)));
 tx=w/2-mid(xx)*z;ty=(h+top-bottom)/2-mid(yy)*z;paint()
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
 branchViews.push({root,mode,z,anchor,x:(p.x*z+tx)/w,y:(p.y*z+ty)/h,trail:activeTrail});
 if(branchViews.length>24)branchViews.splice(1,1);
}
function returnView(home=false){
 if(D.open)dismiss();
 const v=home?branchViews[0]:branchViews.pop();
 if(home)branchViews.length=0;
 if(!v){root=db.start;mode='line';draw();fit(true);return}
 root=v.root;mode=v.mode;draw();
 if(v.trail)trace(v.trail);
 stopZoom();
 const p=pos(v.anchor);
 if(!p){fit(true);return}
 z=clamp(v.z);tx=sky.clientWidth*v.x-p.x*z;ty=sky.clientHeight*v.y-p.y*z;paint();
}
function visitBranch(id){
 if(D.open)dismiss();
 rememberView();
 root=classify(db.start).related.has(id)?db.start:id;
 mode='all';draw();
 center(id,sky.clientWidth<600?.78:.92);
}
function branchMenu(){
 const jump=(id,title,sub)=>'<button class="row branch-choice" data-visit="'+id+'">'+avatar(by(id))+'<span><strong>'+esc(title)+'</strong><small>'+esc(sub)+'</small></span>'+icon('more')+'</button>';
 let html='<button class="row branch-home" data-go="returnHome">'+icon('back')+(branchViews.length?'К моей ветке · прежний вид':'К началу дерева')+'</button>';
 if(branchViews.length>1)html+='<button class="row" data-go="backView">'+icon('back')+'На шаг назад</button>';
 html+='<h3>Бабкины · Осинов Куст</h3>'+
 jump('I37','Иван и Прасковья','Семья Бабкиных · начало XX века')+
 jump('I65','Афанасий Иванович','Брат Ивана · родился в 1900 году')+
 jump('I67','Филат и Матрёна','Вместе в ведомости 1848 года')+
 '<h3>Семья отчима Филата</h3>'+
 jump('I107','Архип Панкратович','Отчим Филата · перейти в отдельную ветвь')+
 jump('I109','Панкрат и Прасковья','Родители Архипа · двор № 57 в 1816 году')+
 jump('I111','Матвей и Татьяна','Венчание в феврале 1850 года')+
 jump('I116','Иван Игнатович и Федора','Брат Панкрата и его жена')+
 jump('I123','Аникей Игнатович','Брат Панкрата · ревизия 1816 года')+
 '<h3>Возможное родство</h3><section class="kin-lead"><strong>Бабкины · дворы № 46–48</strong><p>Общий отец пока не установлен. Ищем записи о рождении Ивана и Григория у Филата и Матрёны.</p>'+
 jump('I102','Григорий · двор № 46','Возможный брат Ивана')+
 jump('I63','Иван · двор № 47','Сопоставить отчества Филатов и Феофилактов')+
 jump('I103','Фёдор · двор № 48','Проверить имя по метрике и состав двора')+'</section>'+
 '<section class="kin-lead"><strong>Стариковы · Старяковы</strong><p>В венчании 1909 года у Прасковьи читается Дмитриевна, в записях детей — Васильевна. Проверить рождение № 144 за 1890 год и брак Василия Старикова с Ириной.</p>'+
 jump('I62','Прасковья · жена Ивана','Девичья фамилия требует сверки')+
 jump('I68','Василий · семейная версия','Имя предполагается по отчеству. Личность отца не установлена.')+'</section>';
 dialog('Ветви семьи',html);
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
 html+='<div data-id="'+id+'" class="node '+type+(p.inferred||p.hypothesis?' inferred':'')+(p.memorial?' remembrance':'')+(!p.given&&!p.surname?' unknown':'')+'" style="'+branchesById.get(id).style+';left:'+x+'px"><button class="person '+(p.sex==='F'?'f ':'')+(active?'root':'')+'" data-person="'+id+'" aria-label="'+esc(detail)+'" title="'+esc(detail)+'">'+avatar(p)+'<span class="txt">'+text+'</span>'+branchLabel(id)+(p.inferred?'<span class="assumed" aria-label="Предположение по отчеству">?</span>':'')+'</button>';
 if(peers.length)html+='<button class="peers" data-peers="'+id+'" title="Показать братьев и сестёр" aria-label="Братья и сёстры — '+esc(nick(p))+'">'+icon('people')+peers.length+'</button>';
 html+='</div>'
 }
 $('#nodes').innerHTML=html;measureRows();prepareLabels();wires();resetTrail();
}
function paint(){
 refreshLabels();
 sky.classList.toggle('compact',z<.79);
 sky.classList.toggle('tiny',z<.53);

 const overview=z<.83&&z*(bb.x2-bb.x1)<=sky.clientWidth+1&&z*(bb.y2-bb.y1)<=sky.clientHeight+1;
 sky.classList.toggle('overview',overview);
 const fitBtn=$('[data-go="fit"]');
 $('#fitLabel').textContent=overview?'Крупнее':'Обзор';
 fitBtn.title=overview?'Вернуться к крупным карточкам':'Показать дерево целиком';
 fitBtn.setAttribute('aria-label',fitBtn.title);fitBtn.setAttribute('aria-pressed',String(overview));
 surface.style.transform='translate('+tx+'px,'+ty+'px) scale('+z+')';$('#scale').textContent=Math.round(100*z)+'%'
}
const clamp=v=>Math.min(2.5,Math.max(Math.min(.09,(sky.clientWidth-10)/(bb.x2-bb.x1)),v));
function zoom(v,x=sky.clientWidth/2,y=sky.clientHeight/2){
 let nz=clamp(v);tx=x-(x-tx)*nz/z;ty=y-(y-ty)*nz/z;z=nz;paint()
}
function fit(open=false){
 stopZoom();
 const w=sky.clientWidth,h=sky.clientHeight,focus=pos(root);
 const auto=clamp(Math.min((w-10)/(bb.x2-bb.x1),(h-8)/(bb.y2-bb.y1),1.1));
 const scale=w<=600?.86:.81;
 z=auto;
 let top=bb.y1,bottom=bb.y2;
 const fork=[...positions.entries()].filter(([id,t])=>t.row===-2&&kin.up.has(id));
 if(open&&w>=900&&root===db.start&&fork.length===4){
  const extent=Math.max(...fork.map(([,p])=>Math.abs(p.x)))+cardW/2+54;
  z=Math.max(mode==='line'?.35:.23,Math.min(.94,w/(2*extent)));
  const high=Math.min(...[...positions.values()].filter(q=>q.y>=bb.y1&&
      (bb.y2-q.y+q.h/2+24)*z<=h).map(q=>q.y-q.h/2));
  tx=w/2;
  ty=h/2-(high+bb.y2)*z/2;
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
 ty=h/2-(top+bottom)*z/2;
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
 if(motion)cancelAnimationFrame(motion.frame);
 motion=null
}
function stepZoom(time){
 const q=motion;if(!q)return;
 const dt=Math.max(1,Math.min(50,time-q.tick));
 q.tick=time;
 const diff=Math.log(q.target/z);
 const done=Math.abs(diff)<.0008||time-q.started>340;
 const next=done?q.target:z*Math.exp(diff*(1-Math.exp(-dt/59)));
 const to=readableLevel(q.target);
 q.level=done?to:blend(q.level,to,1-Math.exp(-dt/81));
 zoom(next,q.x,q.y);
 if(done)motion=null;
 else q.frame=requestAnimationFrame(stepZoom)
}
function smoothZoom(value,x=sky.clientWidth/2,y=sky.clientHeight/2){
 const target=clamp(value);
 if(reduceZoom.matches){stopZoom();zoom(target,x,y);return}
 const now=performance.now();
 if(!motion){
  peek(null);
  motion={level:readableLevel(z),tick:now,frame:requestAnimationFrame(stepZoom)}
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
 pointers.set(e.pointerId,v);let b=sample();tx+=b.x-a.x;ty+=b.y-a.y;if(a.d&&b.d)zoom(z*b.d/a.d,b.x,b.y);else paint()
};
function end(e){pointers.delete(e.pointerId);if(!pointers.size){sky.classList.remove('grab');if(moving)disarm=Date.now()+240;moving=false}}
sky.onpointerup=end;sky.onpointercancel=end;
window.onresize=()=>{const trail=activeTrail;draw();if(trail)trace(trail);else fit(true)};
function pointed(target){return target?.closest?.('.node')?.querySelector('[data-person]')?.dataset.person}
sky.addEventListener('pointerover',e=>{if(!motion&&e.pointerType!=='touch'&&pointed(e.target)!==pointed(e.relatedTarget))peek(pointed(e.target))});
sky.addEventListener('pointerout',e=>{if(e.pointerType!=='touch'&&pointed(e.target)&&!pointed(e.relatedTarget))peek(null)});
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
 let list=db.people.filter(p=>terms.every(t=>norm([full(p),nick(p),p.birth,p.place,p.other,p.maiden,p.married,p.occupation,p.notes,p.versionNote,p.caption].join(' ')).includes(t))).sort((a,b)=>a.surname.localeCompare(b.surname,'ru')||a.given.localeCompare(b.given,'ru'));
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
 if(id!==root&&kin.related.has(id))html+='<button class="row find-path" data-trace="'+id+'">'+icon('branch')+'<span><strong>Показать путь родства</strong><small>'+esc(nick(by(root)))+' и '+esc(nick(p))+'</small></span></button>';
 if(id!==root)html+='<button class="row" data-root="'+id+'">'+icon('tree')+'Показать предков</button>';
 if(branchViews.length||root!==db.start||!kin.related.has(id))html+='<button class="row branch-home" data-go="'+(branchViews.length||root!==db.start?'returnHome':'close')+'">'+icon('back')+'К моей ветке</button>';
 html+='<button class="row" data-go="branchMenu">'+icon('branch')+'Перейти к другой ветви</button>';
 html+=info.filter(x=>x[1]).map(([a,b])=>'<h3>'+a+'</h3><p>'+esc(b)+'</p>').join('');
 for(const [label,q] of p.extraKin||[])html+='<h3>'+esc(label)+'</h3>'+row(by(q));
 for(let [label,arr] of relatives(id))if(arr.length)html+='<h3>'+label+'</h3>'+arr.map(q=>row(by(q),possibleParent(q,id)?'Возможный отец':possibleParent(id,q)?'Родство требует уточнения':sharedSiblings(id).includes(q)&&(by(id).possibleParent||by(q).possibleParent)?'Родство предположительное':'')).join('');
 if(p.source)html+='<h3>Источники</h3><p class="minor">'+esc(p.source)+'</p>';
 dialog('Карточка',html,previous);D.dataset.card=id
}
const actions={
 stats:()=>showBreakdown('all'),
 path:togglePath,
 branchMenu,returnHome:()=>returnView(true),backView:()=>returnView(),
 tree:()=>{branchViews.length=0;root=db.start;mode='line';draw();fit(true)},people,search:people,history,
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
   if(!kin.related.has(t.locate))root=t.locate;
   mode='all';draw();fit(false)
  }
  center(t.locate);$('#treeTitle').hidden=true;$('#branchReturn').hidden=false
 }
 if(t.root){dismiss();rememberView();root=t.root;mode='line';draw();fit(true)}
 if(t.peers){let arr=siblings(t.peers);dialog('Братья и сёстры','<p class="minor">'+esc(nick(by(t.peers)))+'</p>'+arr.map(id=>row(by(id))).join('')+'<div class="bline"><button class="primary" data-family="'+t.peers+'">Раскрыть ветвь</button></div>',t.peers)}
});
document.addEventListener('keydown',e=>{
 if(D.open)return;
 if(e.key==='Escape'&&(activeTrail||choosing)){resetTrail();fit(true);return}
 if((e.ctrlKey||e.metaKey)&&e.key.toLowerCase()==='k'){e.preventDefault();people();return}
 if(e.ctrlKey||e.altKey||e.metaKey)return;
 const ds={ArrowDown:[0,-48],ArrowUp:[0,48],ArrowRight:[-48,0],ArrowLeft:[48,0]};
 if(ds[e.key]){stopZoom();e.preventDefault();tx+=ds[e.key][0];ty+=ds[e.key][1];paint()}
 if(['=','+'].includes(e.key))actions.plus();if(e.key==='-')actions.minus();if(e.key==='0')actions.fit();
});
garden();draw();fit(true);
