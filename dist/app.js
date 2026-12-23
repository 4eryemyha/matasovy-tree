'use strict';
const esc=s=>String(s??'').replace(/[<>"'&]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'})[c]), ids=a=>[...new Set(a)], by=id=>db.people.find(q=>q.id===id);
function patronymic(given){
 const a=given.trim().split(/\s+/);
 return a.length>1&&/(?:ович|евич|овна|евна|ична|инична|ич|кызы|оглы|ныч)$/iu.test(a.at(-1))?a.at(-1):''
}
function missingMiddle(p){return !patronymic(p.given)?'(отчество неизвестно)':''}

const sky=$('#sky'),surface=$('#surface'),D=$('#drawer');
const db=SEED;
let root=db.start,mode='line',positions=new Map(),edges=[],tx=0,ty=0,z=1,bb,prev=null,toast;
const fam=id=>db.fams.find(f=>f.children.includes(id)),parents=id=>fam(id)?.parents||[],siblings=id=>(fam(id)?.children||[]).filter(i=>i!==id),marriages=id=>db.fams.filter(f=>f.parents.includes(id)),mates=id=>ids(marriages(id).flatMap(f=>f.parents)).filter(i=>i!==id),children=id=>ids(marriages(id).flatMap(f=>f.children));
const full=p=>[p.given,p.surname].filter(Boolean).join(' ')||nick(p);
function nick(p){if(!p.given&&!p.surname){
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
function relatives(id){return [['Родители',parents(id)],['Братья и сёстры',siblings(id)],['Партнёры',mates(id)],['Дети',children(id)]]}
function photoOK(value){
 return typeof value==='string'&&value.length<=180000&&/^data:image\/jpeg;base64,[a-zA-Z0-9+/]+=*$/.test(value)
}
function avatar(p){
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
// Partners are an indivisible horizontal unit. Order the units before choosing coordinates.
const mean=a=>a.reduce((s,n)=>s+n,0)/a.length;
const mid=a=>(Math.min(...a)+Math.max(...a))/2;
let cardW=312;const cardH=146,rowGap=62;
let stepY=cardH+rowGap,links=[],activeTrail=null,choosing=false;
function orderUnits(rows,groups){
 // A crossing occurs when two connections reverse order between adjacent rows.
 // A family with unnamed parents has only a sibling bar, and still needs its own space.
 const input=Array.from(rows.keys()).sort((a,b)=>a-b).map(r=>rows.get(r));
 const index=new Map(), units=input.flat(), order=input.map(row=>row.map(u=>units.indexOf(u)));
 const spans=groups.filter(g=>g.c.length).map(g=>({g,r:g.row}));
 const costs=[];
 for(let i=0;i<spans.length;i++)for(let j=0;j<i;j++)
  if(spans[i].r===spans[j].r)costs.push([i,j]);
 function rate(o){
  for(const a of o){let n=0;for(const i of a)for(const id of units[i].members)index.set(id,n++)}
  let loss=0;
  const ss=spans.map(({g})=>{
   const children=g.c.map(id=>index.get(id)),low=Math.min(...children),high=Math.max(...children);
   loss+=(high-low+1-children.length)*3;
   return {low,high,x:g.p.length?mean(g.p.map(id=>index.get(id))):null}
  });
  let conflicts=0;
  for(let [i,j] of costs){
   const a=ss[i],b=ss[j];
   if(!(a.high<b.low||b.high<a.low))conflicts++;
   else if(a.x!==null&&b.x!==null&&(a.x-b.x)*(a.low-b.low)<0)conflicts++;
  }
  for(let r=0;r<o.length;r++)o[r].forEach((v,k)=>loss+=Math.abs(order[r].indexOf(v)-k)*.08);
  return {o,score:conflicts*10000+loss,conflicts}
 }
 let best=rate(order),pool=[best];
 function alignAbove(o,r){
  if(r<=0)return;
  const rank=new Map(o[r].flatMap(k=>units[k].members).map((id,n)=>[id,n]));
  const targets=new Map();
  o[r-1].forEach(i=>{
   let lower=units[i].members.flatMap(id=>children(id)).filter(id=>rank.has(id));
   if(lower.length)targets.set(i,mid(lower.map(id=>rank.get(id))))
  });
  const a=o[r-1].filter(i=>targets.has(i)).sort((i,j)=>targets.get(i)-targets.get(j));
  let n=0;
  o[r-1]=o[r-1].map(i=>targets.has(i)?a[n++]:i);
 }
 const seen=new Set([order.join(';')]);
 // Try exchanging adjacent family blocks, allowing a second row to follow the first.
 const budget=Math.max(40,Math.floor(135000/Math.max(20,units.length+costs.length)));
 for(let pass=0;pass<8&&best.conflicts&&seen.size<budget;pass++){
  const candidates=[];
  for(const {o} of pool){
   for(let r=0;r<o.length;r++){
    const a=o[r];
    for(let i=0;i<a.length;i++)for(let j=0;j<a.length;j++){
     if(i===j||seen.size>=budget)continue;
     const b=a.slice();b.splice(j,0,b.splice(i,1)[0]);
     const next=o.slice();next[r]=b;
     if(r>0)alignAbove(next,r);
     let k=next.join(';');
     if(seen.has(k))continue;
     seen.add(k);
     const test=rate(next);candidates.push(test);
     if(test.score<best.score)best=test;
    }
   }
  }
  pool=candidates.sort((a,b)=>a.score-b.score).slice(0,12);
  if(!pool.length)break;
 }
 let slot=0;
 for(let r of [...rows.keys()].sort((a,b)=>a-b))rows.set(r,best.o[slot++].map(i=>units[i]))
}
function layout(){
 const all=mode==='all',vis=component(),of=new Map(),units=[];
 kin=classify(root);cardW=sky.clientWidth<=600?Math.max(168,Math.min(218,Math.floor((sky.clientWidth-48)/1.77))):312;
 sky.classList.toggle('whole',all);
 sky.style.setProperty('--card-w',cardW+'px');sky.style.setProperty('--card-h',cardH+'px');
 const coupleGap=34;
 for(let id of vis)if(!of.has(id)){
  let u={members:[id],x:0};
  for(let m of u.members){
   of.set(m,u);
   for(let q of mates(m))if(vis.has(q)&&!u.members.includes(q))u.members.push(q)
  }
  u.members.sort((a,b)=>(by(a).sex==='F')-(by(b).sex==='F')||a.localeCompare(b));
  units.push(u)
 }
 const offset=id=>{let u=of.get(id);return (u.members.indexOf(id)-(u.members.length-1)/2)*(cardW+coupleGap)};
 const data=db.fams.map(f=>({p:f.parents.filter(i=>vis.has(i)),c:f.children.filter(i=>vis.has(i))})).filter(f=>f.p.length||f.c.length>1);
 // Orient couples with their own sibling families on the outside of the ancestral branches.
 if(all)for(const u of units){
  const [a,b]=u.members;
  const side=q=>siblings(q).some(i=>mates(i).length);
  if(u.members.length===2&&siblings(a).length&&siblings(b).length&&side(a)&&!side(b))u.members.reverse()
 }
 const home=all&&vis.has(db.start)?db.start:root;
 const queue=[of.get(home)];queue[0].row=0;
 for(let u of queue)for(let f of data){
  let pc=f.p.some(id=>of.get(id)===u),ch=f.c.find(id=>of.get(id)===u);
  if(!pc&&!ch)continue;
  const x=pc?u.x+mean(f.p.map(offset)):u.x+offset(ch),row=pc?u.row:u.row-1;
  for(let id of [...f.p,...f.c]){
   const v=of.get(id);if(v.row!=null)continue;let idx=f.c.indexOf(id);
   v.row=idx<0?row:row+1;
   v.x=x+(idx<0?0:((idx-(ch?f.c.indexOf(ch):(f.c.length-1)/2))*(cardW+32)-offset(id)));
   queue.push(v)
  }
 }
 const rows=new Map();
 for(let u of units){if(!rows.has(u.row))rows.set(u.row,[]);rows.get(u.row).push(u)}
 const min=Math.min(...rows.keys()),max=Math.max(...rows.keys());
 for(let a of rows.values())a.sort((u,v)=>u.x-v.x);
 for(let f of data)f.row=f.c.length?of.get(f.c[0]).row:of.get(f.p[0]).row+1;
 if(all){
  // Place the main couple between their two sets of siblings.
  const pivot=of.get(home);
  function arrange(r,anchors){
   let a=rows.get(r),ordered=[];
   function take(u){if(u&&!ordered.includes(u))ordered.push(u)}
   for(let v of anchors){
    let before=[],after=[];
    for(let id of v.members){
     let side=offset(id)<0?before:after;
     for(let q of siblings(id))if(of.get(q)&&!anchors.includes(of.get(q)))side.push(of.get(q));
    }
    if(v===pivot&&v.members.length===1)before.push(...after.splice(0,Math.floor(after.length/2)));
    before.forEach(take);take(v);after.forEach(take)
   }
   a.forEach(take);rows.set(r,ordered)
  }
  arrange(pivot.row,[pivot]);
  for(let r=pivot.row;r>min;r--){
   const up=ids(rows.get(r).flatMap(u=>u.members.flatMap(i=>parents(i).map(q=>of.get(q)))).filter(Boolean));
   arrange(r-1,up)
  }
  for(let r=pivot.row;r<max;r++)arrange(r+1,ids(rows.get(r).flatMap(u=>u.members.flatMap(i=>children(i).map(q=>of.get(q)))).filter(Boolean)));
  orderUnits(rows,data);
  for(const a of rows.values()){
   const rank=new Map(a.flatMap(u=>u.members).map((id,n)=>[id,n]));
   for(let u of a)if(u.members.length===2){
    // Put the spouse on the outside of an otherwise contiguous set of siblings.
    const [left,right]=u.members;
    if((!parents(left).length&&siblings(right).some(q=>rank.get(q)<rank.get(left)))||
       (!parents(right).length&&siblings(left).some(q=>rank.get(q)>rank.get(right))))u.members.reverse()
   }
  }
 }
 // Pack siblings more closely than unrelated groups. Centre each parent group over its children.
 for(let a of rows.values()){
  let last;
  a.forEach((u,k)=>{
   const gap=all?(last&&fam(last.members.at(-1))?.children.includes(u.members[0])?48:82):80;
   u.pad=k?last.pad+(last.members.length+u.members.length-2)*(cardW+coupleGap)/2+cardW+gap:0;
   last=u;
  });
  let origin=mid(a.map(u=>u.pad));
  for(let u of a)u.x=u.pad-origin
 }
 const x=id=>of.get(id).x+offset(id);
 const order=new Map();
 for(let a of rows.values())a.flatMap(u=>u.members).forEach((id,i)=>order.set(id,i));
 for(let f of data)f.c.sort((a,b)=>order.get(a)-order.get(b));
 function aim(r,above){
  let blocks=[];
  for(const u of rows.get(r)){
   const targets=[];
   for(let f of data){
    if(!f.p.length||!f.c.length)continue;
    if(above){
     const ch=f.c.find(i=>of.get(i)===u);
     if(ch)targets.push(mean(f.p.map(x))+(cardW+48)*(f.c.indexOf(ch)-(f.c.length-1)/2)-offset(ch))
    }else if(f.p.some(i=>of.get(i)===u))targets.push(mid(f.c.map(x))-mean(f.p.map(offset)))
   }
   const desired=targets.length?mean(targets):u.x;
   const weight=targets.length?1:.1;
   blocks.push({list:[u],m:desired-u.pad,w:weight});
   while(blocks.length>1&&blocks.at(-2).m>blocks.at(-1).m){
    let b=blocks.pop(),a=blocks.pop(),w=a.w+b.w;
    blocks.push({list:a.list.concat(b.list),m:(a.m*a.w+b.m*b.w)/w,w})
   }
  }
  for(let {m,list} of blocks)for(let u of list)u.x=m+u.pad;
 }
 for(let step=0;step<12;step++){
  for(let r=max-1;r>=min;r--)aim(r,false);
  for(let r=min+1;r<=max;r++)aim(r,true)
 }
 positions.clear();
 for(let id of vis){
  const u=of.get(id);
  positions.set(id,{x:Math.round(x(id)),y:u.row*stepY,row:u.row})
 }
 edges=data;
 updateCounts(max-min+1)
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
 if(!kin.related.has(id))return 'Связь пока не указана';
 return mates(root).includes(id)?'Другая ветвь · Партнёр':'Другая ветвь'
}
function updateCounts(gens){
 const n=db.people.length,anc=kin.up.size,all=mode==='all';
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
 const yr=v=>year(v)||v;
 const date=v=>v?(/^(ок\.|~|ABT|≈)/i.test(v)?'ок. ':/^до /i.test(v)?'до ':/^после /i.test(v)?'после ':'')+yr(v):'';
 const b=date(p.birth),d=date(p.death);
 return b&&d?b+' — '+d:b?'род. '+b:d?'ум. '+d:''
}
// All poses use the same measured card, so zooming never changes the graph layout.
let labelPoses=[],lastDetailScale=0;
function zoomName(p){
 const token=v=>'<span class="namePart">'+esc(v)+'</span>';
 const family=p.surname?'<strong>'+token(p.surname)+'</strong>':'';
 const words=p.given.trim().split(/\s+/);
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
 const hues=new Map([['матасовы',153],['пятковы',28],['чекаловы',210]]);
 function branch(id,seen=new Set()){
  if(branchesById.has(id))return branchesById.get(id);
  if(seen.has(id))return '';
  seen.add(id);
  const own=familyPlural(by(id).surname);
  const ps=parents(id).slice().sort((a,b)=>(by(b).sex==='M')-(by(a).sex==='M'));
  const name=own||ps.map(i=>branch(i,seen)).find(Boolean)||'';
  branchesById.set(id,name);
  return name
 }
 for(const p of db.people)branch(p.id);
 const colors=new Map();hues.set('глазуновы',282);hues.set('скогоревы',345);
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
   const married=familyPlural(p.married||husband?.surname||''),birth=familyPlural(p.maiden);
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
 const id=[...a.c,...a.p].find(i=>branchesById.get(i)?.name);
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
 const subtitle=[p.occupation,p.caption].filter(Boolean).join(" · "),years=dates(p);
 const identity=zoomName(p)+(p.reconstructed?'<span class="approx" title="Имя восстановлено по семейным сведениям">≈</span>':'');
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
 stepY=h+rowGap;
 for(const el of cards){
  const pt=positions.get(el.dataset.id);
  pt.h=h;pt.y=pt.row*stepY;
  el.style.height=h+'px';el.style.top=pt.y+'px'
 }
 const pts=[...positions.values()],xs=pts.map(p=>p.x);
 bb={x1:Math.min(...xs)-cardW/2-18,x2:Math.max(...xs)+cardW/2+18,y1:Math.min(...pts.map(p=>p.y-p.h/2))-14,y2:Math.max(...pts.map(p=>p.y+p.h/2))+18};
}
const pathsHeart='M0 5S-6 1-6-2a3.3 3.3 0 016-1.6A3.3 3.3 0 016-2Q6 1 0 5Z';
const branchColors=['#427963','#9e6541','#506f8d','#806187','#658039'];
const pos=id=>positions.get(id);
function planWires(){
 const routes=edges.map((f,k)=>{
  const xs=f.c.map(id=>pos(id).x);
  const x=f.p.length?mean(f.p.map(id=>pos(id).x)):mid(xs);
  const y=f.p.length?pos(f.p[0]).y:pos(f.c[0]).y-stepY;
  const left=Math.min(x,...xs),right=Math.max(x,...xs);
  const low=f.c.length?pos(f.c[0]).y-pos(f.c[0]).h/2:y+stepY-cardH/2;
  const high=f.p.length?y+pos(f.p[0]).h/2:low-rowGap;
  return {...f,x,y,left,right,k,rail:(high+low)/2,ink:'var(--line)',from:f.p.length===2?y+11:high,to:low}
 });
 // Disjoint horizontal spans use the same height. A shared interval uses separate lanes.
 for(const level of new Set(routes.map(a=>a.row))){
  const group=routes.filter(a=>a.row===level).sort((a,b)=>a.x-b.x);
  const sorted=group.filter(a=>a.c.length);
  group.forEach((a,i)=>{if(mode==='all')a.ink=branchColors[(i+(level%5+5)*2)%5]});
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
   const pitch=Math.min(19,(rowGap-30)/(lanes.length-1));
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
  marks+='<g transform="translate('+x+' '+y+')"><circle r="11.5" fill="var(--bar)" stroke="currentColor" stroke-opacity=".4"/>'+P(pathsHeart,.55,'var(--gold)','var(--gold)')+'</g>'
 }
 if(!xs.length)return {d,marks};
 const taps=pa.length?[...xs,x]:xs;
 let lo=Math.min(...taps),hi=Math.max(...taps);
 const stem=(at,yy,sign)=>{
  const dir=at===lo?1:at===hi?-1:0;
  let bend=dir&&lo!==hi&&taps.filter(v=>v===at).length===1?
   Math.min(12,...taps.filter(v=>v!==at).map(v=>Math.abs(at-v)/2),Math.abs(yy-rail)/2):0;
  d+='M'+at+' '+yy+'V'+(rail-sign*bend);
  if(bend)d+='Q'+at+' '+rail+' '+(at+dir*bend)+' '+rail;
  return at+dir*bend
 };
 const joint=xs.map(cx=>stem(cx,to,-1));
 if(pa.length)joint.push(stem(x,from,1));
 if(hi>lo)d+='M'+Math.min(...joint)+' '+rail+'H'+Math.max(...joint);
 if(xs.length>1&&pa.length)marks+=circle(x,rail,3.8);
 for(let cx of xs){
  if(cx>lo&&cx<hi&&cx!==x)marks+=circle(cx,rail,3.1);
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
 $('#links').innerHTML=links.map(a=>'<g class="knot" data-group="'+a.k+'" style="'+wireColor(a)+';color:'+a.ink+'">'+inkRoute(a)+'</g>').join('')+'<g id="traced"></g>'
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
function draw(){

 stopZoom();
 layout();collectBranches();
 const focus=by(db.start);
 $('#surname').textContent=focus.surname?focus.surname.replace(/ова$/,'ов').replace(/ева$/,'ев').replace(/(ов|ев|ин)$/,'$1ы'):'Моя семья';
 document.title=$('#surname').textContent+' — Семейное древо';
 $$('[data-mode]').forEach(b=>b.setAttribute('aria-pressed',String(b.dataset.mode===mode)));
 let html='';
 for(let [id,{x,y,row}] of positions){
 const p=by(id),label=p.given?full(p):nick(p),peers=siblings(id).filter(i=>!positions.has(i)),active=id===root;
 const subtitle=[p.occupation,p.caption].filter(Boolean).join(" · "),years=dates(p),type=active?'focus':kin.direct.has(id)?'direct':'other';
 const text=cardText(p);
 const detail=[label,p.reconstructed,branchesById.get(id).legend||(branchesById.get(id).name?'Ветвь '+branchesById.get(id).name:'Ветвь не установлена'),missingMiddle(p),subtitle,years,p.inferred?'Предположение по отчеству':'',kindText(id)].filter(Boolean).join(', ');
 html+='<div data-id="'+id+'" class="node '+type+(p.inferred?' inferred':'')+(!p.given&&!p.surname?' unknown':'')+'" style="'+branchesById.get(id).style+';left:'+x+'px"><button class="person '+(p.sex==='F'?'f ':'')+(active?'root':'')+'" data-person="'+id+'" aria-label="'+esc(detail)+'" title="'+esc(detail)+'">'+avatar(p)+'<span class="txt">'+text+'</span>'+branchLabel(id)+(p.inferred?'<span class="assumed" aria-label="Предположение по отчеству">?</span>':'')+'</button>';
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
const clamp=v=>Math.min(2.5,Math.max(.09,v));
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
 D.innerHTML='<div class="dhead">'+(back?'<button class="round" data-person="'+back+'" aria-label="Назад">'+icon('back')+'</button>':'')+'<h2 id="dtitle">'+esc(title)+'</h2><button class="round" aria-label="Закрыть" data-go="close">'+icon('close')+'</button></div><div class="inside">'+content+'</div>';
 if(!D.open)D.showModal();D.scrollTop=0
}
D.addEventListener('click',e=>{if(e.target===D&&e.clientX<D.getBoundingClientRect().left)dismiss()});
function row(p,sub){
 return '<button class="row" data-person="'+p.id+'">'+avatar(p)+'<span><strong>'+esc(p.given?full(p):nick(p))+(p.inferred?' (?)':'')+'</strong><small>'+esc(sub||[p.occupation,life(p),p.place].filter(Boolean).join(', ')||'')+'</small></span>'+icon('more')+'</button>'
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
 let events=db.people.flatMap(p=>['birth','death'].map(k=>({p,k,d:year(p[k])}))).filter(a=>a.d).sort((a,b)=>a.d-b.d);
 dialog('Семейная хроника','<p class="minor">События с известным годом. Знак ≈ означает примерную дату.</p>'+events.map(({p,k,d})=>'<h3>'+esc(p[k])+'</h3>'+row(p,k==='death'?'Уход из жизни':['Рождение',p.place].filter(Boolean).join(', '))).join('')+(events.length?'':'<p>Запишите даты рождения в карточках близких.</p>'))
}
function profile(id){
 const p=by(id);
 let info=[['Как восстановлено имя',p.reconstructed],['Девичья фамилия',p.maiden],['Фамилия в браке',p.married],['Версия для проверки',p.versionNote],['Занятия',p.occupation],['Рождение',[p.birth,p.place].filter(Boolean).join(', ')],['Смерть',p.death],['Другие места и годы',p.other],['Воспоминания',p.notes]];
 let html='<div class="profile">'+avatar(p)+'<h2>'+esc(p.given?full(p):nick(p))+'</h2>'+(missingMiddle(p)?'<div class="minor">(отчество неизвестно)</div>':'')+'<p>'+(p.inferred?'Предположение по отчеству<br>':'')+esc(kindText(id))+'</p></div><div class="bline"><button class="primary" data-locate="'+id+'">'+icon('target')+'На дереве</button></div>';
 if(id!==root)html+='<button class="row find-path" data-trace="'+id+'">'+icon('branch')+'<span><strong>Показать путь родства</strong><small>'+esc(nick(by(root)))+' и '+esc(nick(p))+'</small></span></button>';
 if(id!==root)html+='<button class="row" data-root="'+id+'">'+icon('tree')+'Показать предков</button>';
 if(root!==db.start)html+='<button class="row" data-root="'+db.start+'">'+icon('user')+'Исходное дерево · '+esc(nick(by(db.start)))+'</button>';
 html+=info.filter(x=>x[1]).map(([a,b])=>'<h3>'+a+'</h3><p>'+esc(b)+'</p>').join('');
 for(let [label,arr] of relatives(id))if(arr.length)html+='<h3>'+label+'</h3>'+arr.map(q=>row(by(q))).join('');
 if(p.source)html+='<h3>Источники</h3><p class="minor">'+esc(p.source)+'</p>';
 dialog('Карточка',html)
}
const actions={
 stats:()=>showBreakdown('all'),
 path:togglePath,
 tree:()=>{root=db.start;mode='line';draw();fit(true)},people,search:people,history,
 plus:()=>zoomBy(1.18),minus:()=>zoomBy(1/1.18),one:()=>smoothZoom(1),fit:()=>fit($('#sky').classList.contains('overview')),focus:()=>center(root),close:dismiss,

};
document.addEventListener('click',e=>{
 let button=e.target.closest('button');if(!button)return;
 if(button.closest('#sky')&&Date.now()<disarm)return;
 const t=button.dataset;
 if(t.go){actions[t.go]?.();return}

 if(t.mode)showMode(t.mode);
 if(t.groupView)showBreakdown(t.groupView);
 if(t.person){
  if(choosing&&button.closest('#sky')){if(t.person!==root)trace(t.person);else msg('Выберите другого человека');return}
  profile(t.person)
 }
 if(t.hop)profile(t.hop);
 if(t.family){dismiss();mode='all';draw();fit(true);center(t.family,Math.max(z,.9));peek(t.family)}
 if(t.trace){dismiss();trace(t.trace)}


 if(t.locate){dismiss();resetTrail();center(t.locate)}
 if(t.root){dismiss();root=t.root;mode='line';draw();fit(true)}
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
