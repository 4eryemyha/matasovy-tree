const vm=require('vm'),fs=require('fs'),assert=require('node:assert/strict');
let html=fs.readFileSync('public/index.html','utf8');
assert.equal(html,fs.readFileSync('docs/index.html','utf8'));
assert(!/data-add=|data-edit=|data-go="add"|data-go="upload"|localStorage/.test(html));
let src=[...html.matchAll(/<script>([\s\S]*?)<\/script>/g)].map(t=>t[1]).join('\n');
const make=()=>({dataset:{},children:[],append(){},insertAdjacentHTML(){},remove(){},lastElementChild:{},close(){},showModal(){},hidden:false,addEventListener(){},setAttribute(){},style:{setProperty(){}},clientWidth:1920,clientHeight:812,classList:{add(){},remove(){},toggle(){},contains(){return false}}});
let tags=new Map,env={console,assert,window:{matchMedia(){return {}}},document:{body:make(),createElement:make,querySelector(q){if(!tags.has(q))tags.set(q,make());return tags.get(q)},querySelectorAll:()=>[],addEventListener(){}}};
vm.runInNewContext(src+`
for(const [scale,expected] of [[.18,0],[.19,1],[.27,1],[.32,1],[.35,2],[.37,2],[.38,3],[.75,3],[.76,4],[1.5,4],[.27,1]]){
 z=scale;refreshLabels();assert.equal(labelMode,expected);
}
assert.equal([-2,0,1,4,8,9,10].map(generationLabel).join(' '),'−II 0 +I +IV +VIII +IX +X');
{
 const rail=$('#generation'),guides=$('#guides');
 const before=[sky.clientWidth,sky.clientHeight];
 for(const [w,h] of [[320,568],[768,280],[1280,640],[1920,812],[3440,1220]]){
  sky.clientWidth=w;sky.clientHeight=h;
  for(const m of ['all','line']){
   root=db.start;showMode(m);fit();
   rail.children=tiers.map(()=>document.createElement('span'));guides.children=tiers.map(()=>document.createElement('i'));
   const fitY=ty,fitZ=z;
   for(const scale of [clamp(0),fitZ,.09,.38,1.5]){
    z=scale;
    for(const dy of [0,-h/2,h/2]){
     ty=h/2+(fitY-h/2)*z/fitZ+dy;
     const visible=[];
     guideRow=null;scalePaint();
     let edge=0;
     for(const [i,t] of tiers.entries()){
      const el=rail.children[i],top=Math.round(ty+z*t.top),bottom=Math.round(ty+z*t.y);
      assert.equal(el.hidden,top>=h||bottom<=0);
      if(el.hidden)continue;
      const y=parseInt(el.style.transform.slice(11)),size=parseInt(el.style.height);
      assert(y>=edge&&size>=14&&y+size<=h,'ruler overlap or clipped label at '+w);
      assert.equal(guides.children[i].style.top,top+'px');
      edge=y+size;visible.push(i);
     }
     if(dy===0&&scale===fitZ)assert.equal(visible.length,tiers.length);
     const marks=()=>rail.children.map(el=>[el.hidden,el.style.transform,el.style.height]);
     const original=marks();
     for(const i of visible){guideRow=tiers[i].row;scalePaint();assert.deepEqual(marks(),original)}
    }
   }
   rail.children=[];guides.children=[];guideRow=null;
  }
 }
 [sky.clientWidth,sky.clientHeight]=before;
}
// Fit and zoom use the same usable area, including landscape phone layouts.
{
 const rail=$('#generation'),tools=$('.bottom');
 const before=[sky.clientWidth,sky.clientHeight];
 for(const [w,h] of [[320,406],[844,250],[1920,766]]){
  sky.clientWidth=w;sky.clientHeight=h;sky.offsetTop=80;
  rail.offsetWidth=w<=680?31:44;
  tools.offsetHeight=44;tools.offsetTop=sky.offsetTop+h-64;
  for(const m of ['all','line']){
   showMode(m);fit();
   assert(inOverview());
   assert(tx+z*bb.x1>=rail.offsetWidth&&tx+z*bb.x2<=w);
   assert(ty+z*bb.y1>=0&&ty+z*bb.y2<=h-64);
   const fitted=z;zoom(z);assert.equal(z,fitted);
   tx+=w;paint();assert(!inOverview());assert.equal($('#fitLabel').textContent,'Обзор');
  }
 }
 delete rail.offsetWidth;delete tools.offsetHeight;delete tools.offsetTop;delete sky.offsetTop;
 [sky.clientWidth,sky.clientHeight]=before;
}
let cnt=0; for(let p of db.people){
 root=p.id;
 for(let m of ['all','line']){
  showMode(m);assert.equal(positions.size,m==='all'?kin.related.size:kin.up.size+1+Number(positions.has('I107')&&!kin.up.has('I107')&&root!=='I107'));
  const grouped=[root,...kin.up,...kin.down,...kin.others];
  assert.equal(grouped.length,kin.related.size,'Дубли в сводке '+root+' '+m);
  assert.deepEqual(new Set(grouped),kin.related);
  assert.equal(kin.direct.size,kin.up.size+kin.down.size);
  if(m==='all'&&!positions.has(db.start)){
   for(const [i,a] of positions)for(const [j,b] of positions)if(i<j){
    assert(Math.abs(a.x-b.x)>=cardW+32||Math.abs(a.y-b.y)>=(a.h+b.h)/2+32,i+' / '+j);
   }
  }
  for(const [id] of positions){if(id!==root)assert(routeTo(id).length);cnt++}
 }
 profile(p.id);assert(!D.innerHTML.includes('data-edit'));dismiss();
}
for(const id of ['I107','I111']){
 root=id;showMode('all');showBreakdown('all');
 const entries=Array.from(D.innerHTML.matchAll(/data-person="(I[0-9]+)"/g),s=>s[1]);
 assert.equal(entries.length,db.people.length);
 assert.equal(new Set(entries).size,db.people.length);dismiss();
 showMode('line');assert(kin.up.has('I109'));
}
for(const [a,b,label] of [
 ['I62','I239','Возможная сестра'],['I239','I174','Возможный брат'],
 ['I275','I279','Возможный брат'],['I68','I239','Возможная дочь'],
 ['I161','I204','Сестра'],['I165','I204','Дочь'],['I166','I204','Возможная дочь']
]){
 root=a;showMode('all');
 const steps=routeTo(b);assert.equal(steps.length,1);
 assert.equal(relation(steps[0]),label);
 assert.equal(inkRoute(steps[0].f,[a,b]).includes('wire maybe'),label.startsWith('Возмож'));
 if(parents(b).includes(a))assert.equal(kin.tentativeDown.has(b),label.startsWith('Возмож'));
}
root=db.start;
showMode('all');for(let id of db.people.filter(p=>parents(p.id).some(i=>by(i).sex==='M')).map(p=>p.id)){
 const p=by(id);
 if(p.memorial&&!p.given){assert(p.label);assert(!p.surname);continue}
 assert(p.given);
 if(p.surnameUnknown){
  assert.equal(p.surname,'');assert.equal(p.caption,'Фамилия неизвестна');
  if(id==='I134'){
   assert.equal(parents(id).join(','),'I133');
   assert(!by('I133').surname && p.source.includes('3/15/225'));
  }else{
  assert(fam(id).coParentsOnly);assert(parents(id).some(i=>by(i).inferred&&!by(i).surname));
  }
 }else assert(p.surname,'Фамилия '+id);
 if(parents(id).some(i=>by(i).sex==='M'&&by(i).given))assert.equal(missingMiddle(p),'');
}
root=db.start;
// Blood relatives include descendants of any shared ancestor.
const blood=new Set([root,...classify(root).up]);
for(const id of blood)for(const child of children(id))blood.add(child);
for(const p of db.people)if(p.byPatronymic||p.inferred){
 assert(children(p.id).some(id=>blood.has(id)),'Проверьте основание для добавления отца '+p.id);
}
assert.equal(by('I32').maiden,'Сидорова');
assert(parents('I32').includes('I61')&&by('I61').inferred);
assert.equal(by('I37').given,'Иван Иванович');
assert(parents('I37').includes('I63'));
assert.equal(by('I49').given,'Александра Ивановна');
assert(by('I49').memorial&&life(by('I49')).includes('1910'));
assert(by('I50').memorial&&!by('I50').given);
assert.equal(by('I44').death,'14.01.2003');
// Step relationships connect separate branches without creating biological ancestors.
const reachable=new Set(classify(root).related);
for(const id of reachable)for(const [label,q] of by(id).extraKin||[]){
 assert(label && by(q).extraKin.some(pair=>pair[1]===id));
 for(const n of classify(q).related)reachable.add(n);
}
assert.equal(reachable.size,db.people.length);
assert(!classify('I67').up.has('I107'));
assert(by('I67').extraKin.some(([label,id])=>label==='Отчим'&&id==='I107'));
assert.equal(parents('I65').join(','),'I63,I64');
assert.equal(parents('I37').join(','),parents('I65').join(','));
assert(sharedSiblings('I114').includes('I115'));
assert.equal(by('I67').surname,'Бабкин');
assert.equal(parents('I102').join(','),'I67');
assert.equal(parents('I105').join(','),'I67,I104');
assert.equal(parents('I106').join(','),'I67,I104');
assert.deepEqual(parents('I67').join(','),'I171,I108');
assert(parents('I67').every(p=>!possibleParent(p,'I67')));
assert(fam('I67').coParentsOnly);
assert(!possibleParent('I67','I63') && parents('I63').includes('I67'));
assert.equal(parents('I171').join(','),'I216');
assert.equal(parents('I177').join(','),'I218');
assert.equal(parents('I218').join(','),'I216');
assert.equal(parents('I165').join(','),'I167,I289');
assert.equal(by('I177').maiden,'Землякова');
assert.equal(by('I177').given,'Марина Прокофьевна');
assert.equal(by('I179').birth,'март 1849');
for(const i of ['I171','I177','I159','I62','I37'])assert(classify(i,'line').up.has('I216'));
function localAncestors(id,m){
 const all=classify(id,m).up;
 // The shared ancestor occupies the Ivan side, with a shortcut on Prokofiy's side.
 if(all.has('I218')&&!all.has('I171'))all.delete('I216');
 return all;
}
assert.equal(parents('I203').join(','),'I63');
assert.equal(parents('I210').join(','),'I68,I159');
assert.equal(parents('I214').join(','),'I211,I212');
assert(!classify('I159').up.has('I211'));
assert.equal(parents('I159').join(','),'I180,I222');
assert.equal(parents('I180').join(','),'I176,I177');
assert.equal(parents('I176').join(','),'I175,I227');
assert(!possibleParent('I227','I176')&&!possibleParent('I175','I176'));
assert.equal(parents('I175').join(','),'I223,I224');
assert.equal(parents('I223').join(','),'I225,I226');
assert.equal(parents('I228').join(','),'I223,I224');
assert.equal(parents('I233').join(','),'I228');
assert.equal(parents('I244').join(','),'I240,I241');
assert(!classify('I224').related.has('I244'));
assert(possibleParent('I68','I239')&&possibleParent('I159','I239'));
for(const i of ['I223','I224','I225','I226','I227']){
 assert(classify('I159','line').up.has(i));
 assert(!classify('I171','line').up.has(i));
}
assert(!db.people.some(p=>p.id==='I170'));
assert.equal(parents('I161').join(','),'I165,I166');
assert(!possibleParent('I165','I161'));
assert.equal(parents('I174').join(','),'I68,I159');
assert.equal(parents('I173').join(','),'I111');
for(const i of [111,112,113,127,128,172])assert.equal(parents('I'+i).join(','),'I107,I108');
assert(!classify('I67').up.has('I133'));
assert.equal(parents('I62').join(','),'I68,I159');
assert.equal(by('I62').maiden,'Старикова');
for(const i of ['I62','I68','I159','I175','I176','I227']){
 assert(!by(i).hypothesis && classify(root).up.has(i) && !classify(root).tentative.has(i),i);
}
assert(!classify(root).up.has('I107'));
for(const i of ['I109','I116','I123'])assert(parents(i).includes('I131'));
const childrenSeen=new Set();
for(const f of db.fams)for(const id of f.children){
 assert(!childrenSeen.has(id),'Две родительские записи '+id);childrenSeen.add(id)
}
assert.equal(parents('I68').join(','),'I161,I162');
assert.equal(parents('I162').join(','),'I263,I264');
for(const id of ['I162','I263','I268','I275','I277']){
 assert(classify('I5','line').up.has(id)&&!classify('I4','line').up.has(id));
}
assert.deepEqual(sharedSiblings('I27').sort().join(','),'I249,I250');
assert.equal(children('I249').length,5);
assert.equal(parents('I252').join(','),'I249');
assert.equal(parents('I255').join(','),'I249');
assert.equal(parents('I257').join(','),'I256,I255');
assert.equal(parents('I260').join(','),'I253');
assert.equal(children('I37').length,9);
assert.equal(children('I37').filter(i=>by(i).memorial).length,3);
assert.equal(children('I43').length,2);
assert.equal(children('I40').length,0);
assert.equal(siblings('I11').length,2);
assert.equal(by('I33').given,'Михаил Иванович');
assert.equal(by('I34').birth,'11.06.1929');
assert.equal(by('I35').birth,'15.09.1928');
assert.equal(by('I13').maiden,'Гостева');
assert.equal(by('I14').maiden,'Матасова');
assert.equal(by('I8').birth,'03.06.1912');
assert(fam('I14').marriage.includes('1946'));
assert(!by('I27').inferred&&!by('I28').inferred);
for(const i of ['I84','I86','I88','I13','I89'])assert(parents(i).includes('I28')&&parents(i).includes('I77'));
assert(by('I89').memorial);
assert.equal(by('I87').death,'26.12.2008');
assert.equal(by('I80').birth,'08.11.1927');
assert(divorced('I94','I95'));
assert(sharedSiblings('I96').includes('I97')&&sharedSiblings('I97').includes('I96'));
assert.equal(parents('I96').join(','),'I94');
assert.equal(parents('I93').join(','),'I91');
assert(parents('I97').includes('I95')&&parents('I97').includes('I94'));
for(const w of [320,390,600,768,1920]){
 sky.clientWidth=w;
 for(const m of ['all','line']){
  showMode(m);
  assert.equal(pos(root).x,0);
  assert.equal(pos('I4').x,-pos('I5').x);
  const pts=Array.from(positions);
  for(const [id,p] of pts){
   assert(Number.isFinite(p.x)&&Number.isFinite(p.y));
   for(const [other,q] of pts)if(other!==id)assert(Math.abs(q.x-p.x)>=cardW+32||Math.abs(q.y-p.y)>=p.h+32,id+' / '+other);
   if(p.row<-1){
    const path=routeTo(id);
    // Step households can occupy free space above the centre without changing sides of the ancestral tree.
    assert(Math.sign(p.x)===Math.sign(pos(path[0].to).x),'Неверная сторона '+id);
   }
  }
  const rails=links.filter(a=>a.c.length);
  // Separate the two families across generations, even when cards do not
  // occupy the same row. The line view omits collateral households.
  const sides=[['I68','I159'],['I37','I62'],['I171','I108']];
  assert.equal(links.filter(f=>f.bridge?.kind==='shared').length,1);
  assert(pos('I218').x>=pos('I177').x && pos('I218').row===pos('I177').row-1);
  assert(kin.up.has('I216') && kin.up.has('I218'));
  const crossLink=links.find(f=>f.bridge?.kind==='shared');
  const wire=inkRoute(crossLink);
  assert(wire.includes('wire-gap')&&!wire.includes('NaN'));
  assert.equal(pos('I216').y,pos('I218').y);
  const passage=Number(wire.match(/ V([-0-9.]+) Q[-0-9.]+ ([-0-9.]+)/)[2]);
  assert(passage>bb.y1 && passage<Math.min(...pts.map(([,p])=>p.y-p.h/2))-32);
  const ascent=Number(wire.match(/ V[-0-9.]+ Q([-0-9.]+)/)[1]);
  for(const [id,p] of positions)if(p.row<pos('I218').row){
   for(const x of [ascent,pos('I218').x])assert(Math.abs(x-p.x)>cardW/2+12,'Общий предок, спуск над '+id);
  }
  for(const [id,p] of positions)if(pos('I216').x<p.x&&p.x<=pos('I218').x)
   assert(Math.abs(p.y-passage)>p.h/2+12,'Общий предок, пересечение с '+id);
  for(const a of rails)if(a.right>=pos('I216').x&&a.left<=pos('I218').x)
   assert(Math.abs(a.rail-passage)>8,'Общий предок, линия рядом с '+a.p);
  for(const id of ['I216',...children('I216').filter(i=>i!=='I218')])if(pos(id))assert(pos(id).x<=pos('I171').x,'Семья Семёна '+id);
  for(const [a,b] of sides){
   for(const i of localAncestors(a,m))if(pos(i))assert(pos(i).x<=pos(a).x+.01,'Левая граница '+a+' / '+i);
   for(const i of localAncestors(b,m))if(pos(i))assert(pos(i).x>=pos(b).x-.01,'Правая граница '+b+' / '+i);
  }
  if(m==='all'){
   for(const id of scenes.zem)assert(pos(id).x>=pos('I159').x,'Земляковы '+id);
   for(const id of [163,164,169,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,204,205,206,207,208,209]){
    assert(pos('I'+id).x<=pos('I68').x,'Стариковы '+id);
   }
   for(const id of [190,196])for(const child of children('I'+id))assert(pos(child).x<pos('I187').x);
   assert(pos('I161').x<pos('I162').x);
   for(let id=263;id<=288;id++){
    assert(pos('I'+id).x>=pos('I162').x && pos('I'+id).x<pos('I159').x,'Горекины '+id);
   }
   for(const id of [28,77,84,85,86,87,88,89,100,101])assert(pos('I'+id).x<=pos('I6').x);
   for(const id of [16,17,18,19,9,15,22,23,24,25])assert(pos('I'+id).x>=pos('I7').x);
   for(let id=249;id<=260;id++)assert(pos('I'+id).x<pos('I27').x);

  }
  if(m==='line'){
   for(const f of rails)if(f.p.length===1)assert.equal(pos(f.p[0]).x,pos(f.c[0]).x,'Один родитель '+f.p);
   assert.equal(pos('I168').x,pos('I167').x);
   assert.equal(pos('I289').x,pos('I165').x);
   assert.equal(pos('I289').x-pos('I167').x,cardW+42);
   assert.equal(pos('I6').x+pos('I7').x,pos('I13').x+pos('I9').x);
   assert(pos('I107')&&pos('I168'));
   for(const id of ['I180','I222','I176','I177','I175'])assert(pos(id)&&kin.up.has(id),id);
   for(const [id,p] of positions)assert(!by(id).inferred);
   assert.equal(pos('I182').x,pos('I62').x);
   assert.equal(pos('I171').x,pos('I35').x);
   assert.equal(pos('I67').x,mid([pos('I171').x,pos('I108').x]));
   assert(pos('I107').x<pos('I62').x);
   assert(!kin.up.has('I107'));
   for(const a of rails.filter(a=>a.p.length===2)){
    const [l,r]=a.p;
    // A lone parent is centred. That parent's own couple may use
    // half a pitch on the empty side, but cannot enter a sibling branch.
    const left=localAncestors(l,'line'),right=localAncestors(r,'line');
    const allowance=left.size&&right.size?0:(cardW+42)/2;
    for(const i of left)assert(pos(i).x<=pos(l).x+allowance);
    for(const i of right)assert(pos(i).x>=pos(r).x-allowance);
    for(const i of left)for(const k of right)assert(pos(i).x+cardW+32<=pos(k).x);
   }
   const pitch=cardW+42;
   assert(Math.abs(pos('I5').x-pos('I30').x)<4*pitch,'Ширина Наталья — Александр');
   assert(Math.abs(pos('I6').x-pos('I8').x)<3*pitch,'Ширина Вячеслав — Михаил');
   assert(bb.x2-bb.x1<28*pitch,'Дальние поколения растянули родословную');
   const spans=new Map();
   for(const a of rails){
    const child=pos(a.c[0]);
    if(a.p.length!==2)continue;
    for(const id of a.p){
     const span=Math.abs(pos(id).x-a.x);
     assert(Math.abs(span-(cardW+42)/2)<.01);
     if(spans.has(a.row))assert(Math.abs(span-spans.get(a.row))<.001);
     spans.set(a.row,span);
    }
   }
  }
  if(m==='all'){
   for(const id of ['I27','I28','I36','I90']){
    const rail=rails.find(a=>a.p.includes(id));
    assert(Math.abs(rail.x-mid(rail.c.map(i=>pos(i).x)))<=.51,'Центр скобки '+id+' / '+w);
   }
   assert.equal(positions.size,268);
   for(let id=228;id<=238;id++)assert(pos('I'+id).x>pos('I159').x);
   assert(!positions.has('I244'));
   const filatRails=rails.filter(a=>a.p.includes('I67'));
   assert.equal(filatRails.length,2);
   assert.equal(filatRails[0].rail,filatRails[1].rail);
   for(const [id,p] of positions)if(p.row<pos('I62').row){
    if(by(id).surname.startsWith('Бабкин'))assert(p.x+cardW/2<pos('I62').x-cardW/2,'Над Прасковьей '+id);
    if(by(id).surname.startsWith('Стариков'))assert(p.x-cardW/2>pos('I37').x+cardW/2);
   }
   for(const [a,b] of [[10,38],[70,41],[39,42],[63,136]])assert.equal(pos('I'+a).x,pos('I'+b).x);
   for(const [a,b] of [[8,13],[13,84],[89,19],[32,38],[38,70],[39,40],[40,34],[35,43]])
    assert(pos('I'+b).x-pos('I'+a).x>=cardW+32);
   assert.equal(pos('I6').x,pos('I89').x);
   for(const a of rails)for(const b of rails)if(a!==b){
    for(const [x,y] of [[a.x,a.from],...a.c.map(i=>[tapX(a,i),pos(i).y-pos(i).h/2])]){
     if(x>=b.left-5&&x<=b.right+5)assert(b.rail<Math.min(y,a.rail)||b.rail>Math.max(y,a.rail),'Пересечение '+a.p+' / '+b.p);
    }
   }
   for(const q of archOnly)assert(!pos(q));
   assert(!pos('I133'));
   assert.equal(pos('I67').x,mid([pos('I171').x,pos('I108').x]));
   assert(pos('I108').x<pos('I107').x);
   assert(pos('I136').x<pos('I65').x);
   assert(pos('I103').x>pos('I117').x&&pos('I103').x<pos('I63').x);
   assert(Math.abs(pos('I160').x-mid([pos('I68').x,pos('I159').x]))<.01);
   for(const group of [[105,106,103,102,63],[10,33,11,54,55],[107,108,171],children('I37').map(id=>id.slice(1))]){
    assert.equal(new Set(group.map(n=>pos('I'+n).y)).size,1,'Высота поколения '+group);
   }
   for(const a of rails)for(const child of a.c)for(const parent of a.p)
    assert(pos(child).y-pos(parent).y>=pos(child).h+48,'Высота '+child);
   for(const p of db.people.filter(p=>/^Бабкин/.test(p.surname)&&p.id!=='I35'&&positions.has(p.id)))
    assert(pos(p.id).x>=pos('I35').x,'Слева от Зинаиды '+p.id);
   assert(pos('I31').x<cardW&&pos('I25').x>-cardW);
   assert(pos('I39').y===pos('I34').y&&pos('I41').y<pos('I10').y);
   assert(pos('I20').x===mid([pos('I19').x,pos('I18').x]));
   for(const a of rails)for(const child of a.c)for(const [id,p] of positions){
    if(id===child)continue;
    if(p.y+p.h/2>a.rail&&p.y-p.h/2<pos(child).y-pos(child).h/2)
     assert(Math.abs(tapX(a,child)-p.x)>cardW/2,'Линия к '+child+' через '+id);
   }
   for(let i=1;i<tiers.length;i++)
    assert(Math.abs(tiers[i].top-tiers[i-1].y+68-rowGap())<.01,'Отступ поколения '+i);
   assert.equal(new Set(tiers.map(t=>t.g)).size,tiers.length);
   assert(pos('I33').x-pos('I10').x<pos('I55').x-pos('I54').x);
   assert(pos('I11').x-pos('I10').x<=2*(cardW+85));
   assert(routeTo('I107').some(s=>relation(s)==='Отчим'));
   assert(routeTo('I171').some(s=>s.to==='I171'&&relation(s)==='Отец'));



   for(const [child,side] of [['I30',-1],['I10',1],['I34',-1],['I35',1],['I37',-1],['I62',1]]){
    const partner=mates(child)[0];
    const split=(pos(child).x+pos(partner).x)/2;
    for(const id of localAncestors(child,m))assert(side*(pos(id).x-split)>0,child+' / '+id);
   }
   assert(branchesById.get('I62').halves.includes(branchesById.get('I68').name));
   const cousin=pos('I118'),ath=pos('I65'),ivan=pos('I37');
   assert.equal(cousin.y,ath.y);
   assert.equal(cousin.y,ivan.y);
   assert(ath.x-cousin.x>=cardW+32 && ath.x-pos('I136').x<2.5*(cardW+42) && pos("I136").x-cousin.x>cardW+90);
   assert(ath.x<ivan.x);
   for(const id of ['I102','I117','I63','I64'])assert(pos(id).y<cousin.y);
   assert(pos('I36').x<pos('I34').x&&pos('I37').x>pos('I35').x);
  }
  for(const a of rails){
   for(const id of a.c){
    assert.equal(pos(id).row,a.row);
    const dx=Math.abs(tapX(a,id)-a.x);
    assert(dx===0||dx>=Math.min(52,cardW/4));
   }
   assert(!branchGeometry(a).marks.includes('r="4.2"'));
   assert(!branchGeometry(a).marks.includes('r="3.3"'));
   for(const id of a.p)assert.equal(pos(id).row,a.row-1);
   for(const b of rails)if(a.row===b.row&&a.k!==b.k){
    if(a.right+12>=b.left&&b.right+12>=a.left){
     assert(m==='line'||a.p.some(p=>b.p.some(q=>sharedSiblings(p).includes(q)))||a.inward||b.inward||a.p.some(id=>b.p.includes(id))||a.c.some(id=>pos(id).lift)||b.c.some(id=>pos(id).lift),'Необъяснимое пересечение '+a.p+' и '+b.p);
     assert(Math.abs(a.rail-b.rail)>=40,'Не разделены линии '+a.p+' и '+b.p);
    }
   }
   for(const [id,p] of pts)if(!a.p.includes(id)&&!a.c.includes(id)){
    if(Math.abs(p.y-a.rail)<p.h/2+6)assert(p.x+cardW/2<a.left||p.x-cardW/2>a.right);
    if(p.y>a.from&&p.y<a.rail)assert(Math.abs(p.x-a.x)>cardW/2+6);
   }
  }
  if(m==='all'){
   fit(false);assert((bb.x2-bb.x1)*z<=w);
  }
 }
}
root=db.start;sky.clientWidth=1280;showMode('all');center('I67',.87);
const entry=[root,mode,tx,ty,z];
branchMenu();assert(D.innerHTML.includes('Стариковы'));dismiss();
visitBranch('I107');assert(positions.has('I107'));assert(!$('#branchReturn').hidden);
const archip=[root,mode,tx,ty,z];
visitBranch('I68');assert(positions.has('I68'));returnView();
assert.deepEqual([root,mode,tx,ty,z],archip);
returnView(true);assert.deepEqual([root,mode,tx,ty,z],entry);
assert($('#branchReturn').hidden);
profile('I67');profile('I107',true);profile('I109',true);
assert.equal(cardHistory.pop(),'I107');profile('I107',false,true);
assert.equal(cardHistory.at(-1),'I67');dismiss();
for(const width of [320,390,768,1280,1920]){
 sky.clientWidth=width;showMode('line');branchMenu();
 const destinations=[...D.innerHTML.matchAll(/data-visit="(I[0-9]+)"/g)].map(t=>t[1]);
 assert(destinations.length>=12);dismiss();
 for(const id of destinations){
  visitBranch(id);assert(positions.has(id));
  assert(Math.abs(tx+pos(id).x*z-width/2)<.01);
  returnView(true);assert.equal(root,db.start);assert.equal(mode,'line');
 }
}
for(const w of [390,1280,1920,2560]){
 sky.clientWidth=w;root=db.start;showMode('all');
 const initial=[tx,ty,z];
 for(const scene of Object.keys(scenes)){
  visitScene(scene);
  assert.equal(positions.size,classify(root).related.size);
  if(scene==='zem')assert(pos('I180')&&pos('I222')&&pos('I159')&&pos(db.start));
  if(scene==='archip')assert(root==='I107'&&pos('I109')&&pos('I107')&&!pos('I67'));
  assert(Number.isFinite(tx+ty+z));
  if(w>=1280)for(const id of scenes[scene])assert(Math.abs(tx+pos(id).x*z-w/2)+cardW*z/2<w/2,scene+' '+id+' '+w);
  returnView(true);
  for(const [i,v] of [tx,ty,z].entries())assert(Math.abs(initial[i]-v)<.01)
 }
}
console.log('routes',cnt,db.people.length,db.fams.length);
`,env);
