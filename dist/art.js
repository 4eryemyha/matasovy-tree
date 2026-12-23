const $=q=>document.querySelector(q), $$=q=>[...document.querySelectorAll(q)];
const paths={
tree:'M9 3h6v5H9z M2 16h6v5H2z M16 16h6v5h-6z M12 8v4M5 16v-4h14v4',
people:'M15 20v-1a6 5 0 00-6-5H8a6 5 0 00-6 5v1 M12 7.5a3.5 3.5 0 11-7 0 3.5 3.5 0 117 0 M16 4a3.6 3.6 0 010 7m1 3q5 1 5 6',
book:'M12 6Q7 3 2 5v14q5-2 10 1 5-3 10-1V5q-5-2-10 1V20',
search:'M18 10.5a7.5 7.5 0 11-15 0 7.5 7.5 0 0115 0M16 16l5 5',
dots:'M4 12h.2M12 12h.2M20 12h.2',plus:'M4 12h16M12 4v16',minus:'M4 12h16',
leaf:'M20 3C14 6 8 2 5 9c-3 7 3 12 9 10 6-2 7-11 6-16zM3 22q3-7 12-12',
stars:'M11 3q.5 8 8 9-7.5 1-8 9-1-8-8-9 7-1 8-9zM19 2v6m-3-3h6',
grid:'M3 3h7v7H3z M14 3h7v7h-7z M3 14h7v7H3z M14 14h7v7h-7z',
fit:'M9 4H4v5M15 4h5v5M4 15v5h5m6 0h5v-5',
target:'M20 12a8 8 0 11-16 0 8 8 0 1116 0M12 2v4m0 12v4M2 12h4m12 0h4M14 12a2 2 0 11-4 0 2 2 0 114 0',
file:'M3 4h18v5H3zM5 9v11h14V9M10 13h4',
close:'M5 5l14 14M5 19L19 5',edit:'M4 20l5-1L21 7l-4-4L5 15zM14 6l4 4',
pin:'M12 22S4 14 4 9a8 8 0 1116 0c0 5-8 13-8 13zM15 9a3 3 0 11-6 0 3 3 0 116 0',
check:'M4 12l5 5L20 6',heart:'M12 21S2 14 2 8a5.4 5.4 0 0110-2 5.4 5.4 0 0110 2c0 6-10 13-10 13Z',
back:'M15 5l-7 7 7 7',more:'M9 5l7 7-7 7',remove:'M4 6h16M9 3h6M6 6l1 15h10l1-15M10 10v7m4-7v7',
branch:'M4 20v-6c0-6 12 0 12-7V4M4 4v16M13 4h6v5h-6z',
disk:'M4 4h13l3 3v13H4zM8 4v6h8V4M8 20v-6h8v6',
folder:'M2 6q0-2 2-2h6l2 3h8q2 0 2 2v9q0 2-2 2H4q-2 0-2-2Z',
user:'M16 8a4 4 0 11-8 0 4 4 0 118 0M4 21q0-7 8-7t8 7'
};
function icon(k){return '<svg class="icon" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="'+(k==='dots'?3.4:1.75)+'" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="'+paths[k]+'"/></svg>'}
$$('[data-i]').forEach(i=>i.outerHTML=icon(i.dataset.i));
const circle=(x,y,r,f='currentColor')=>'<circle cx="'+x+'" cy="'+y+'" r="'+r+'" fill="'+f+'"/>';
const P=(d,w=1,f="none",s="currentColor")=>'<path d="'+d+'" stroke="'+s+'" stroke-width="'+w+'" fill="'+f+'" stroke-linecap="round" stroke-linejoin="round"/>';
const G=(t,b,opacity=1)=>'<g transform="'+t+'" opacity="'+opacity+'">'+b+'</g>';
function logo(){
 let mark=P('M30 50 Q32 35 31 16 M34 50 Q32 35 33 16 M17 54 Q26 53 30 47 M47 54 Q36 53 34 47 M24 57 Q30 55 32 51 Q34 55 40 57',1.8);
 for(let k of [-1,1]){
 let side=P('M32 44Q31 36 17 33L10 28 M32 37Q37 27 47 28Q51 28 54 23 M32 29Q39 26 41 16 M32 45Q35 40 44 38 L51 34',1.8);
 for(let [x,y,t] of [[37,12,22],[45,14,55],[48,21,24],[55,20,45],[55,29,70],[45,25,-20],[60,33,40],[39,20,-28],[39,34,25],[51,41,95],[42,44,55],[47,34,65]]) side+=G('translate('+x+' '+y+') rotate('+t+')',P('M0 4Q-4 0 0-4Q4 0 0 4',0,'currentColor'));
 mark+=G(k===1?'':'translate(64 0) scale(-1 1)',side)
 }return mark+G('translate(32 7)',P('M0 5Q-4 0 0-5Q4 0 0 5',0,'currentColor'))
}
$('#seal').innerHTML=logo();
function portrait(p){
 const woman=p.sex==='F',male=p.sex==='M',eld=p.birth&&parseInt(p.birth)<1950;
 let face=(!woman&&!male)?'':woman?
 'M7 64C7 54 24 53 25 43Q25 39 21 41Q16 42 17 37L16 35L17 34L15 33L16 31Q11 31 14 28L17 23Q15 12 26 9C41 5 50 14 48 27Q48 35 40 39Q39 47 45 49Q57 54 58 64Z':
 'M5 64Q6 54 18 51L22 46L23 38Q15 26 18 17C19 7 37 4 45 12L49 11L47 16Q51 16 48 20L47 22L48 25L47 27L51 32Q53 34 48 34L49 37L47 38L48 39L47 41Q48 47 41 46L37 46L38 50Q47 52 54 64Z';
 let b=face?P(face,0,'currentColor'):'';
 if(woman){
 b+=(eld?circle(47,30,7):P('M29 12Q48 9 48 29Q49 43 54 44L51 44Q53 48 55 49Q43 51 35 43L25 44Q30 36 29 12',0,'currentColor'));
 b+=P('M16 23Q26 23 30 14Q32 24 44 26 M23 48Q24 51 36 54Q40 52 42 47',1.15,'none','var(--cameo)')+circle(36,33,1.35,'var(--cameo)');
 }else if(male){
 b+=P('M18 50L34 60L38 50M22 46L34 53L38 50',1.1,'none','var(--cameo)');
 if(eld)b+=P('M34 26h13M42 26q0 6 5 5',1,'none','var(--cameo)')+P('M47 36q-4 0-6 4q6-2 9-1',.7,'currentColor');
 }
 return '<span class="portrait '+(woman?'woman':'man')+'" aria-hidden="true">'+(face?'<svg viewBox="0 0 64 64">'+(b)+'</svg>':icon('user'))+'</span>'
}
function gardenArt(){
 let seed=942; const rand=()=>((seed=seed*16807%2147483647)/2147483647);
 function leaf(x,y,deg,len,w=1){
  let a=P('M0 2Q-22-21-19-49C-17-76-5-86 0-108C6-81 19-69 19-46Q21-18 0 2Z',1.13,'currentColor');
  let lines=P('M0 5Q-6-40 0-102',1.35);
  for(let j=0;j<20;j++){
    let q=j*4+8,h=18*Math.pow(Math.sin(Math.PI*(q+1)/99),.9);
    lines+=P('M-2 -'+q+' Q-'+h*.5+' -'+(q+2)+' -'+h+' -'+(q+12),.66)
       +P('M-2 -'+(q-3)+' Q'+h*.47+' -'+(q+1)+' '+h*.9+' -'+(q+9),.67)
  }
  return G('translate('+x+' '+y+') rotate('+deg+') scale('+len*w+' '+len+')',a+'<g stroke="none" color="#f4f4e9" opacity=".8">'+lines+'</g>',.46+rand()*.45)
 }
 let content='';
 function stem(x,y,j,sz,n){
  let b='',d='M0 0';let last=0;
  for(let k=1;k<=n;k++){let xx=Math.sin(k*.65)*13,yy=-k*33;
    d+=' L'+xx+' '+yy;
    b+=leaf(xx,yy,(k%2?1:-1)*(29+rand()*40),(.67+rand()*.49)*(1.12-.45*k/n),1.08+rand()*.36);
    if(k%3===0){b+=P('M'+xx+' '+yy+'q27-29 34-48',1.2)+circle(xx+34,yy-48,5)+circle(xx+32,yy-40,4)}
    last=xx;
  }
  b+=leaf(last,-n*33,3,.8);
  content+=G('translate('+x+' '+y+') rotate('+j+') scale('+sz+')',P(d,2.4)+b);
 }
 stem(5,445,8,1.07,10);stem(26,436,35,1.08,11);stem(-4,450,60,.93,10);stem(100,460,79,.78,9);stem(4,362,14,.8,6);
 return '<svg class="sprig leftSprig" viewBox="0 0 410 430">'+content+'</svg><svg class="sprig rightSprig" viewBox="0 0 410 430">'+G("translate(410 0) scale(-1 1)",content)+'</svg>'
}
