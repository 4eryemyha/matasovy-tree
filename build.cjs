const fs=require('node:fs'),path=require('node:path');
process.chdir(__dirname);
const read=n=>fs.readFileSync(n,'utf8');
const db=JSON.parse(read('page.json'));
const ids=new Set(db.people.map(p=>p.id));
if(ids.size!==db.people.length||!ids.has(db.start)||[...ids].some(id=>!/^[-a-zA-Z0-9_]{1,60}$/.test(id)))throw Error('Проверьте идентификаторы');
for(const f of db.fams)if([...f.parents,...f.children].some(id=>!ids.has(id)))throw Error('Связь с отсутствующей карточкой');
const data='const SEED='+JSON.stringify(db).replaceAll('<','\\u003c')+';\n';
fs.writeFileSync('dist/data.js',data);
let page=read('dist/index.html').replace('<link rel="stylesheet" href="style.css">',()=>'<style>'+read('dist/style.css')+'</style>');
for(const n of ['data','art','app'])page=page.replace('<script src="'+n+'.js"></script>',()=>'<script>\n'+read('dist/'+n+'.js')+'\n</script>');
fs.mkdirSync('public',{recursive:true});
fs.writeFileSync('public/index.html',page);
fs.mkdirSync('docs',{recursive:true});
fs.writeFileSync('docs/index.html',page);
if(process.argv.includes('--local')){
 // Full birth dates stay outside the repository and both public builds.
 const personal='../Локальные даты.json';
 if(fs.existsSync(personal)){
  const dates=JSON.parse(read(personal));
  for(const person of db.people){
   const date=dates[person.id];
   if(date&&/^\d{2}\.\d{2}\.\d{4}$/.test(date)&&date.slice(-4)===person.birth)person.birth=date;
  }
  if(!page.includes(data))throw Error('Не найдены данные дерева');
  page=page.replace(data,()=>'const SEED='+JSON.stringify(db).replaceAll('<','\\u003c')+';\n');
 }
 fs.writeFileSync('../Древо.html',page);
}
console.log(db.people.length+' карточек, '+db.fams.length+' семей');
