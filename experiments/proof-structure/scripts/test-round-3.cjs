const fs=require('fs');
const html=fs.readFileSync(process.argv[2]||'.cache/round-3.html','utf8');
const data=html.split('<script id="data" type="application/json">')[1].split('</script>')[0];
const elements={data:{textContent:data},nav:{},app:{}};
const document={getElementById:id=>elements[id]};
const location={hash:'#proof-5-1-13-0',pathname:'/round3/',search:''};
const history={replaceState:(state,t,p)=>{location.hash='#'+p.split('#')[1]}};
const scrollTo=()=>{};
eval(html.split('<script>').at(-1).split('</script>')[0]+`
let checked=0;
function test(){
 draw(); checked++;
 let output=elements.app.innerHTML;
 if(!output||/NaN|undefined|%%DATA%%|%%JS%%|%%ZIP%%/.test(output)){
  let j=output.search(/NaN|undefined|%%DATA%%|%%JS%%|%%ZIP%%/);
  throw new Error('route '+hash()+' '+output.slice(Math.max(0,j-80),j+120))
 }
 for(let [,cmd] of (output+elements.nav.innerHTML).matchAll(/(?:onclick|onchange)="([^"]+)"/g))new Function(cmd);
 let cur=hash();applyRoute();if(hash()!==cur||elements.app.innerHTML!==output)throw new Error('deep link '+cur+' changed to '+hash());
}
if(tab!==1||q!==5||r!==1||selected.join('')!=='13')throw new Error(location.hash);
test();selected=[0,1,2,3];
for(q of I)for(r=1;r<=3;r++){
 tab=1;for(view=0;view<=4;view++)test();
 tab=2;for(blindTab=0;blindTab<=1;blindTab++)test();
 tab=3;for(historyChoice=0;historyChoice<=3;historyChoice++)test();
}
for(q of I)for(oldR=1;oldR<=2;oldR++){
 r=0;tab=1;selected=[0,1];for(view=0;view<=4;view++)test();
}
q=5;r=1;tab=0;view=0;
for(period of [0,1])for(scope of [0,1,2])test();
tab=4;test();
location.hash='#runs-5-2-3';applyRoute();test();
if(tab!==3||historyChoice!==3||r!==2||q!==5)throw new Error('detail url');
location.hash='#proof-5-h2-01-4';applyRoute();test();
if(r!==0||oldR!==2||view!==4)throw new Error('history url');
location.hash='#blind-7-2-1';applyRoute();test();
if(tab!==2||q!==7||r!==2||!blindTab)throw new Error('ranking url');
console.log(checked,'views, routes and inline handlers OK')
`);
