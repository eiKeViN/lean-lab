const fs=require('fs');
const html=fs.readFileSync(process.argv[2]||'.cache/round-2.html','utf8');
const data=html.split('<script id="data" type="application/json">')[1].split('</script>')[0];
const elements={data:{textContent:data},nav:{},app:{}};
const document={getElementById:id=>elements[id]};
const location={hash:'#proof-5-2-135-0',pathname:'/round2/',search:''};
const history={replaceState:(state,t,p)=>{location.hash='#'+p.split('#')[1]}};
const scrollTo=()=>{};
eval(html.split('<script>').at(-1).split('</script>')[0]+`
let checked=0;
function test(){
 draw(); checked++;
 let output=elements.app.innerHTML;
 if(!output||/NaN|undefined|%%DATA%%|%%JS%%|%%ZIP%%/.test(output)){
  let j=output.search(/NaN|undefined|%%DATA%%|%%JS%%|%%ZIP%%/);
  throw new Error('route '+hash()+' '+metric+' '+output.slice(Math.max(0,j-80),j+120))
 }
 for(let [,cmd] of output.matchAll(/(?:onclick|onchange)="([^"]+)"/g))new Function(cmd);
}
if(tab!==1||q!==5||r!==2||selected.join('')!=='135')throw new Error(location.hash);
test();selected=[0,1,2,3,4,5,6];
for(q=1;q<=8;q++)for(r=1;r<=2;r++){
 tab=1;for(view=0;view<=3;view++)test();
 tab=2;for(historyChoice=0;historyChoice<=5;historyChoice++)test();
 tab=3;for(blindTab=0;blindTab<=2;blindTab++)for(flow=0;flow<3;flow++)test();
}
q=2;r=1;tab=0;view=0;
for(filter of [0,1,2])for(common of [true,false])for(metric of Object.keys(keys))test();
tab=4;test();
location.hash='#stages-5-2-3-0';applyRoute();test();
if(tab!==2||historyChoice!==3||r!==2||q!==5)throw new Error('detail url');
console.log(checked,'views and inline handlers OK')
`);
