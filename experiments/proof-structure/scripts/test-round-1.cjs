const fs = require('fs');
const html = fs.readFileSync('.cache/round-1.html','utf8');
const dataset = html.split('application/json">')[1].split('</script>')[0];
const elements={dataset:{textContent:dataset},nav:{},app:{},loc:{scrollIntoView(){}}};
const document={getElementById:id=>elements[id]};
const location={hash:'#calc'};
const scrollTo=()=>{};
eval(html.split('<script>').at(-1).split('</script>')[0] + `
let n=0;
function check(){
 draw(); n++;
 if(!elements.app.innerHTML || /NaN|undefined|%%DATA%%|%%ZIP%%/.test(elements.app.innerHTML))throw new Error('bad '+tab+' '+q+' '+round+' '+metric);
}
if(tab!==4||!elements.app.innerHTML.includes('calc 专栏'))throw new Error('default');
selected=G.slice();
for(q=1;q<=8;q++)for(round=1;round<=2;round++){
 for(view=0;view<=2;view++){tab=1;check()}
 for(reread of [false,true]){tab=2;check()}
 for(fullcalc of [false,true]){tab=4;check()}
}
q=2;round=2;tab=0;
for(period=0;period<3;period++)for(metric of Object.keys(keys))check();
tab=3;check();ctab(5,2);check();choosepair();check();
console.log('OK',n,'renders')
`);
