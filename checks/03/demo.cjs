const fs = require("fs")
const dom = {q:{add:()=>{}},r:{value:5},c:{checked:true}};
const document={getElementById:id=>dom[id]??(dom[id]={})}
function Option(){}
const script=fs.readFileSync(require('path').join(__dirname,'../../Field-experiment.html'),'utf8').split('<script>')[1].split('</script>')[0];
const check=`
 let count=0;
 for(let q of sizes)for(let r=2;r<=18;r++)for(let c of [false,true]){
  let {data}=decode(relation(q,r,c)),pth=sizes.find(t=>q%t===0);
  if((data[0]?.d??0)!==(pth<r?pth:0))throw Error([q,r,c,'p']);
  let size=data.find(x=>x.c<x.d-1)?.d??0;
  if(c&&size!==(q<r?q:0))throw Error([q,r,c,'q']);
  count++
 }
 `;
eval(script+'\n'+check+'; console.log(count,dom.answer.textContent);')
