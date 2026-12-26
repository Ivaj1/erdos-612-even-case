// Optional cross-check of the offline page with Node 18+.
import {readFileSync} from 'node:fs';
import {runInNewContext} from 'node:vm';
import assert from 'node:assert/strict';
const data = new URL('../../../../out/odd-v26/',import.meta.url);
const read = f => readFileSync(new URL(f,data),'utf8');
const fields = {};
const document = {
  getElementById(id){
    if(!fields[id])fields[id]={value:({mode:'t',r:'278',v:'7'})[id]||'',addEventListener(){}};
    return fields[id];
  },
  querySelectorAll(){return [];}
};
const source=read('consulta.html').split('<script>')[1].split('</script>')[0];
const {lookup,show}=runInNewContext(source+'\n;({lookup,show})',{document},{timeout:5000});
for(const row of read('intervals.csv').trim().split('\n').slice(1)){
  const [t,lo,hi,off,len,value,s,level]=row.split(',');
  assert.equal(level,s==='kernel'||s==='Prism'||s==='Weave'||s==='Vary'||s==='Rim'||s==='Cross'||s==='Strip'||s==='Short'||s==='Credit7'||s==='Beam'||s==='Flex'||s==='Extra'||s==='Box'||s==='Ridge'||s==='Tile199'||s==='Tile202'||s==='Wide205'||s==='Gully'||s==='Sparse'||s==='Slab'||s==='Broad'||s==='Crest'||s==='Octagon'?'kernel':s==='unknown'?s:'external');
  for(let r=Number(lo);r<=Number(hi);++r){
    const result=lookup(BigInt(r),BigInt(t));
    assert.equal(result[0],value==='true'?true:null);
    assert.equal(result[1],s);
    assert.equal(result[2],BigInt(off)+BigInt(r)-BigInt(lo));
  }
}
for(const [r,t,val] of [[10,10,false],[10,11,true],[11,10,false],[11,11,true],[12,10,true],
 [2,10n**38n,true],[18,9,true],[6443719,9,true],[10n**29n,11,false]]){
  const [v,s,i]=lookup(BigInt(r),BigInt(t));
  assert.equal(v,val);assert.equal(s,'kernel-v10');assert.equal(i,null);
}
for(const [r,v,mode,text] of [
 ['207','5580','d','La cota se cumple'],['207','5581','d','Par no admisible'],['204','5499','d','La cota se cumple'],['204','5498','d','Par no admisible'],['193','4624','d','La cota se cumple'],['11432','8','t','La cota se cumple'],['11433','8','t','La cota se cumple'],
 ['1599','9','t','La cota se cumple'],['1600','9','t','La cota se cumple'],['2999','9','t','La cota se cumple'],['3000','9','t','La cota se cumple'],['99980','9','t','La cota se cumple'],['99981','9','t','La cota se cumple'],
 ['99981','2699478','d','La cota se cumple'],['99981','2699479','d','Par no admisible'],
 ['193','9','t','La cota se cumple'],['103276','9','t','La cota se cumple'],['133482','9','t','La cota se cumple'],['4991304','9','t','La cota se cumple'],['128','9','t','La cota se cumple'],['10','290','d','La cota es falsa'],['10','319','d','La cota se cumple'],
 ['278','5831','d','La cota se cumple'],['278','5832','d','Par no admisible'],
 ['2','','t','Par no admisible'],['2','-1','t','Par no admisible'],['1','7','t','Par no admisible']]){
  fields.r.value=r;fields.v.value=v;fields.mode.value=mode;show();
  assert.equal(fields.result.textContent,text);
}
for(const [r,t,token] of [[193,8,'kernel'],[1600,9,'kernel'],[3000,9,'kernel'],[1599,9,'kernel'],[550,9,'kernel'],[549,9,'kernel'],[475,9,'kernel'],[474,9,'kernel'],[456,9,'kernel'],[455,9,'externo'],[208,9,'externo'],[207,9,'kernel'],[206,9,'kernel'],[205,9,'kernel'],[204,9,'kernel'],[202,9,'kernel'],[201,9,'kernel'],[199,9,'kernel'],[198,9,'kernel'],[196,9,'kernel'],[195,9,'kernel'],[193,9,'kernel'],[192,9,'C11'],[42,9,'C11'],[41,9,'kernel'],[40,9,'kernel'],[38,9,'kernel'],[37,9,'kernel'],[32,9,'kernel'],[33,9,'kernel'],[32,6,'kernel'],[24,7,'kernel'],[33,7,'kernel'],[34,7,'kernel'],[114,8,'kernel'],[89,8,'kernel'],[88,8,'kernel'],[86,8,'kernel'],[85,8,'C11'],[32,8,'kernel'],[46,8,'C11'],[45,8,'kernel'],[44,8,'kernel'],[42,8,'kernel'],[41,8,'kernel'],[33,8,'kernel'],[115,8,'kernel']]){
  fields.r.value=String(r);fields.v.value=String(t);fields.mode.value='t';show();
  assert.ok(fields.why.textContent.includes(token));
}
console.log('Offline JS matches the CSV on all 6,906,875 positions. Degree and exception tests passed.');
const html=read('consulta.html');
const counts=new Map();
for (const row of read('intervals.csv').trim().split('\n').slice(1)){
  const [t,lo,hi,off,len,value,s,level]=row.split(',');
  if (!counts.has(t)) counts.set(t,{kernel:0,external:0});
  counts.get(t)[level]+=Number(len);
}
const printed=[...html.matchAll(/<tr><th>(\d+)<\/th><td>[^<]+<\/td><td>([\d.]+)<\/td><td>([\d.]+)<\/td><\/tr>/g)];
assert.equal(printed.length,counts.size);
let kernel=0,external=0;
for (const [,t,k,e] of printed){
  const a=counts.get(t);
  assert.equal(a.kernel,Number(k.replaceAll('.','')));
  assert.equal(a.external,Number(e.replaceAll('.','')));
  kernel+=a.kernel;
  external+=a.external;
  counts.delete(t);
}
assert.equal(counts.size,0);
assert.equal(kernel,6906436);
assert.equal(external,439);
assert.ok(html.includes('width:'+(100*kernel/(kernel+external)).toFixed(6)+'%'));
console.log('Static totals and chart match the CSV',kernel,external);
