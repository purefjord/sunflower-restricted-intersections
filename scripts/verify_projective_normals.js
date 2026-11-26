function checkNormals(q){
  const d={3:1,9:2,27:3}[q], mod={3:[0],9:[1,0],27:[1,2,0]}[q];
  const field=Array.from({length:q},(_,x)=>x);
  const digits=field.map(x=>Array.from({length:d},(_,j)=>Math.floor(x/3**j)%3));
  const num=a=>a.slice(0,d).reduce((s,t,j)=>s+((t%3+3)%3)*3**j,0);
  const add=field.map(a=>field.map(b=>num(digits[a].map((u,i)=>u+digits[b][i]))));
  const mul=field.map(a=>field.map(b=>{
    const out=Array(2*d-1).fill(0);
    for(let i=0;i<d;i++)for(let j=0;j<d;j++)out[i+j]+=digits[a][i]*digits[b][j];
    for(let i=out.length-1;i>=d;i--)for(let j=0;j<d;j++)out[i-d+j]-=out[i]*mod[j];
    return num(out);
  }));
  const neg=field.map(x=>add[x].indexOf(0)), cube=field.map(x=>mul[mul[x][x]][x]);
  const inv=field.map(x=>mul[x].indexOf(1)), sq=new Set(field.map(x=>mul[x][x]));
  const eta=field.find(x=>x&&!sq.has(x)), div=(x,y)=>mul[x][inv[y]], sub=(x,y)=>add[x][neg[y]];
  const dot=(a,b)=>add[add[mul[a[0]][b[0]]][mul[a[1]][b[1]]]][mul[a[2]][b[2]]];
  const vec=field.map(t=>[cube[t],t,1]), ls=[[0,0,1]];
  for(const a of field){ls.push([0,1,a]);for(const b of field)ls.push([1,a,b])}
  const forms=[v=>v,([x,y,z])=>[add[x][z],y,z],([x,y,z])=>[x,y,add[x][z]],([x,y,z])=>[x,mul[eta][y],z]];
  const first=ls.map(l=>field.filter(t=>dot(l,vec[t])===0));
  const count=x=>{let k=0;while(x){x&=x-1;k++}return k};
  const profiles=[];
  for(const [i,T] of forms.entries()){
    const second=ls.map(l=>field.filter(t=>dot(l,T(vec[t]))===0));
    const rich=first.map((a,k)=>[a,second[k]]).filter(([a,b])=>a.length+b.length>=4);
    if(i===3&&!first.every((a,k)=>(a.length!==3||second[k].length===1)&&(second[k].length!==3||a.length===1)))throw Error("opposite sign");
    const result=[rich.length];
    if(q===9){
      const masks=rich.map(([a,b])=>a.reduce((s,t)=>s+(1<<t),0)+b.reduce((s,t)=>s+(1<<(t+q)),0));
      for(const budget of [5,7]){
        let best=masks.length;
        for(let lost=0;lost<1<<(2*q);lost++)if(count(lost)===budget)
          best=Math.min(best,masks.reduce((s,m)=>s+(count(m&~lost)>=4),0));
        result.push(best);
      }
    }
    profiles.push(result);
  }
  const trace=field.map(t=>{let a=0,z=t;for(let i=0;i<d;i++){a=add[a][z];z=cube[z]}return a});
  let columns=0;
  for(const alpha of field)for(const beta of field)if(alpha!==beta){
    const pt=[cube[alpha],beta,1], actual=new Set(),expected=new Set(),check=Array(q).fill(0);
    for(let j=0;j<ls.length;j++)if(first[j].length===3&&dot(ls[j],pt)===0){
      actual.add(first[j].join(","));
      if(first[j].every(t=>trace[t]===trace[first[j][0]]))for(const t of first[j])check[t]+=2;
    }
    const counts=new Map();
    for(let w=3;w<q;w++){
      const u=div(sub(alpha,beta),sub(cube[w],w)),t=add[alpha][mul[w][u]];
      const tri=[t,add[t][u],sub(t,u)].sort((a,b)=>a-b).join(",");
      expected.add(tri);counts.set(tri,(counts.get(tri)||0)+1);
      if(trace[u]===0)check[t]--;
    }
    if(actual.size!==(q-3)/6||actual.size!==expected.size||[...actual].some(x=>counts.get(x)!==6)||check.some(x=>x!==0))throw Error("cosets");
    columns++;
  }
  return {q,profiles,externalColumns:columns,traceCosets:3*columns};
}
console.log([9, 27].map(checkNormals));
