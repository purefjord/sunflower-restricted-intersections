function checkQuadratic(q){
  const add=(a,b)=>(a%3+b%3)%3+3*((Math.floor(a/3)+Math.floor(b/3))%3);
  const neg=a=>(3-a%3)%3+3*((3-Math.floor(a/3))%3);
  const mul=(a,b)=>{const x=a%3,y=a/3|0,z=b%3,w=b/3|0;return (x*z+2*y*w)%3+3*((x*w+y*z)%3)};
  const n=q**3, slots=2*q, ground=slots*q, words=Math.ceil(ground/32);
  const square=new Set(Array.from({length:q},(_,x)=>mul(x,x)));
  const eta=Array.from({length:q-1},(_,x)=>x+1).find(x=>!square.has(x));
  const N=n*slots, budget=Math.floor(3*q*n/5), perm=Array.from({length:N},(_,i)=>i);
  let seed=20;
  for(let i=N-1;i>0;i--){seed=(Math.imul(1664525,seed)+1013904223)>>>0;const j=seed%(i+1);[perm[i],perm[j]]=[perm[j],perm[i]]}
  const deleted=new Uint8Array(N);for(const i of perm.slice(0,budget))deleted[i]=1;
  const rows=Array.from({length:n},()=>new Uint32Array(words)),kept=rows.map(()=>new Uint32Array(words));
  const owners=Array.from({length:ground},()=>[]);
  for(let a=0;a<q;a++)for(let b=0;b<q;b++)for(let c=0;c<q;c++){
    const i=(a*q+b)*q+c,h=add(c,add(mul(a,a),neg(mul(eta,mul(b,b)))));
    for(let t=0;t<q;t++){
      const common=mul(a,mul(t,mul(t,t)));
      const z=[add(common,add(mul(b,t),c)),add(common,add(mul(mul(eta,b),t),h))];
      for(let k=0;k<2;k++){const slot=k*q+t,pt=slot*q+z[k],w=pt>>>5,bit=1<<(pt%32);rows[i][w]|=bit;owners[pt].push(i);if(!deleted[i*slots+slot])kept[i][w]|=bit}
    }
  }
  const singleton=new Uint16Array(n*n),survivingPair=new Uint16Array(n*n),sat=new Uint16Array(N);
  let four=0;
  for(let i=0;i<n;i++)for(let j=0;j<i;j++){
    const points=[];
    for(let w=0;w<words;w++){let bits=(rows[i][w]&rows[j][w])>>>0;while(bits){const low=bits&-bits;points.push(32*w+31-Math.clz32(low));bits=(bits^low)>>>0}}
    if(points.length>4)throw Error("cap");
    if(points.length===4){four++;for(const pt of points){const slot=Math.floor(pt/q);sat[i*slots+slot]++;sat[j*slots+slot]++}}
    if(points.length===1){const pt=points[0],w=pt>>>5,bit=1<<(pt&31);singleton[i*n+j]=singleton[j*n+i]=pt+1;
      if((kept[i][w]&kept[j][w]&bit)!==0)survivingPair[i*n+j]=survivingPair[j*n+i]=pt+1}
  }
  const hist=[0,0,0,0];let survivors=0;
  for(let pt=0;pt<ground;pt++){
    const os=owners[pt], slot=Math.floor(pt/q);
    for(let oi=0;oi<os.length;oi++)for(let oj=0;oj<oi;oj++){
      const i=os[oi],j=os[oj];if(singleton[i*n+j]!==pt+1)continue;
      for(let ok=0;ok<oj;ok++){
        const k=os[ok];if(singleton[i*n+k]!==pt+1||singleton[j*n+k]!==pt+1)continue;
        const s=3-deleted[i*slots+slot]-deleted[j*slots+slot]-deleted[k*slots+slot];hist[s]++;
        const a=survivingPair[i*n+j],b=survivingPair[i*n+k],c=survivingPair[j*n+k];
        if((a===b&&a===c)!==(s!==2))throw Error("deletion law");
        if(a===b&&a===c)survivors++;
      }
    }
  }
  const max=sat.reduce((a,b)=>Math.max(a,b),0),upper=(q-1)*(4*q-3)/6;
  if(max>upper||four!==q**4*(q-1)**2/6)throw Error("saturation");
  return {q,rows:n,deleted:budget,fourPairs:four,maximumPerEntry:max,bound:upper,countsByRetentions:hist,originalSingletons:hist.reduce((a,b)=>a+b,0),survivors};
}
console.log([3, 9].map(checkQuadratic));
