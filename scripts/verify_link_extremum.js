function finite(v){
 const pairs=[],index=Array.from({length:v},()=>Array(v));for(let j=1;j<v;j++)for(let i=0;i<j;i++){index[i][j]=pairs.length;pairs.push([i,j]);}
 const all=(1<<(v+1))-1,byEdge=pairs.map(()=>[]);
 for(let k=2;k<v;k++)for(let j=1;j<k;j++)for(let i=0;i<j;i++){
 let allow=0;for(let a=0;a<=v;a++)if([i,j,k].filter(t=>t<a).length===2)allow|=1<<a;
 byEdge[index[j][k]].push([(1<<index[i][j])|(1<<index[i][k]),allow]);}
 const best=Array(v+1).fill(0);let graphs=0;
 function dfs(e,g,ok,num){if(!ok)return;if(e===pairs.length){graphs++;for(let a=0;a<=v;a++)if(ok>>a&1)best[a]=Math.max(best[a],num);return;}
 dfs(e+1,g,ok,num);for(const [m,s] of byEdge[e])if((g&m)===m)ok&=s;dfs(e+1,g|(1<<e),ok,num+1);}
 dfs(0,0,all,0);
 const expected=best.map((_,a)=>{const b=v-a;let max=0;for(let t=Math.ceil(b/2);t<=b;t++)max=Math.max(max,t*(b-t)+a*t);return Math.floor(a*a/4)+max});
 if(expected.some((x,i)=>best[i]!==x))throw Error("extremum");return {v,best,graphs};}
console.log([3,4,5,6,7].map(finite));
