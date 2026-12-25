// The three steps of the extension by one point on a graphics card. Same method as Solver in
// extiende.cpp; bytes travel four to a word because the card has no byte vectors.
#define H 0x80808080u
#define L 0x7f7f7f7fu
#define WORDS 65536                          // pair costs of one problem: [a][option][b][option of b], bytes
inline uint adds(uint a,uint b){uint r=((a&L)+(b&L))^((a^b)&H),c=((a&b)|((a|b)&~r))&H;return r|((c<<1)-(c>>7));}
inline uint le(uint x,uint y){uint z=(y|H)-(x&L);return ((y&~x)|(~(y^x)&z))&H;}
inline uint mn4(uint x,uint y){uint m=le(x,y);m=(m<<1)-(m>>7);return (x&m)|(y&~m);}
inline uint hmin(const uint*v){uint m=v[0];for(int i=1;i<8;i++)m=mn4(m,v[i]);m=mn4(m,m>>16|m<<16);m=mn4(m,m>>8|m<<24);return m&255;}
inline uint maskle(const uint*v,uint lim){uint r=0,y=lim*0x01010101u;for(int i=0;i<8;i++)r|=(((le(v[i],y)>>7)*0x01020408u)>>24&15u)<<(4*i);return r;}
inline int triple(int a,int b,int d){return (d-1)*(d-2)*(d-3)/6+(b-1)*(b-2)/2+a-1;}
inline bool sign(__global const uint*k,int a,int b,int d){bool f=false;int t;            // orientation of a,b,d in the packed form
 if(a>b){t=a;a=b;b=t;f=!f;}if(b>d){t=b;b=d;d=t;f=!f;}if(a>b){t=a;a=b;b=t;f=!f;}
 if(!a)return !f;t=triple(a,b,d);return ((k[t>>5]>>(t&31)&1)!=0)!=f;}
// one item per problem and point: rotation, the 2(n-1) places of the new point around it, zero costs
__kernel void prepare(__global const uint*key,__global ushort*pos,__global ushort*op,__global int*un,int n){
 int p=get_global_id(0),a=get_global_id(1);uint all=((1u<<n)-1)&~(1u<<a),o[32];int k=0;
 for(int x=0;x<n;x++){uint m=0;if(x!=a)for(int y=0;y<n;y++)if(y!=a&&y!=x&&sign(key+p*22,a,x,y))m|=1u<<y;pos[(p*16+a)*16+x]=m;}
 for(int f=0;f<n;f++)if(f!=a){uint m=0,c[4];for(int x=0;x<n;x++)if(x!=a&&x!=f&&(pos[(p*16+a)*16+x]>>f&1))m|=1u<<x;
  uint z=all&~m&~(1u<<f);c[0]=m;c[1]=m|1u<<f;c[2]=z;c[3]=z|1u<<f;
  for(int i=0;i<4;i++){bool old=false;for(int j=0;j<k;j++)old|=o[j]==c[i];if(!old&&k<32)o[k++]=c[i];}}
 for(int i=0;i<32;i++){op[(p*16+a)*32+i]=i<k?o[i]:0;un[(p*16+a)*32+i]=0;}
 if(k!=2*(n-1))un[(p*16+a)*32]=1<<30;}
// one item per problem and pair of points a<b: cost of each pair of places, 255 = impossible
__kernel void pairs(__global const ushort*pos,__global const ushort*op,__global const int*cap,__global uint*W,__global int*un,int n){
 int p=get_global_id(0),q=get_global_id(1),a=0,b;if(cap[p]<0)return;b=q;while(b>=n-1-a){b-=n-1-a;a++;}b+=a+1;
 __global const ushort*pa=pos+(p*16+a)*16,*pb=pos+(p*16+b)*16,*oa=op+(p*16+a)*32,*ob=op+(p*16+b)*32;__global uint*w=W+(size_t)p*WORDS;
 uint X=((1u<<n)-1)&~(1u<<a)&~(1u<<b),P=pa[b],R=X&~P;int l=popcount(P),r=popcount(R),no=2*(n-1),lim=min(cap[p],254);
 int xs[16],ys[16];l=r=0;for(int i=0;i<n;i++){if(P>>i&1)xs[l++]=i;if(R>>i&1)ys[r++]=i;}
 ulong F=0,rep=0,blk=(1UL<<r)-1,ZB[32],OB[32];uint B[32],mb[8];
 for(int i=0;i<l;i++){uint t=pa[xs[i]]^pb[xs[i]];rep|=1UL<<(i*r);for(int j=0;j<r;j++)F|=(ulong)(t>>ys[j]&1)<<(i*r+j);}
 for(int o=0;o<no;o++){uint A=ob[o];ulong e=0,f=0;B[o]=A;for(int j=0;j<r;j++)e|=(ulong)(A>>ys[j]&1)<<j;for(int i=0;i<l;i++)f|=(ulong)(~A>>xs[i]&1)<<(i*r);
  e*=rep;f*=blk;ZB[o]=~(e|f)&F;OB[o]=(e^f)&F;}
 uint T[32][8];for(int i=0;i<8;i++)mb[i]=~0u;
 for(int i=0;i<no;i++){uint A=oa[i];ulong e=0,f=0;for(int j=0;j<r;j++)e|=(ulong)(~A>>ys[j]&1)<<j;for(int t=0;t<l;t++)f|=(ulong)(A>>xs[t]&1)<<(t*r);
  e*=rep;f*=blk;ulong za=~(e|f)&F,oo=(e^f)&F;bool ab=A>>b&1;uint K=ab?((~A&~P&X)|1u<<a):((A&P&X)|1u<<a),flip=ab?0:~0u;
  for(int g=0;g<8;g++){uint v=0;for(int j=0;j<4;j++){int o=4*g+j;uint c=255;if(o<no&&!((B[o]^flip)&K)){c=popcount((za&OB[o])|(oo&ZB[o]));if(c>lim)c=255;}v|=c<<(8*j);}T[i][g]=v;}
  uint m=hmin(T[i]);atomic_add(un+(p*16+a)*32+i,(int)m);uint mm=m*0x01010101u;
  for(int g=0;g<8;g++){uint v=T[i][g],x=le(~0u,v);x=(x<<1)-(x>>7);v=(v-(mm&~x));T[i][g]=v;mb[g]=mn4(mb[g],v);}}
 for(int j=0;j<no;j++)atomic_add(un+(p*16+b)*32+j,(int)(mb[j>>2]>>(8*(j&3))&255));
 for(int i=0;i<no;i++)for(int g=0;g<8;g++){uint v=T[i][g],x=le(~0u,v);x=(x<<1)-(x>>7);v-=mb[g]&~x;T[i][g]=v;w[(a*32+i)*128+b*8+g]=v;}
 for(int j=0;j<no;j++)for(int g=0;g<8;g++){uint v=0;for(int t=0;t<4;t++){int i=4*g+t;v|=(i<no?T[i][j>>2]>>(8*(j&3))&255:255u)<<(8*t);}w[(b*32+j)*128+a*8+g]=v;}}
// branch and bound; each item takes problems until its budget is spent
__kernel void search(__global const uint*W,__global const int*un,__global const ushort*op,__global const int*cap,__global uint*res,volatile __global int*next,
  __global ushort*sol,__global uint*who,int room,int np,int n,int maxn,int budget){
 uint acc[17][16][8];uint live[17],left[17];int bv[17],cost[17];ushort ch[16];int used=0;
 while(used<budget){int p=atomic_inc(next);if(p>=np)break;__global const uint*w=W+(size_t)p*WORDS;
  int d=0,nodes=0,found=0,cp=cap[p],no=2*(n-1);bool over=false,enter=true;cost[0]=0;left[0]=(1u<<n)-1;
  if(cp<0)d=-1;
  else for(int b=0;b<n;b++)for(int i=0;i<8;i++){uint v=0;for(int j=0;j<4;j++){int o=4*i+j;v|=(uint)(o<no?min(255,un[(p*16+b)*32+o]):255)<<(8*j);}acc[0][b][i]=v;}
  while(d>=0){
   if(enter){nodes++;live[d]=0;enter=false;if(nodes>maxn){over=true;break;}
    if(!left[d]){found++;int s=atomic_inc(next+1);if(s<room){who[s]=p;for(int b=0;b<n;b++)sol[s*16+b]=ch[b];}}
    else{uint m[16];int sum=cost[d];for(uint t=left[d];t;t&=t-1){int b=31-clz(t&-t);m[b]=hmin(acc[d][b]);sum+=m[b];}
     if(sum<=cp){int slack=cp-sum,best=99;uint lv=0;int v=0;for(uint t=left[d];t;t&=t-1){int b=31-clz(t&-t);uint q=maskle(acc[d][b],min((int)m[b]+slack,254));int k=popcount(q);if(k<best){best=k;v=b;lv=q;}}
      live[d]=lv;bv[d]=v;}}}
   if(!live[d]){d--;continue;}
   int o=31-clz(live[d]&-live[d]),v=bv[d];live[d]&=live[d]-1;uint rest=left[d]&~(1u<<v);ch[v]=op[(p*16+v)*32+o];__global const uint*row=w+(v*32+o)*128;
   for(uint t=rest;t;t&=t-1){int b=31-clz(t&-t);for(int i=0;i<8;i++)acc[d+1][b][i]=adds(acc[d][b][i],row[b*8+i]);}
   cost[d+1]=cost[d]+((acc[d][v][o>>2]>>(8*(o&3)))&255);left[d+1]=rest;d++;enter=true;}
  used+=nodes;res[2*p]=over?0xffffffffu:(uint)nodes;res[2*p+1]=found;}}
