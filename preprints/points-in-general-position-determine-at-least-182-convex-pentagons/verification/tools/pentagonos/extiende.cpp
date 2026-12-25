// Fast enumeration of abstract order types with few convex pentagons, one point at a time.
//
// Adding p to a configuration of n points: for each old point a, the signs (a,x,p) are one of the
// 2(n-1) gaps of the rotation around a. Two such choices are compatible or not, and each convex
// quadruple with exactly one edge that has p outside is a new pentagon; its edges meet in the two
// ends of either diagonal. So the number of new pentagons, doubled, is a sum over pairs of old
// points, and the extension is a binary constraint problem with pair costs, solved here by
// branch and bound. Every solution is checked in full before it is used.
//
// A child is kept only when the new point has the largest degree, which loses nothing: removing a
// point of largest degree leaves at most floor(T(n-5)/n) pentagons. Among tied points the one that
// leaves the smallest canonical form is chosen, so two parents never give the same child, and
// repeated children of one parent are dropped on the spot: every configuration appears once.
//
// extiende level N T n FILE           writes the configurations with n points needed for (N,T)
// extiende depth N T n FILE OUT [threads] [chunk] [i m] finishes from FILE depth first, in chunks, resumable
// extiende sample N T n FILE K        extends K random ones of FILE down to N and estimates cost
#include "comun.h"
#include <immintrin.h>
#include <random>
#include <string>
#include <atomic>
#include <functional>
#include <memory>
#include <mutex>
#include <thread>
typedef uint32_t u32;
static int capT[M+1];
static inline int hmin(__m256i v){__m128i a=_mm_min_epu8(_mm256_castsi256_si128(v),_mm256_extracti128_si256(v,1));
  a=_mm_min_epu8(a,_mm_srli_epi16(a,8));return _mm_cvtsi128_si32(_mm_minpos_epu16(_mm_and_si128(a,_mm_set1_epi16(255))))&255;}
// Convex quadruples of the parent with their oriented hull edges: a child's degrees are those of
// the parent plus one for each quadruple with exactly one edge that has the new point outside.
struct Quads{int k=0;uint8_t v[3060][4],e[3060][4][2];
  void load(const Conf&c){k=0;int n=c.n;for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int d=b+1;d<n;d++)for(int f=d+1;f<n;f++){int q[4]={a,b,d,f},g[4][2];
    if(!quad(c,q,g))continue;for(int i=0;i<4;i++){v[k][i]=q[i];e[k][i][0]=g[i][0];e[k][i][1]=g[i][1];}k++;}}
  void add(const array<u32,M>&o,int n,int*dg)const{dg[n]=0;for(int i=0;i<k;i++){const auto&g=e[i];
    int in=(o[g[0][0]]>>g[0][1]&1)+(o[g[1][0]]>>g[1][1]&1)+(o[g[2][0]]>>g[2][1]&1)+(o[g[3][0]]>>g[3][1]&1);
    if(in==3){dg[v[i][0]]++;dg[v[i][1]]++;dg[v[i][2]]++;dg[v[i][3]]++;dg[n]++;}}}
};
struct Solver{
  Quads Q;                                                    // one per level: the recursion goes back to it
  int n,cap2;const Conf*c;int no[M];u32 op[M][32];            // op[a][o]: bit x = sign(a,x,p)>0
  alignas(32) uint8_t w[M][32][M][32];                        // pair costs, 255 = impossible
  alignas(32) uint8_t un[M][32];int ch[M];long long nodes;vector<array<u32,M>> out;
  void options(int a){int k=0;auto add=[&](u32 m){for(int i=0;i<k;i++)if(op[a][i]==m)return;op[a][k++]=m;};
    u32 all=((1u<<n)-1)&~(1u<<a);
    for(int f=0;f<n;f++)if(f!=a){u32 m=0;for(int x=0;x<n;x++)if(x!=a&&x!=f&&c->s[a][x][f]>0)m|=1u<<x;
      u32 z=all&~m&~(1u<<f);add(m);add(m|1u<<f);add(z);add(z|1u<<f);}
    no[a]=k;if(k!=2*(n-1)){fprintf(stderr,"bad rotation\n");exit(3);}}
  bool setup(const Conf&C,int cap){c=&C;n=C.n;cap2=2*cap;out.clear();
    for(int a=0;a<n;a++)options(a);
    int u[M][32]={{0}};u32 pos[M][M]={{0}};   // pos[a][x]: bit y = sign(a,x,y)>0
    for(int a=0;a<n;a++)for(int x=0;x<n;x++)if(x!=a)for(int y=0;y<n;y++)if(y!=a&&y!=x&&C.s[a][x][y]>0)pos[a][x]|=1u<<y;
    // The options j of b sit in eight vectors of four words: vector j&7, lane j>>3. The eight results,
    // one byte each, are then joined by shifts into one row of 32 bytes in the order of j.
    const __m256i lo4=_mm256_set1_epi8(15),ff=_mm256_set1_epi8(-1),low=_mm256_set1_epi64x(255),
      tab=_mm256_setr_epi8(0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4);
    __m256i pad[M],lim=_mm256_set1_epi8((char)min(cap2,254));
    for(int b=0;b<n;b++){alignas(32) uint8_t t[32];for(int o=0;o<32;o++)t[o]=o<no[b]?0:255;pad[b]=_mm256_load_si256((__m256i*)t);}
    for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){
      u32 X=((1u<<n)-1)&~(1u<<a)&~(1u<<b),P=pos[a][b],R=X&~P;int l=__builtin_popcount(P),r=__builtin_popcount(R);
      // convex quadruples with diagonal ends a and b: x left of ab, y right of it, bit i*r+j
      uint64_t F=0,rep=0;if(l&&r){int i=0;for(u32 t=P;t;t&=t-1,i++){int x=__builtin_ctz(t);F|=(uint64_t)_pext_u32(pos[a][x]^pos[b][x],R)<<(i*r);rep|=1ull<<(i*r);}}
      uint64_t blk=(1ull<<r)-1,ZA[32],OA[32];alignas(32) uint64_t ZB[32],OB[32],BB[32];memset(ZB,0,sizeof ZB);memset(OB,0,sizeof OB);memset(BB,0,sizeof BB);
      auto onR=[&](u32 A){return (uint64_t)_pext_u32(A,R)*rep;};auto onL=[&](u32 A){return _pdep_u64(_pext_u32(A,P),rep)*blk;};
      for(int o=0;o<no[a];o++){uint64_t e=onR(~op[a][o]),f=onL(op[a][o]);ZA[o]=~(e|f)&F;OA[o]=(e^f)&F;}
      for(int o=0;o<no[b];o++){uint64_t e=onR(op[b][o]),f=onL(~op[b][o]);int q=(o&7)*4+(o>>3);ZB[q]=~(e|f)&F;OB[q]=(e^f)&F;BB[q]=op[b][o];}
      alignas(32) uint8_t T[32][32];__m256i mb=ff;
      for(int i=0;i<no[a];i++){u32 A=op[a][i];bool ab=A>>b&1;
        __m256i K=_mm256_set1_epi64x(ab?((~A&~P&X)|1u<<a):((A&P&X)|1u<<a)),flip=_mm256_set1_epi64x(ab?0:-1),za=_mm256_set1_epi64x(ZA[i]),oa=_mm256_set1_epi64x(OA[i]),row=_mm256_setzero_si256();
        for(int g=7;g>=0;g--){__m256i B=_mm256_load_si256((__m256i*)(BB+4*g)),
            x=_mm256_or_si256(_mm256_and_si256(za,_mm256_load_si256((__m256i*)(OB+4*g))),_mm256_and_si256(oa,_mm256_load_si256((__m256i*)(ZB+4*g)))),
            c4=_mm256_add_epi8(_mm256_shuffle_epi8(tab,_mm256_and_si256(x,lo4)),_mm256_shuffle_epi8(tab,_mm256_and_si256(_mm256_srli_epi16(x,4),lo4))),
            cnt=_mm256_sad_epu8(c4,_mm256_setzero_si256()),
            fine=_mm256_cmpeq_epi64(_mm256_and_si256(_mm256_xor_si256(B,flip),K),_mm256_setzero_si256());
          row=_mm256_or_si256(_mm256_slli_epi64(row,8),_mm256_or_si256(cnt,_mm256_andnot_si256(fine,low)));}
        row=_mm256_or_si256(row,pad[b]);row=_mm256_or_si256(row,_mm256_andnot_si256(_mm256_cmpeq_epi8(_mm256_min_epu8(row,lim),row),ff));
        int m=hmin(row);u[a][i]=min(255,u[a][i]+m);
        row=_mm256_or_si256(_mm256_sub_epi8(row,_mm256_set1_epi8((char)m)),_mm256_cmpeq_epi8(row,ff));
        _mm256_store_si256((__m256i*)T[i],row);mb=_mm256_min_epu8(mb,row);}
      alignas(32) uint8_t mm[32];_mm256_store_si256((__m256i*)mm,mb);for(int j=0;j<no[b];j++)u[b][j]=min(255,u[b][j]+mm[j]);
      for(int i=0;i<no[a];i++){__m256i row=_mm256_load_si256((__m256i*)T[i]);row=_mm256_or_si256(_mm256_sub_epi8(row,mb),_mm256_cmpeq_epi8(row,ff));_mm256_store_si256((__m256i*)w[a][i][b],row);}
      for(int j=0;j<no[b];j++){uint8_t*t=w[b][j][a];for(int i=0;i<no[a];i++)t[i]=w[a][i][b][j];for(int i=no[a];i<32;i++)t[i]=255;}}
    for(int a=0;a<n;a++)for(int o=0;o<32;o++)un[a][o]=o<no[a]?u[a][o]:255;
    return true;}
  void rec(u32 left,const uint8_t (*acc)[32],int cost){nodes++; // acc: cost of each choice so far
    if(!left){array<u32,M> r;for(int a=0;a<n;a++)r[a]=op[a][ch[a]];out.push_back(r);return;}
    int mn[M],sum=cost;for(u32 t=left;t;t&=t-1){int b=__builtin_ctz(t);mn[b]=hmin(_mm256_load_si256((const __m256i*)acc[b]));sum+=mn[b];}
    if(sum>cap2)return;int slack=cap2-sum,best=99,bv=-1;u32 live=0;
    for(u32 t=left;t;t&=t-1){int b=__builtin_ctz(t);int lim=mn[b]+slack;if(lim>254)lim=254;__m256i v=_mm256_load_si256((const __m256i*)acc[b]);
      u32 m=_mm256_movemask_epi8(_mm256_cmpeq_epi8(_mm256_min_epu8(v,_mm256_set1_epi8((char)lim)),v));int k=__builtin_popcount(m);if(k<best){best=k;bv=b;live=m;}}
    if(!best)return;u32 rest=left&~(1u<<bv);alignas(32) uint8_t nx[M][32];
    for(;live;live&=live-1){int o=__builtin_ctz(live);ch[bv]=o;
      for(u32 t=rest;t;t&=t-1){int b=__builtin_ctz(t);_mm256_store_si256((__m256i*)nx[b],_mm256_adds_epu8(_mm256_load_si256((const __m256i*)acc[b]),_mm256_load_si256((const __m256i*)w[bv][o][b])));}
      rec(rest,nx,cost+acc[bv][o]);}}
  void solve(const Conf&C,int cap){if(cap<0){out.clear();return;}setup(C,cap);rec((1u<<n)-1,un,0);}
};
static bool valid(const Conf&d,int*ord){int h=0;while(h<d.n&&!onhull(d,h,ord))h++;if(h==d.n)return false; // full axiom check
  int n=d.n;auto S=[&](int a,int b,int e){return d.s[ord[a]][ord[b]][ord[e]];};
  for(int b=1;b<n;b++)for(int e=b+1;e<n;e++)if(S(0,b,e)<0)return false;
  for(int a=1;a<n;a++)for(int b=a+1;b<n;b++)for(int e=b+1;e<n;e++)for(int f=e+1;f<n;f++){int v[4]={S(a,b,e),S(a,b,f),S(a,e,f),S(b,e,f)};if((v[0]!=v[1])+(v[1]!=v[2])+(v[2]!=v[3])>1)return false;}
  return true;}
static Conf without(const Conf&d,int q){Conf r;r.n=d.n-1;memset(r.s,0,sizeof r.s);auto g=[&](int i){return i<q?i:i+1;};
  for(int a=0;a<r.n;a++)for(int b=0;b<r.n;b++)for(int e=0;e<r.n;e++)r.s[a][b][e]=d.s[g(a)][g(b)][g(e)];return r;}
// Can a configuration of n points, tot pentagons and largest degree d still reach N points within
// the goal? Each added point has the largest degree at that moment, so the degrees added never go
// down, and the largest degree is at least the mean one.
static int goalN,goalT;
static bool feasible(int n,int tot,int d){for(;n<goalN;n++){if(n>4)d=max(d,(5*tot+n-5)/(n-4));tot+=d;}return tot<=goalT;}
struct Stat{long long nodes=0,raw=0,bad=0,kept=0,wrong=0;double w=0;};
// checks the solutions of c0 one by one and calls f(child, total, key) for the kept ones
template<class V,class F> static void accept(Quads&Q,const Conf&c0,const Key&key,const int*deg,int tot,int cap,const V&res,Stat&st,F f){int n=c0.n;vector<Key> seen;if(!res.empty())Q.load(c0);
  for(auto&o:res){st.raw++;int dg[M];memcpy(dg,deg,sizeof(int)*n);Q.add(o,n,dg);bool mx=true;for(int i=0;i<n;i++)if(dg[i]>dg[n])mx=false;if(!mx)continue;Conf d=c0;d.n=n+1;for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)setall(d,a,b,n,(o[a]>>b&1)?1:-1);
    int ord[M];if(!valid(d,ord)){st.bad++;continue;}
    int s=0;for(int i=0;i<=n;i++)s+=dg[i];s/=5;
    if(s!=tot+dg[n]||s>tot+cap){st.wrong++;fprintf(stderr,"cost mismatch\n");exit(4);}
    bool first=true;for(int i=0;i<n&&first;i++)if(dg[i]==dg[n]&&canon(without(d,i))<key)first=false;
    if(!first)continue;Key k=canon(d);bool rep=false;for(auto&z:seen)if(z==k)rep=true;if(rep)continue;seen.push_back(k);
    int full[M];degrees(d,full);if(memcmp(full,dg,sizeof(int)*(n+1))){fprintf(stderr,"degree mismatch\n");exit(5);} // every kept child is recounted from scratch
    st.kept++;f(d,s,k);}}
// calls f(child, total) for every kept child of c0; key = canonical form of c0
template<class F> static void children(Solver&S,const Conf&c0,const Key&key,Stat&st,F f){int n=c0.n,deg[M];degrees(c0,deg);int tot=0;for(int i=0;i<n;i++)tot+=deg[i];tot/=5;
  int lo=*max_element(deg,deg+n),cap=-1;for(int d=lo;d<=capT[n+1]-tot&&feasible(n+1,tot+d,d);d++)cap=d;if(cap<0)return;
  S.nodes=0;S.solve(c0,cap);st.nodes+=S.nodes;vector<array<u32,M>> res;res.swap(S.out);accept(S.Q,c0,key,deg,tot,cap,res,st,f);}static vector<Key> load(const char*f){FILE*h=fopen(f,"rb");if(!h){perror(f);exit(2);}vector<Key> v;Key k;while(fread(&k,sizeof k,1,h)==1)v.push_back(k);fclose(h);return v;}
int main(int argc,char**argv){string mode=argv[1];int N=atoi(argv[2]),T=atoi(argv[3]),n0=atoi(argv[4]);initri();goalN=N;goalT=T;
  capT[N]=T;for(int n=N;n>5;n--)capT[n-1]=capT[n]*(n-5)/n;capT[4]=capT[3]=0;
  if(mode=="level"){vector<Key> cur;int n=3;Key z;z.fill(0);cur.push_back(z);
    if(argc>7){n=atoi(argv[6]);cur=load(argv[7]);}
    for(;n<n0;n++){double t0=omp_get_wtime();Stat g;vector<Key> nx;map<int,long long> hist;
      #pragma omp parallel
      {Solver*S=new Solver;Stat st;vector<Key> my;map<int,long long> hh;
       #pragma omp for schedule(dynamic,16)
       for(size_t i=0;i<cur.size();i++){Conf c;unpack(cur[i],n,c);children(*S,c,cur[i],st,[&](const Conf&,int,const Key&k){my.push_back(k);});}
       #pragma omp critical
       {nx.insert(nx.end(),my.begin(),my.end());g.nodes+=st.nodes;g.raw+=st.raw;g.bad+=st.bad;}
       delete S;}
      size_t before=nx.size();sort(nx.begin(),nx.end());nx.erase(unique(nx.begin(),nx.end()),nx.end());
      if(nx.size()<3000000)for(auto&k:nx){Conf c;unpack(k,n+1,c);int d[M],s=0;degrees(c,d);for(int i=0;i<=n;i++)s+=d[i];hist[s/5]++;}
      printf("n=%d cap=%d configs=%zu (repeated %zu) raw=%lld bad=%lld nodes=%lld %.1fs |",n+1,capT[n+1],nx.size(),before-nx.size(),g.raw,g.bad,g.nodes,omp_get_wtime()-t0);
      for(auto&x:hist)printf(" %d:%lld",x.first,x.second);puts("");fflush(stdout);cur.swap(nx);if(cur.empty()){puts("EMPTY: bound proved");break;}}
    FILE*h=fopen(argv[5],"wb");for(auto&k:cur)fwrite(&k,sizeof k,1,h);fclose(h);return 0;}
  if(mode=="sample"){vector<Key> cur=load(argv[5]);size_t K=atoll(argv[6]);mt19937_64 rng(argc>7?atoi(argv[7]):7);double est=cur.size();shuffle(cur.begin(),cur.end(),rng);if(cur.size()>K)cur.resize(K);
    for(int n=n0;n<N;n++){double t0=omp_get_wtime();Stat g;vector<Key> nx;double cpu=0;
      #pragma omp parallel
      {Solver*S=new Solver;Stat st;vector<Key> my;double t1=omp_get_wtime();
       #pragma omp for schedule(dynamic,4) nowait
       for(size_t i=0;i<cur.size();i++){Conf c;unpack(cur[i],n,c);children(*S,c,cur[i],st,[&](const Conf&,int,const Key&k){my.push_back(k);});}
       t1=omp_get_wtime()-t1;
       #pragma omp critical
       {nx.insert(nx.end(),my.begin(),my.end());g.nodes+=st.nodes;g.raw+=st.raw;g.bad+=st.bad;cpu+=t1;}
       delete S;}
      printf("n=%d cap=%d parents=%.3g sampled=%zu children=%zu raw=%lld bad=%lld nodes/parent=%.0f ms/parent=%.2f full=%.2f thread-hours\n",n+1,capT[n+1],est,cur.size(),nx.size(),g.raw,g.bad,(double)g.nodes/cur.size(),cpu*1e3/cur.size(),est*cpu/cur.size()/3600);fflush(stdout);
      est*=(double)nx.size()/cur.size();if(nx.empty())break;size_t want=K;cur.clear();if(nx.size()<=want)cur=nx;else{shuffle(nx.begin(),nx.end(),rng);nx.resize(want);cur=nx;}}
    return 0;}
  // depth: chunks of the file, one line per finished chunk in OUT; a restart skips them
  vector<Key> cur=load(argv[5]);size_t C=argc>8?atoll(argv[8]):2000,nc=(cur.size()+C-1)/C,pi=argc>10?atoll(argv[9]):0,pm=argc>10?atoll(argv[10]):1;int nt=argc>7?atoi(argv[7]):(int)thread::hardware_concurrency();vector<char> done(nc,0);
  auto finished=[&]{size_t t=0;if(FILE*h=fopen(argv[6],"r")){char l[1024];size_t k,sz;while(fgets(l,sizeof l,h))if(sscanf(l,"chunk %zu %zu",&k,&sz)==2&&strstr(l," .\n")&&k<nc)done[k]=1;fclose(h);}for(size_t k=pi;k<nc;k+=pm)t+=done[k];return t;};
  size_t mine=0;for(size_t k=pi;k<nc;k+=pm)mine++;
  size_t before=finished();vector<size_t> todo;for(size_t k=pi;k<nc;k+=pm)if(!done[k])todo.push_back(k);
  FILE*o=fopen(argv[6],"a");if(!o){perror(argv[6]);return 2;}
  atomic<size_t> next(0);mutex mu;size_t fin=0;long long found=0;double t0=omp_get_wtime();
  printf("N=%d T=%d: %zu configurations with %d points, %zu chunks (%zu in this part), %zu to do, %d threads\n",N,T,cur.size(),n0,nc,mine,todo.size(),nt);fflush(stdout);
  auto work=[&]{vector<unique_ptr<Solver>> S;for(int i=0;i<=N;i++)S.emplace_back(new Solver);
    for(size_t q;(q=next++)<todo.size();){size_t k=todo[q],a=k*C,b=min(cur.size(),a+C);long long cnt[M]={0};Stat st;
      function<void(const Conf&,const Key&)> go=[&](const Conf&c,const Key&key){children(*S[c.n],c,key,st,[&](const Conf&d,int s,const Key&kk){cnt[d.n]++;
        if(d.n<N){Conf e;unpack(kk,d.n,e);go(e,kk);}
        else{lock_guard<mutex> g(mu);found++;fprintf(o,"FOUND %d %d ",d.n,s);for(auto x:kk)fprintf(o,"%016llx",(unsigned long long)x);fputs("\n",o);fflush(o);}});};
      for(size_t i=a;i<b;i++){Conf c;unpack(cur[i],n0,c);go(c,cur[i]);}
      lock_guard<mutex> g(mu);
      fprintf(o,"chunk %zu %zu nodes %lld raw %lld bad %lld counts",k,b-a,st.nodes,st.raw,st.bad);for(int i=n0+1;i<=N;i++)fprintf(o," %lld",cnt[i]);fputs(" .\n",o);fflush(o);
      fin++;double e=omp_get_wtime()-t0;printf("avance %zu/%zu found %lld, %.2f h left\n",before+fin,mine,found,e/3600*(todo.size()-fin)/fin);fflush(stdout);}};
  vector<thread> th;for(int i=0;i<nt;i++)th.emplace_back(work);for(auto&t:th)t.join();
  fclose(o);if(finished()!=mine){puts("INCOMPLETE");return 1;}puts("DONE");}
