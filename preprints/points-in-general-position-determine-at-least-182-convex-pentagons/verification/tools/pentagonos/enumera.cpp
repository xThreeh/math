// Enumerates abstract order types (rank 3 uniform acyclic oriented matroids) with few convex
// pentagons, one point at a time. A configuration is a hull point 0 plus the other points sorted
// around it, so that sign(0,b,c)=+ for b<c and the rest is a signotope (monotone on 4-tuples).
// With POP=K only K configurations per level are extended, chosen at random with the weights that
// make the printed sizes unbiased estimates: that is how the cost of a level is measured beforehand.
// Usage: enumera N T [threads] [nofilter]   keeps every configuration needed to decide mu5(N) <= T.
#include "comun.h"
struct Ext{ // extension of one configuration by p, inserted at position j around point 0
  Conf c;int n,cap;int np;int pa[160],pb[160],id[M][M];
  struct Q{uint8_t e[4];uint8_t want;};       // edge e[i]=pair a<b, inside sign in bit i
  vector<Q> qs[160];
  struct Tr{uint8_t x,y;uint8_t pos;int8_t old;}; 
  vector<Tr> tr[160]; int8_t y[160]; int j; int kill[M],nk; long long nodes; vector<array<int8_t,160>> out;
  void prep(){np=0;for(int b=1;b<n;b++)for(int a=0;a<b;a++){id[a][b]=np;pa[np]=a;pb[np]=b;np++;}
    for(int i=0;i<np;i++)qs[i].clear();
    for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int d=b+1;d<n;d++)for(int f=d+1;f<n;f++){int q[4]={a,b,d,f},e[4][2];if(!quad(c,q,e))continue;Q z;z.want=0;int mx=0;
      for(int i=0;i<4;i++){int u=e[i][0],v=e[i][1];if(u<v){z.e[i]=id[u][v];z.want|=1<<i;}else z.e[i]=id[v][u];mx=max<int>(mx,z.e[i]);}qs[mx].push_back(z);}}
  // y[id(a,b)] = sign(a,b,p), a<b old labels
  bool mono(int a,int b,int d){ // old a<b<d; checks the 4-tuple with p, unknown = 0
    int v[4];int S=c.s[a][b][d];int ab=y[id[a][b]],ad=y[id[a][d]],bd=y[id[b][d]];
    // sorted 4-tuple w1<w2<w3<w4, signs of 123,124,134,234; p at rank by position j (p after labels <j)
    if(d<j){v[0]=S;v[1]=ab;v[2]=ad;v[3]=bd;}
    else if(b<j){v[0]=ab;v[1]=S;v[2]=-ad;v[3]=-bd;}
    else if(a<j){v[0]=-ab;v[1]=-ad;v[2]=S;v[3]=bd;}
    else {v[0]=ab;v[1]=ad;v[2]=bd;v[3]=S;}
    int last=0,ch=0;for(int i=0;i<4;i++)if(v[i]){if(last&&v[i]!=last)ch++;last=v[i];}
    return ch<=1;}
  // old hull point g stays on the hull iff the points seen from it fit in a half plane
  bool stays(int g){for(int f=0;f<n;f++)if(f!=g){bool ok=true;for(int x=0;x<n&&ok;x++)if(x!=g&&x!=f&&c.s[g][f][x]<0)ok=false;
      if(ok&&sg(g,f)>0)return true;}
    bool all=true;for(int f=0;f<n&&all;f++)if(f!=g&&sg(g,f)>0)all=false;return all;}
  int sg(int a,int b){return a<b?y[id[a][b]]:-y[id[b][a]];}
  void rec(int i,int cnt){nodes++;
    if(i==np)for(int g=0;g<nk;g++)if(stays(kill[g]))return;
    if(i==np){array<int8_t,160> o;memcpy(o.data(),y,160);out.push_back(o);return;}
    int a=pa[i],b=pb[i];
    for(int v=-1;v<=1;v+=2){ if(a==0&&v!=(b<j?1:-1))continue;
      y[i]=v;bool ok=true;
      if(a>0)for(int x=1;x<b&&ok;x++)if(x!=a)ok=x<a?mono(x,a,b):mono(a,x,b);
      if(ok){int k=cnt;for(auto&z:qs[i]){int o=0;for(int t=0;t<4;t++)o+=(y[z.e[t]]>0)!=((z.want>>t)&1);k+=o==1;}
        if(k<=cap)rec(i+1,k);}
      y[i]=0;}}
};
int main(int argc,char**argv){int N=atoi(argv[1]),T=atoi(argv[2]);if(argc>3)omp_set_num_threads(atoi(argv[3]));bool filt=!(argc>4);
  initri();
  int cap[M+1];cap[N]=T;for(int n=N;n>5;n--)cap[n-1]=filt?cap[n]*(n-5)/n:1<<20;if(!filt)cap[N]=1<<20;cap[4]=0;cap[3]=0;
  vector<Key> cur;Key z;z.fill(0);cur.push_back(z);size_t pop=getenv("POP")?atoll(getenv("POP")):0;double est=1;mt19937_64 rng(getenv("SEED")?atoi(getenv("SEED")):1);
  int stop=getenv("STOP")?atoi(getenv("STOP")):N; // one triangle
  for(int n=3;n<stop;n++){const int SH=256;vector<unordered_set<Key,H>> sh(SH);vector<mutex> mu(SH);long long nodes=0,raw=0;double t0=omp_get_wtime();
    int mn=1<<30;vector<pair<Key,int>> bag;bool smp=pop&&cur.size()>pop;
    if(smp){shuffle(cur.begin(),cur.end(),rng);est*=1;cur.resize(pop);}
    double scale=est/cur.size();long long hist[512]={0};
    #pragma omp parallel reduction(+:nodes,raw)
    {Ext*E=new Ext;
     #pragma omp for schedule(dynamic,8)
     for(size_t ii=0;ii<cur.size();ii++){Conf c0;unpack(cur[ii],n,c0);int deg[M];degrees(c0,deg);int tot=0;for(int i=0;i<n;i++)tot+=deg[i];tot/=5;
      if(tot>cap[n+1])continue;
      int ord[M],prev[M],np0=0;for(int h=0;h<n;h++)if(onhull(c0,h,ord)){prev[np0++]=h;
       // an extension is taken only at the first old hull point that stays on the hull
       E->nk=0;for(int g=0;g<np0-1;g++)for(int a=0;a<n;a++)if(ord[a]==prev[g])E->kill[E->nk++]=a;
       Conf&c=E->c;c.n=n;memset(c.s,0,sizeof c.s);for(int a=0;a<n;a++)for(int b=0;b<n;b++)for(int d=0;d<n;d++)c.s[a][b][d]=c0.s[ord[a]][ord[b]][ord[d]];
       E->n=n;E->cap=cap[n+1]-tot;memset(E->y,0,sizeof E->y);E->nodes=0;E->prep();
       for(int j=1;j<=n;j++){E->j=j;E->out.clear();E->rec(0,0);
        for(auto&o:E->out){raw++;Conf d=c;d.n=n+1;for(int i=0;i<E->np;i++)setall(d,E->pa[i],E->pb[i],n,o[i]);
          if(filt){int dg[M];degrees(d,dg);bool mx=true;for(int i=0;i<n;i++)if(dg[i]>dg[n])mx=false;if(!mx)continue;}
          if(pop&&(smp||est>pop)){int dg[M];degrees(d,dg);int tie=0;for(int i=0;i<=n;i++)tie+=dg[i]==dg[n];int ord2[M],h2=0;while(!onhull(d,h2,ord2))h2++;
            Key k=pack(d,ord2,1);lock_guard<mutex> g(mu[0]);bag.push_back({k,tie});continue;}
          Key k=canon(d);int s=H()(k)>>56;lock_guard<mutex> g(mu[s]);sh[s].insert(k);}}
       nodes+=E->nodes;}}
     delete E;}
    vector<Key> nx;for(auto&s:sh){nx.insert(nx.end(),s.begin(),s.end());unordered_set<Key,H>().swap(s);}
    double secs=omp_get_wtime()-t0;
    if(pop&&(smp||est>pop)){double w=0,full=est;map<int,double> hh;vector<double> ws;for(auto&b:bag){w+=1.0/b.second;ws.push_back(1.0/b.second);Conf c;unpack(b.first,n+1,c);int dg[M];degrees(c,dg);int q=0;for(int i=0;i<=n;i++)q+=dg[i];hh[q/5]+=scale/b.second;}
      est=w*scale;printf("n=%d cap=%d ESTIMATE=%.3g from %zu parents, %zu children, nodes/parent=%.3g, full level %.3g thread-hours |",n+1,cap[n+1],est,cur.size(),bag.size(),(double)nodes/cur.size(),secs*omp_get_max_threads()/3600*full/cur.size());
      for(auto&x:hh)printf(" %d:%.2g",x.first,x.second);puts("");fflush(stdout);
      if(bag.empty())break;size_t K=pop;cur.clear();discrete_distribution<size_t> dd(ws.begin(),ws.end());for(size_t i=0;i<K;i++)cur.push_back(bag[dd(rng)].first);continue;}
    est=nx.size();
    sort(nx.begin(),nx.end());
    for(auto&k:nx){Conf c;unpack(k,n+1,c);int dg[M];degrees(c,dg);int s=0;for(int i=0;i<=n;i++)s+=dg[i];s/=5;mn=min(mn,s);hist[min(s,511)]++;}
    printf("n=%d cap=%d configs=%zu min=%d raw=%lld nodes=%lld %.1fs |",n+1,cap[n+1],nx.size(),nx.empty()?-1:mn,raw,nodes,omp_get_wtime()-t0);
    if(filt)for(int i=0;i<512;i++)if(hist[i])printf(" %d:%lld",i,hist[i]);puts("");fflush(stdout);
    cur.swap(nx);if(cur.empty()){puts("EMPTY: no configuration, bound proved");break;}}
}
