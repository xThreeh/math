// The search of `extiende depth` with the costs and the branch and bound on an NVIDIA card (OpenCL).
// The card only proposes: every solution goes through the same checks on the processor, and each
// chunk leaves the same line, so the two programs can be compared and can share the work.
//
// grafica N T n FILE OUT [threads] [chunk] [i m] [batch] [items] [max chunks]
#define main main_extiende
#include "extiende.cpp"
#undef main
#define NOMINMAX
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <fstream>
#include <sstream>
typedef void*P;typedef unsigned long long Q8;
template<class F> static F sym(const char*s){static HMODULE h=LoadLibraryA("OpenCL.dll");F f=(F)(void*)GetProcAddress(h,s);if(!f){fprintf(stderr,"no OpenCL: %s\n",s);exit(6);}return f;}
static void ck(int e,const char*w){if(e){fprintf(stderr,"OpenCL error %d: %s\n",e,w);exit(6);}}
struct Card{P ctx,q,k[3];size_t B,items;int room;P key,pos,op,un,W,cap,res,next,sol,who;
  P buf(size_t s,const char*w){int e;P b=sym<P(*)(P,Q8,size_t,void*,int*)>("clCreateBuffer")(ctx,1,s,0,&e);ck(e,w);return b;}
  void put(P b,size_t s,const void*h){ck(sym<int(*)(P,P,unsigned,size_t,size_t,const void*,unsigned,P,P)>("clEnqueueWriteBuffer")(q,b,1,0,s,h,0,0,0),"write");}
  void get(P b,size_t s,void*h){if(s)ck(sym<int(*)(P,P,unsigned,size_t,size_t,void*,unsigned,P,P)>("clEnqueueReadBuffer")(q,b,1,0,s,h,0,0,0),"read");}
  void arg(int i,initializer_list<P> b,initializer_list<int> v){auto f=sym<int(*)(P,unsigned,size_t,const void*)>("clSetKernelArg");int j=0;for(P x:b)ck(f(k[i],j++,sizeof(P),&x),"argument");for(int x:v)ck(f(k[i],j++,4,&x),"argument");}
  void run(int i,unsigned dim,const size_t*g,const size_t*l){ck(sym<int(*)(P,P,unsigned,const size_t*,const size_t*,const size_t*,unsigned,P,P)>("clEnqueueNDRangeKernel")(q,k[i],dim,0,g,l,0,0,0),"run");ck(sym<int(*)(P)>("clFinish")(q),"finish");}
  Card(const string&src,size_t batch,size_t it):B(batch),items(it),room((int)batch*256){P pl[8],dev=0;unsigned np=0;int e;ck(sym<int(*)(unsigned,P*,unsigned*)>("clGetPlatformIDs")(8,pl,&np),"platforms");
    for(unsigned i=0;i<np;i++){char z[99]={0};sym<int(*)(P,unsigned,size_t,void*,size_t*)>("clGetPlatformInfo")(pl[i],0x902,99,z,0);if(strstr(z,"NVIDIA"))ck(sym<int(*)(P,Q8,unsigned,P*,unsigned*)>("clGetDeviceIDs")(pl[i],4,1,&dev,0),"device");}
    if(!dev){fprintf(stderr,"no NVIDIA card\n");exit(6);}char nm[200]={0};sym<int(*)(P,unsigned,size_t,void*,size_t*)>("clGetDeviceInfo")(dev,0x102B,200,nm,0);puts(nm);
    ctx=sym<P(*)(const void*,unsigned,const P*,P,P,int*)>("clCreateContext")(0,1,&dev,0,0,&e);ck(e,"context");q=sym<P(*)(P,P,Q8,int*)>("clCreateCommandQueue")(ctx,dev,0,&e);ck(e,"queue");
    const char*sp=src.c_str();P pr=sym<P(*)(P,unsigned,const char**,const size_t*,int*)>("clCreateProgramWithSource")(ctx,1,&sp,0,&e);ck(e,"source");
    e=sym<int(*)(P,unsigned,const P*,const char*,P,P)>("clBuildProgram")(pr,1,&dev,"",0,0);if(e){static char lg[20000];sym<int(*)(P,P,unsigned,size_t,void*,size_t*)>("clGetProgramBuildInfo")(pr,dev,0x1183,20000,lg,0);puts(lg);exit(6);}
    const char*nk[3]={"prepare","pairs","search"};for(int i=0;i<3;i++){k[i]=sym<P(*)(P,const char*,int*)>("clCreateKernel")(pr,nk[i],&e);ck(e,nk[i]);}
    key=buf(B*88,"key");pos=buf(B*512,"pos");op=buf(B*1024,"op");un=buf(B*2048,"un");W=buf(B*262144,"costs");cap=buf(B*4,"cap");res=buf(B*8,"res");next=buf(8,"next");sol=buf((size_t)room*32,"sol");who=buf((size_t)room*4,"who");}
};
struct Node{Key key;int tot,top;};           // a configuration, its pentagons and its largest degree
struct Batch{vector<Node> in;vector<int> cap;vector<unsigned> res,who;vector<uint16_t> sol;int ns=0;};
int main(int argc,char**argv){if(argc<6){puts("grafica N T n FILE OUT [threads] [chunk] [i m] [batch] [items] [max chunks]");return 2;}
  int N=atoi(argv[1]),T=atoi(argv[2]),n0=atoi(argv[3]),nt=argc>6?atoi(argv[6]):2;initri();goalN=N;goalT=T;capT[N]=T;for(int n=N;n>5;n--)capT[n-1]=capT[n]*(n-5)/n;capT[4]=capT[3]=0;
  size_t C=argc>7?atoll(argv[7]):100,pi=argc>9?atoll(argv[8]):0,pm=argc>9?atoll(argv[9]):1,B=argc>10?atoll(argv[10]):4096,items=argc>11?atoll(argv[11]):6144,most=argc>12?atoll(argv[12]):~0ull;
  if(N>17){puts("at most 17 points");return 2;}
  string dir=argv[0];size_t cut=dir.find_last_of("/\\");dir=cut==string::npos?"":dir.substr(0,cut+1);stringstream ss;ss<<ifstream(dir+"grafica.cl").rdbuf();if(ss.str().empty()){puts("grafica.cl must be next to the program");return 2;}
  Card g(ss.str(),B,items);vector<Key> all=load(argv[4]);size_t nc=(all.size()+C-1)/C;vector<char> done(nc,0);
  auto finished=[&]{size_t t=0;if(FILE*h=fopen(argv[5],"r")){char l[1024];size_t k,sz;while(fgets(l,sizeof l,h))if(sscanf(l,"chunk %zu %zu",&k,&sz)==2&&strstr(l," .\n")&&k<nc)done[k]=1;fclose(h);}for(size_t k=pi;k<nc;k+=pm)t+=done[k];return t;};
  size_t mine=0,before=finished();vector<size_t> todo;for(size_t k=pi;k<nc;k+=pm){mine++;if(!done[k])todo.push_back(k);}if(todo.size()>most)todo.resize(most);
  FILE*o=fopen(argv[5],"a");if(!o){perror(argv[5]);return 2;}
  printf("N=%d T=%d: %zu configurations with %d points, %zu chunks in this part, %zu to do, card + %d threads\n",N,T,all.size(),n0,mine,todo.size(),nt);fflush(stdout);
  double t0=omp_get_wtime(),tp=0,tw=0,ts=0,tj=0;long long found=0,slow=0;mutex mu;size_t fin=0;vector<unique_ptr<Solver>> S;for(int i=0;i<nt;i++)S.emplace_back(new Solver);
  for(size_t kc:todo){size_t a=kc*C,b=min(all.size(),a+C);long long cnt[M]={0};Stat st;vector<Node> cur;
    for(size_t i=a;i<b;i++){Conf c;unpack(all[i],n0,c);int dg[M],t=0;degrees(c,dg);for(int x=0;x<n0;x++)t+=dg[x];cur.push_back({all[i],t/5,*max_element(dg,dg+n0)});}
    for(int n=n0;n<N&&!cur.empty();n++){vector<Node> nx;thread chk;unique_ptr<Batch> held;
      auto wait=[&]{double t=omp_get_wtime();if(chk.joinable())chk.join();tj+=omp_get_wtime()-t;};
      for(size_t at=0,lot=B;at<cur.size();){size_t start=at;unique_ptr<Batch> h(new Batch);vector<Key> ks;
        for(;at<cur.size()&&h->in.size()<lot;at++){const Node&z=cur[at];int cap=-1;for(int d=z.top;d<=capT[n+1]-z.tot&&feasible(n+1,z.tot+d,d);d++)cap=d;if(cap>=0){h->in.push_back(z);h->cap.push_back(2*cap);ks.push_back(z.key);}}
        size_t K=h->in.size();if(!K)break;double t1=omp_get_wtime();g.put(g.key,K*88,ks.data());g.put(g.cap,K*4,h->cap.data());int z[2]={0,0};g.put(g.next,8,z);
        size_t g1[2]={K,(size_t)n},g2[2]={K,(size_t)n*(n-1)/2},lo=64;
        g.arg(0,{g.key,g.pos,g.op,g.un},{n});g.run(0,2,g1,0);g.arg(1,{g.pos,g.op,g.cap,g.W,g.un},{n});g.run(1,2,g2,0);double t2=omp_get_wtime();
        g.arg(2,{g.W,g.un,g.op,g.cap,g.res,g.next,g.sol,g.who},{g.room,(int)K,n,60000,6000});
        do{g.run(2,1,&g.items,&lo);g.get(g.next,8,z);}while(z[0]<(int)K);
        if(z[1]>g.room){if(lot==1){fprintf(stderr,"too many solutions\n");return 7;}lot=max<size_t>(1,min(lot,K)/4);at=start;continue;}lot=min(B,2*lot); // full: again in smaller batches
        h->ns=z[1];h->res.resize(2*K);h->who.resize(h->ns);h->sol.resize(16*(size_t)h->ns);g.get(g.res,8*K,h->res.data());g.get(g.who,4*(size_t)h->ns,h->who.data());g.get(g.sol,32*(size_t)h->ns,h->sol.data());
        double t3=omp_get_wtime();tp+=t2-t1;ts+=t3-t2;wait();held=move(h);Batch*w=held.get();
        chk=thread([&,w,n]{size_t K=w->in.size();vector<unsigned> off(K+1,0),ix(w->ns);for(unsigned p:w->who)off[p+1]++;for(size_t i=0;i<K;i++)off[i+1]+=off[i];{auto c=off;for(int i=0;i<w->ns;i++)ix[c[w->who[i]]++]=i;}
          atomic<size_t> nxt(0);auto job=[&](int id){vector<Node> my;Stat s;Solver&V=*S[id];long long sl=0;
            for(size_t f;(f=nxt.fetch_add(64))<K;)for(size_t i=f;i<min(K,f+64);i++){const Node&z=w->in[i];vector<array<u32,M>> r;int cap=w->cap[i]/2;Conf c;
              if(w->res[2*i]==~0u){unpack(z.key,n,c);V.nodes=0;V.solve(c,cap);s.nodes+=V.nodes;r.swap(V.out);sl++;}
              else{s.nodes+=w->res[2*i];if(off[i+1]-off[i]!=w->res[2*i+1]){fprintf(stderr,"lost solutions\n");exit(8);}if(off[i]==off[i+1])continue;unpack(z.key,n,c);for(unsigned j=off[i];j<off[i+1];j++){array<u32,M> q;q.fill(0);for(int x=0;x<n;x++)q[x]=w->sol[16*(size_t)ix[j]+x];r.push_back(q);}}
              if(r.empty())continue;int dg[M];degrees(c,dg);
              accept(V.Q,c,z.key,dg,z.tot,cap,r,s,[&](const Conf&,int t,const Key&k){my.push_back({k,t,t-z.tot});});}
            lock_guard<mutex> l(mu);nx.insert(nx.end(),my.begin(),my.end());st.nodes+=s.nodes;st.raw+=s.raw;st.bad+=s.bad;slow+=sl;};
          vector<thread> th;for(int i=1;i<nt;i++)th.emplace_back(job,i);job(0);for(auto&t:th)t.join();});}
      wait();cnt[n+1]=nx.size();cur.swap(nx);
      if(n+1==N)for(auto&z:cur){found++;fprintf(o,"FOUND %d %d ",N,z.tot);for(auto x:z.key)fprintf(o,"%016llx",(unsigned long long)x);fputs("\n",o);}}
    fprintf(o,"chunk %zu %zu nodes %lld raw %lld bad %lld counts",kc,b-a,st.nodes,st.raw,st.bad);for(int i=n0+1;i<=N;i++)fprintf(o," %lld",cnt[i]);fputs(" .\n",o);fflush(o);
    fin++;double e=omp_get_wtime()-t0;printf("avance %zu/%zu found %lld, %.2f h left; %.0f s: costs %.0f, search %.0f, waiting for the processor %.0f; %lld by the processor\n",before+fin,mine,found,e/3600*(todo.size()-fin)/fin,e,tp,ts,tj,slow);fflush(stdout);}
  fclose(o);if(finished()!=mine){puts("INCOMPLETE");return 1;}puts("DONE");}
