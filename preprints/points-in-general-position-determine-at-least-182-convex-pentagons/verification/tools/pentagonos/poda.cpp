// Compares the counts of enumera and extiende with 13 points. enumera keeps every configuration with
// at most cap(13) pentagons; extiende also drops those whose degrees show that N points within T are out of reach.
// This runs the extension of extiende without that condition, then applies the condition apart.
// Usage: poda N T FILE11 THREADS   FILE11 = output of `extiende level N T 11 FILE11`
#define main extiende_main
#include "extiende.cpp"
#undef main
// smallest total with N points: each added point has degree at least the largest one and at least the mean one
static long long least(int n,int tot,int d,int N){for(;n<N;n++){while((long long)d*(n+1)<5LL*(tot+d))d++;tot+=d;}return tot;}
int main(int argc,char**argv){int N=atoi(argv[1]),T=atoi(argv[2]),nt=atoi(argv[4]);initri();vector<Key> cur=load(argv[3]);
  capT[N]=T;for(int n=N;n>5;n--)capT[n-1]=capT[n]*(n-5)/n;goalN=13;goalT=capT[13];
  atomic<size_t> next(0);mutex mu;long long all[14]={0},in[14]={0},bad=0;map<int,long long> hist;
  auto work=[&]{Solver*A=new Solver,*B=new Solver;Stat st;long long a[14]={0},k[14]={0};map<int,long long> h;
    auto see=[&](const Conf&c,int s){int dg[M];degrees(c,dg);a[c.n]++;k[c.n]+=least(c.n,s,*max_element(dg,dg+c.n),N)<=T;if(c.n==13)h[s]++;};
    for(size_t i;(i=next++)<cur.size();){Conf c;unpack(cur[i],11,c);
      children(*A,c,cur[i],st,[&](const Conf&d,int s,const Key&key){see(d,s);Conf e;unpack(key,12,e);
        children(*B,e,key,st,[&](const Conf&f,int t,const Key&){see(f,t);});});
      if(i%4088==0){printf("avance %zu/%zu\n",i/4088,cur.size()/4088);fflush(stdout);}}
    lock_guard<mutex> g(mu);bad+=st.bad;all[13]+=a[13];in[13]+=k[13];for(auto&x:h)hist[x.first]+=x.second;delete A;delete B;};
  vector<thread> th;for(int i=0;i<nt;i++)th.emplace_back(work);for(auto&t:th)t.join();
  printf("n=13 cap=%d configs=%lld within reach of (%d,%d)=%lld\n",capT[13],all[13],N,T,in[13]);
  printf("bad=%lld |",bad);for(auto&x:hist)printf(" %d:%lld",x.first,x.second);puts("");puts("DONE");}
