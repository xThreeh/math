// Shared by enumera.cpp and extiende.cpp: configurations, hull order, canonical form, degrees.
#pragma once
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <array>
#include <unordered_set>
#include <algorithm>
#include <mutex>
#include <random>
#include <map>
#ifdef _OPENMP
#include <omp.h>
#else
#include <chrono>                           // the Windows build has no OpenMP: only `depth` runs in parallel there
static double omp_get_wtime(){return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count();}
static void omp_set_num_threads(int){}
#endif
using namespace std;
const int M=18, W=11;                       // up to C(17,3)=680 bits
typedef array<uint64_t,W> Key;
struct H{size_t operator()(const Key&k)const{uint64_t h=1469598103934665603ull;for(auto x:k){h^=x;h*=0x9E3779B97F4A7C15ull;h^=h>>29;}return h;}};
struct Conf{int n; int8_t s[M][M][M];};     // s[a][b][c] = +1/-1, alternating
static int tri[M][M][M];
static void setall(Conf&c,int a,int b,int d,int v){c.s[a][b][d]=c.s[b][d][a]=c.s[d][a][b]=v;c.s[b][a][d]=c.s[a][d][b]=c.s[d][b][a]=-v;}
static void unpack(const Key&k,int n,Conf&c){c.n=n;memset(c.s,0,sizeof c.s);
  for(int d=1;d<n;d++)for(int b=1;b<d;b++){setall(c,0,b,d,1);for(int a=1;a<b;a++){int t=tri[a][b][d];setall(c,a,b,d,(k[t>>6]>>(t&63)&1)?1:-1);}}}
static bool onhull(const Conf&c,int h,int*ord){ // sorts the rest around h; false if h is interior
  int n=c.n;
  for(int f=0;f<n;f++)if(f!=h){int r=0;for(int g=0;g<n;g++)if(g!=h&&g!=f&&c.s[h][f][g]<0)r++;
    if(r==0){bool used[M]={0};ord[0]=h;
      for(int f2=0;f2<n;f2++)if(f2!=h){int q=0;for(int g=0;g<n;g++)if(g!=h&&g!=f2&&c.s[h][f2][g]<0)q++;if(used[q])return false;used[q]=1;ord[1+q]=f2;}
      return true;}}
  return false;}
static Key pack(const Conf&c,const int*ord,int sg){Key k;k.fill(0);int n=c.n;
  for(int d=3;d<n;d++)for(int b=2;b<d;b++)for(int a=1;a<b;a++)if(c.s[ord[a]][ord[b]][ord[d]]*sg>0){int t=tri[a][b][d];k[t>>6]|=1ull<<(t&63);}
  return k;}
static Key canon(const Conf&c){Key best;bool have=false;int ord[M],rev[M];
  for(int h=0;h<c.n;h++)if(onhull(c,h,ord)){Key k=pack(c,ord,1);if(!have||k<best){best=k;have=true;}
    rev[0]=h;for(int i=1;i<c.n;i++)rev[i]=ord[c.n-i];k=pack(c,rev,-1);if(k<best)best=k;}
  return best;}
// oriented hull edges of a convex quadruple; returns false when not convex
static bool quadslow(const Conf&c,const int*q,int (*e)[2]){int m=0;for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(i!=j){bool ok=true;for(int k=0;k<4;k++)if(k!=i&&k!=j&&c.s[q[i]][q[j]][q[k]]<0)ok=false;if(ok){if(m==4)return false;e[m][0]=q[i];e[m][1]=q[j];m++;}}return m==4;}
// the same through a table on the four signs, filled with quadslow
static struct{int8_t ok,e[4][2];} qtab[16];
static void initquad(){for(int v=0;v<16;v++){Conf c;c.n=4;memset(c.s,0,sizeof c.s);setall(c,0,1,2,v&1?1:-1);setall(c,0,1,3,v&2?1:-1);setall(c,0,2,3,v&4?1:-1);setall(c,1,2,3,v&8?1:-1);
  int q[4]={0,1,2,3},e[4][2];qtab[v].ok=quadslow(c,q,e);if(qtab[v].ok)for(int i=0;i<4;i++)for(int j=0;j<2;j++)qtab[v].e[i][j]=e[i][j];}}
static inline bool quad(const Conf&c,const int*q,int (*e)[2]){const auto&t=qtab[(c.s[q[0]][q[1]][q[2]]>0)|(c.s[q[0]][q[1]][q[3]]>0)<<1|(c.s[q[0]][q[2]][q[3]]>0)<<2|(c.s[q[1]][q[2]][q[3]]>0)<<3];
  if(!t.ok)return false;for(int i=0;i<4;i++){e[i][0]=q[t.e[i][0]];e[i][1]=q[t.e[i][1]];}return true;}
static void degrees(const Conf&c,int*deg){int n=c.n;for(int i=0;i<n;i++)deg[i]=0;
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int d=b+1;d<n;d++)for(int f=d+1;f<n;f++){int q[4]={a,b,d,f},e[4][2];if(!quad(c,q,e))continue;
    for(int p=f+1;p<n;p++){int o=0;for(int i=0;i<4;i++)o+=c.s[e[i][0]][e[i][1]][p]<0;if(o==1){deg[a]++;deg[b]++;deg[d]++;deg[f]++;deg[p]++;}}}}
static void initri(){initquad();int t=0;for(int d=3;d<M;d++)for(int b=2;b<d;b++)for(int a=1;a<b;a++)tri[a][b][d]=t++;}
