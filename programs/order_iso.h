/* Exact isomorphism test for finite orders: hash refinement, individualisation, backtracking. An isomorphism is accepted only after every
   relation has been compared; "not isomorphic" is reported only from an invariant or after an exhausted search. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#ifndef W
#define W 6
#endif
#ifndef MX
#define MX 340
#endif
typedef uint64_t u64; typedef struct {int n; u64 dn[MX][W];} P;
static int bit(const u64*a,int i){return a[i>>6]>>(i&63)&1;}
static void set(u64*a,int i){a[i>>6]|=1ULL<<(i&63);}
static u64 mix(u64 x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
static int cmp(const void*a,const void*b){u64 x=*(u64*)a,y=*(u64*)b;return x<y?-1:x>y;}
static void refine(const P*p,u64*c){ int n=p->n; u64 d[MX]; for(int it=0;it<6;it++){
  u64 up[MX]={0},lo[MX]={0};
  for(int i=0;i<n;i++)for(int w=0;w<W;w++){u64 m=p->dn[i][w];while(m){int j=w*64+__builtin_ctzll(m);m&=m-1;lo[i]+=mix(c[j]+17);up[j]+=mix(c[i]+91);}}
  for(int i=0;i<n;i++)d[i]=mix(c[i]*3+mix(lo[i]+5)*7+mix(up[i]+9)*11); memcpy(c,d,n*sizeof(u64)); }}
static int same(const u64*a,const u64*b,int n){u64 x[MX],y[MX];memcpy(x,a,n*8);memcpy(y,b,n*8);qsort(x,n,8,cmp);qsort(y,n,8,cmp);return !memcmp(x,y,n*8);}
static long nodes;
static int rec(const P*p,const P*q,u64*c,u64*d){ int n=p->n; nodes++; refine(p,c); refine(q,d); if(!same(c,d,n))return 0;
  int best=-1,bs=MX+1; for(int i=0;i<n;i++){int k=0;for(int j=0;j<n;j++)k+=c[j]==c[i]; if(k>1&&k<bs){bs=k;best=i;}}
  if(best<0){int f[MX];for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(c[i]==d[j])f[i]=j;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(bit(p->dn[i],j)!=bit(q->dn[f[i]],f[j]))return 0; return 1;}
  for(int j=0;j<n;j++)if(d[j]==c[best]){u64 a[MX],b[MX];memcpy(a,c,n*8);memcpy(b,d,n*8);a[best]=b[j]=mix(c[best]^0x5555);if(rec(p,q,a,b))return 1;}
  return 0;}
static int iso(const P*p,const P*q){if(p->n!=q->n)return 0;u64 c[MX]={0},d[MX]={0};return rec(p,q,c,d);}
__attribute__((unused)) static void del(const P*p,int x,P*q){ /* remove the maximal element x */ q->n=p->n-1; memset(q->dn,0,sizeof q->dn);
  for(int i=0,a=0;i<p->n;i++)if(i!=x){for(int j=0,b=0;j<p->n;j++)if(j!=x){if(bit(p->dn[i],j))set(q->dn[a],b);b++;}a++;}}
__attribute__((unused)) static int maximal(const P*p,int x){for(int i=0;i<p->n;i++)if(bit(p->dn[i],x))return 0;return 1;}
