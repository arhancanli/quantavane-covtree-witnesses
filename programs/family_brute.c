/* Theorem 2, second program (general isomorphism test only).
   Task 1, r = 2 or 3: lists the n-down-sets of the witness Q and counts their isomorphism classes (3 expected).
   Task 2, r = 2: EVERY order with n+1 = 26 elements that contains the member of type 0 as a down-set (all possible pasts of the extra element):
   how many are witnesses? Expected 0, so the smallest witness has 27 elements. */
#define W 4
#define MX 200
#include "order_iso.h"
static P cls[64];static int nc;static long mult[64];
static int classify(const P*p,int add){for(int i=0;i<nc;i++)if(iso(p,&cls[i])){mult[i]++;return i;} if(add){cls[nc]=*p;mult[nc]=1;return nc++;}return -1;}
static void walk(const P*p,int r,int last){ if(!r){classify(p,1);return;} P q; for(int x=0;x<last;x++)if(maximal(p,x)){del(p,x,&q);walk(&q,r-1,p->n);} } 
/* walk lists each down-set several times (all removal orders): harmless */
static P Q; static int par(int x){return __builtin_popcount(x)&1;}
int main(int ac,char**av){ int r=atoi(av[1]),m=2*r-1,e=3*(r-1),N=1<<e; int F[2*MX][2],nf=0; for(int f=1;f<N;f++)for(int c=0;c<2;c++){F[nf][0]=f;F[nf][1]=c;nf++;}
  int X=N+nf; memset(&Q,0,sizeof Q); Q.n=X+m+r; for(int h=0;h<nf;h++)for(int x=0;x<N;x++)if(par(F[h][0]&x)^F[h][1])set(Q.dn[N+h],x);
  int t[16],k=0,fa=0,fc=0; for(int i=0;i<e;i++){t[k++]=1<<i; if(i<2*r-2)fa^=1<<i; if(i<r-1||i>=2*r-2)fc^=1<<i;}
  int om[16]; for(int i=0;i<e;i++)om[i]=2*(t[i]-1); om[e]=2*(fa-1); om[e+1]=2*(fc-1)+1;   /* omitted hyperplane of each top */
  for(int j=0;j<m+r;j++)for(int y=0;y<X;y++)if(y!=N+om[j])set(Q.dn[X+j],y);
  walk(&Q,r,Q.n); printf("r=%d n=%d |Q|=%d classes of n-down-sets=%d search nodes=%ld\n",r,X+m,Q.n,nc,nodes);
  if(r==2){ /* A = class of X + tops {0,1,3} : f=001,010,011 */ P A; del(&Q,X+4,&A); P A2; del(&A,X+2,&A2); A=A2; int n=A.n; int ia=classify(&A,0); int k3=nc;
    long tot=0,wit=0,shape[8]={0}; int nb=n; 
    /* all down-sets D of A by a scan over a linear extension (elements are numbered along one) */
    u64 *st=malloc(sizeof(u64)*2000000); long sp=0; int *lv=malloc(sizeof(int)*2000000); st[sp]=0;lv[sp++]=0;
    while(sp){ u64 D=st[--sp];int i=lv[sp]; if(i<nb){ st[sp]=D;lv[sp++]=i+1; if((A.dn[i][0]&~D)==0){st[sp]=D|1ULL<<i;lv[sp++]=i+1;} continue; }
      tot++; P E=A; E.n=n+1; memset(E.dn[n],0,sizeof E.dn[n]); E.dn[n][0]=D; int seen=0,bad=0; 
      for(int x=n;x>=0&&!bad;x--)if(maximal(&E,x)){P q;del(&E,x,&q);int c=classify(&q,0);if(c<0)bad=1;else seen|=1<<c;}
      if(!bad){shape[__builtin_popcount(seen)]++; if(seen==(1<<k3)-1)wit++;} }
    printf("type 0 is class %d; one-element extensions of it: %ld; with all n-down-sets in the node: 1 class %ld, 2 classes %ld, 3 classes %ld; witnesses with n+1 elements: %ld\n",ia,tot,shape[1],shape[2],shape[3],wit); if(wit||nc!=3)return puts("FAILED"),1;}
  if(nc!=3)return puts("FAILED"),1; puts("ALL CHECKS PASSED"); return 0;
}
