/* Theorem 1, second program. The blocks are the orbits of {0,1,3,8} and {0,3,5} under x -> ax+b, a a non-zero square mod 19. For every W in F_19
   with 2 to 5 points: lists ALL 135-element down-sets of X+W by removing maximal elements, sorts them into isomorphism classes with a general test,
   and counts the W that give exactly the classes of W0 = {1,7,11,2,3,14}. Expected: none. */
#include "order_iso.h"
static P big,cl[64]; static int nc,n0; static int bl[400][4],bs[400],nb; static int memo2[19][19],m3[400][6859];
static int classify(const P*p){for(int i=0;i<nc;i++)if(iso(p,&cl[i]))return i;cl[nc]=*p;return nc++;}
static int cls_of(const int*keep,int m){int miss=-1,nm=0,tp[8],nt=0; char in[400]={0}; for(int i=0;i<m;i++){in[keep[i]]=1;if(keep[i]>=n0)tp[nt++]=keep[i]-n0;} for(int i=0;i<n0;i++)if(!in[i]){miss=i;nm++;}
  int*slot; if(nm==0&&nt==2)slot=&memo2[tp[0]][tp[1]]; else if(nm==1&&nt==3)slot=&m3[miss][tp[0]*361+tp[1]*19+tp[2]]; else {printf("unexpected shape %d %d\n",nm,nt);exit(1);}
  if(!*slot){static P q;memset(&q,0,sizeof q);q.n=m;for(int i=0;i<m;i++)for(int j=0;j<m;j++)if(bit(big.dn[keep[i]],keep[j]))set(q.dn[i],j);*slot=1+classify(&q);} return *slot-1;}
static u64 types; static void walk(int*keep,int m,int r){ if(!r){types|=1ULL<<cls_of(keep,m);return;}
  for(int x=0;x<m;x++){int ok=1;for(int i=m-1;i>=0&&ok;i--)if(bit(big.dn[keep[i]],keep[x]))ok=0; if(!ok)continue; int k2[400],c=0;for(int i=0;i<m;i++)if(i!=x)k2[c++]=keep[i]; walk(k2,c,r-1);} }
static u64 T(const int*w,int k){int keep[400],m=0;for(int i=0;i<n0;i++)keep[m++]=i;for(int i=0;i<k;i++)keep[m++]=n0+w[i];types=0;walk(keep,m,k-2);return types;}
static int cmpi(const void*a,const void*b){return *(int*)a-*(int*)b;}
int main(void){ int R[2][4]={{0,1,3,8},{0,3,5,99}},cnt[2]; for(int o=0;o<2;o++){for(int a=1;a<19;a++){int sq=0;for(int x=1;x<19;x++)if(x*x%19==a)sq=1;if(!sq)continue;for(int b=0;b<19;b++){int t[4]={99,99,99,99},L=4-o;for(int i=0;i<L;i++)t[i]=(a*R[o][i]+b)%19; qsort(t,4,sizeof(int),cmpi); int d=0;for(int i=0;i<nb;i++)d|=!memcmp(bl[i],t,sizeof t); if(!d){bs[nb]=L;memcpy(bl[nb++],t,sizeof t);}}} cnt[o]=nb;}
  n0=19+nb; memset(&big,0,sizeof big); big.n=n0+19; for(int i=0;i<nb;i++)for(int j=0;j<bs[i];j++)set(big.dn[19+i],bl[i][j]);
  for(int v=0;v<19;v++)for(int y=0;y<n0;y++){int om=0;if(y>=19)for(int j=0;j<bs[y-19];j++)om|=bl[y-19][j]==v;if(!om)set(big.dn[n0+v],y);}
  int w0[6]={1,2,3,7,11,14}; u64 G=T(w0,6); printf("blocks %d + %d, |X|=%d, n=%d, |Q|=%d, classes of n-down-sets of Q: %d (mask %llx)\n",cnt[0],cnt[1]-cnt[0],n0,n0+2,n0+6,__builtin_popcountll(G),G);
  long bad=0; for(int k=2;k<=5;k++){long tot=0,hit=0;u64 all=0;int w[6];for(int i=0;i<k;i++)w[i]=i; for(;;){tot++; u64 z=T(w,k); all|=z; hit+=z==G; int i=k-1;while(i>=0&&w[i]==19-k+i)i--; if(i<0)break; w[i]++;for(int j=i+1;j<k;j++)w[j]=w[j-1]+1;}
    bad+=hit; printf("|W|=%d: %ld sets, classes met: mask %llx, sets with exactly the classes of Q: %ld\n",k,tot,all,hit); fflush(stdout);}
  printf("isomorphism classes met in total %d, search nodes %ld\n",nc,nodes); printf(bad||nc!=4||__builtin_popcountll(G)!=3?"FAILED\n":"ALL CHECKS PASSED\n");}
