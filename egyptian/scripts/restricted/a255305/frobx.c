/* Frobenius number of <T \ {x}> on window [0,L]; certificate: run of length >= min generator.
   usage: frobx items.txt x L */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u64;
static inline int gb(const u64*a,long long i){return (a[i>>6]>>(i&63))&1;}
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); long long x=atoll(argv[2]), L=atoll(argv[3]);
  long long W=L/64+1; u64*S=calloc(W,8); S[0]=1; long long it, mn=-1;
  while(fscanf(f,"%lld",&it)==1){ if(it>L) break; if(it==x) continue; if(mn<0) mn=it; if(gb(S,it)) continue;
    long long q=it>>6; int r=it&63;
    for(long long i=q;i<W;i++){ u64 v= r? (S[i-q]<<r)|(i-q-1>=0? S[i-q-1]>>(64-r):0) : S[i-q]; S[i]|=v; } }
  long long last=-1; for(long long n=L;n>=0;n--) if(!gb(S,n)){last=n;break;}
  printf("x=%lld F=%lld run=%lld min_gen=%lld certified=%s\n",x,last,L-last,mn,(L-last>=mn)?"yes":"no");
}
