/* Check (H_j): b not in R + <T \ {x}>, where R = bitset of distinct sums (from oddsum dump),
   x = smallest r with r in R and b-r in R (if any).  Builds Sp = <T\{x}> on [0,b] by
   unbounded in-place forward shifts, skipping items already in Sp (non-minimal generators).
   usage: hcheck items.txt R.bin b */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u64;
static inline int gb(const u64*a,long long i){return (a[i>>6]>>(i&63))&1;}
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); long long b=atoll(argv[3]);
  long long W=b/64+1; u64*R=malloc(W*8); FILE*g=fopen(argv[2],"rb");
  if(fread(R,8,W,g)!=(size_t)W){fprintf(stderr,"short read\n");return 1;} fclose(g);
  if(gb(R,b)){printf("b in R?!\n");return 1;}
  long long x=-1; for(long long r=0;r<=b;r++) if(gb(R,r)&&gb(R,b-r)){x=r;break;}
  printf("x*=%lld  b-x* in R: %d\n",x, x>=0?gb(R,b-x):-1);
  u64*S=calloc(W,8); S[0]=1; long long it,npass=0,nit=0;
  while(fscanf(f,"%lld",&it)==1){ if(it>b) break; nit++; if(it==x) continue; if(gb(S,it)) continue;
    npass++; long long q=it>>6; int r=it&63;
    for(long long i=q;i<W;i++){ u64 v= r? (S[i-q]<<r)|(i-q-1>=0? S[i-q-1]>>(64-r):0) : S[i-q]; S[i]|=v; }
  }
  long long last=-1; for(long long n=b;n>=0;n--) if(!gb(S,n)){last=n;break;}
  printf("items<=b: %lld, minimal-generator passes: %lld, largest gap of <T\\x*> below b: %lld\n",nit,npass,last);
  long long cnt=0,first=-1; for(long long n=0;n<=b;n++) if(gb(R,n)&&gb(S,b-n)){cnt++; if(first<0) first=n;}
  printf("#{r in R: b-r in <T\\x*>} = %lld (first r=%lld)  => H %s\n",cnt,first,cnt?"FAILS":"HOLDS");
  return 0;}
