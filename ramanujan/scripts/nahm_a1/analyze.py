import family as F, numpy as np, sys, pickle, time
L=int(sys.argv[1]); out={}
for X in 'CB':
  for r in range(2,int(sys.argv[2])+1):
    t=time.time(); f=F.nahm(X,r,L); out[(X,r)]=f
    print(X,r,'done',round(time.time()-t,1),flush=True)
pickle.dump(out,open(f'series_L{L}.pkl','wb'))
