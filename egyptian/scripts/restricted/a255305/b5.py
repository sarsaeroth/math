from bk import items_k, last_zero
import sys
j=int(sys.argv[1]); L=int(sys.argv[2])
it=items_k(j,L,odd=True)
print(j, L, len(it), last_zero(it,L), flush=True)
