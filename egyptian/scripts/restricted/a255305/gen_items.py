# write odd squarefree j-prime numbers <= L, ascending, one per line
import sys
from bk import items_k
j = int(sys.argv[1]); L = int(sys.argv[2])
it = items_k(j, L, odd=True)
with open(sys.argv[3], "w") as f: f.write("\n".join(map(str, it)) + "\n")
print(len(it), it[:3], it[-1])
