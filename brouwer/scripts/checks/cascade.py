from math import comb
def cascade(t,j):
    # t = C(a_j,j)+C(a_{j-1},j-1)+..., a_j > a_{j-1} > ... >= i
    out=[]; i=j
    while t>0 and i>=1:
        a=i
        while comb(a+1,i)<=t: a+=1
        out.append((a,i)); t-=comb(a,i); i-=1
    return out
def g(t,k):
    return sum(comb(a+1,i+1) for a,i in cascade(t,k-1))
if __name__=="__main__":
    print([g(t,3) for t in range(1,13)])
    print([g(t,2) for t in range(1,8)], [comb(t+1,2) for t in range(1,8)])
