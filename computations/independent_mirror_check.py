"""Independent arithmetic checks for the reflection-symmetric case (Python 3.9+).
Each letter denotes an indeterminate. Sorted strings encode sparse monomials.
The program constructs its own matrix and counts using only the standard library.
"""
from collections import Counter
from itertools import permutations, product
from math import gcd, prod, isqrt
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Assertions are required. Run without -O or -OO.")


class Poly(dict):
    def __init__(self, val=0):
        if isinstance(val, int):
            val = {"": val}
        elif isinstance(val, str):
            val = {val: 1}
        super().__init__((k, v) for k, v in val.items() if v)

    def __add__(self, q):
        t = self.copy()
        for k, v in Poly(q).items():
            t[k] = t.get(k, 0) + v
        return Poly(t)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.items()})

    def __sub__(self, q):
        return self + (-q)

    def __rsub__(self, q):
        return -self + q

    def __mul__(self, q):
        t = Counter()
        for i, a in self.items():
            for j, b in Poly(q).items():
                t["".join(sorted(i+j))] += a*b
        return Poly(t)

    __rmul__ = __mul__

    def __pow__(self, n):
        assert n >= 0
        return prod([self]*n, start=Poly(1))

    def div(self, n):
        assert n and all(v % n == 0 for v in self.values())
        return Poly({k: v//n for k, v in self.items()})

    def coef(self, **powers):
        return Poly({"".join(c for c in k if c not in powers): v
                     for k, v in self.items()
                     if all(k.count(c) == n for c, n in powers.items())})

    def at(self, **values):
        return sum((v*prod(values[c] for c in k) for k, v in self.items()), Poly())


def variables(s):
    return tuple(map(Poly, s))


def det(*rows):
    size = len(rows)
    assert all(len(r) == size for r in rows)
    return sum((-1)**sum(j < i for h, i in enumerate(p) for j in p[h+1:])
               * prod(r[i] for r, i in zip(rows, p))
               for p in permutations(range(size)))


def lin(*terms):
    return [sum(k*r[j] for k, r in terms) for j in range(4)]


def half(row, n=2):
    return [x.div(n) for x in row]


def matrix():
    A,B,C = variables("ABC")
    a,b,c,d,e,f,g,h = variables("abcdefgh")
    k,m,n,l = variables("kmnl")  # m and n are the two site heights.
    s,r = A-B,A+B
    w = (r*r-s*s).div(4)
    J = s*s-(3-w)*(5+w)
    assert J == r*r-(3+w)*(5-w)
    T = -k*s*r+m*(1+w)*r-n*(1-w)*s
    raw = (a+b*A+c*C+d*A*C)*(e+f*B+g*C+h*B*C)
    G = sum(raw.coef(C=i)*v for i,v in enumerate((3-w,s,5+w)))
    assert all(max(key.count("A"),key.count("B")) <= 2 for key in G)
    E = {(i,j):(G-T-l*J).coef(A=i,B=j) for i,j in product(range(3),repeat=2)}
    # Eliminate l and k, then m and n using column sums and differences.
    for var,ij in (("l",(2,2)),("k",(2,0))):
        pivot = E.pop(ij)
        val = pivot.coef(**{var:1})[""]
        for t, eq in E.items():
            E[t] = eq - pivot*eq.coef(**{var:1}).div(val)
    for ij in ((1,2),(2,1)):
        pivot = E.pop(ij)
        val = pivot.coef(m=1)[""]
        for t, eq in E.items():
            if eq.coef(m=1) and eq.coef(n=1) == pivot.coef(n=1)*eq.coef(m=1).div(val):
                E[t] = eq - pivot*eq.coef(m=1).div(val)
    order = [(0,0),(0,2),(1,1),(1,0),(0,1)]
    assert set(E) == set(order)
    rows = []
    for ij in order:
        row = [E[ij].coef(**{z:1}) for z in "efgh"]
        assert all(len(k)==1 and k in "abcd" for p in row for k in p)
        assert sum(x*y for x,y in zip(row,(e,f,g,h))) == E[ij]
        rows.append(row)
    print("generated matrix (monomial:coefficient)")
    for row in rows:
        print(row)
    return rows


def identities(M):
    a,b,c,d = variables("abcd")
    r,s,t,u,v = M
    rows = [half(lin((1,r),(3,s),(-5,t)),8),lin((1,s),(1,t)),
            lin((1,t),(1,u)),half(lin((1,u),(1,v)),4)]
    H = det(*rows)
    minors = [det(*(M[:i]+M[i+1:])) for i in range(5)]
    assert 32*H == 8*minors[0]+sum(minors[1:])
    primitive = []
    for i,F in enumerate(minors):
        g = gcd(*F.values())
        primitive.append(F.div(g))
        print("minor",i+1,"content",g,"primitive",dict(sorted(primitive[-1].items())))
    U,V,W = [a,-5*b,0,0],[0,0,c,3*d],rows[-1]
    A,B,C,D = rows[1],W,s,lin((1,u),(-1,W))
    Z = lin((1,s),(-1,u))
    L,H0 = det(U,V,W,Z),det(C,A,D,B)
    assert H == L+H0 and H0 == -det(A,B,C,D)
    X,Y = a*a+5*b*b,c*c-3*d*d
    cof = [(-1)**(3+i)*det(*(q[:i]+q[i+1:] for q in (U,V,W))) for i in range(4)]
    assert cof == [5*b*Y,a*Y,3*d*X,-c*X]
    P,Q = 5*b*Z[0]+a*Z[1],3*d*Z[2]-c*Z[3]
    assert P == -(a-b)**2-14*b*b-2*a*d-(5*b+a)*(c-d)
    assert Q == -(c-d)**2-14*d*d+(a+b)*(c-d)+(4*b-2*a)*d
    assert L == P*Y+Q*X
    p,q = variables("pq")
    assert (-P+3*Q).at(a=b+2*p,b=b,c=d+2*q,d=d) == (
        4*(p*p-3*q*q+(2*b-2*p)*d+(3*b+2*p)*2*q)+14*b*b-42*d*d)
    print("H",dict(sorted(H.items())))
    return H,H0,L,P,Q,primitive,[A,B,C,D]


def evaluator(F):
    # Compile only internally generated integer polynomials. No external input.
    assert all(set(k)<=set("abcd") and isinstance(v,int) for k,v in F.items())
    terms = ["*".join([str(v), *k]) for k,v in F.items()]
    return eval("lambda a,b,c,d: "+"+".join(terms or ["0"]), {"__builtins__":{}})


def rank2(rows):
    pivots = {}
    for row in rows:
        x = sum((v&1)<<i for i,v in enumerate(row))
        while x:
            if x.bit_length() not in pivots:
                pivots[x.bit_length()] = x
                break
            x ^= pivots[x.bit_length()]
    return len(pivots)


def check_halves(K):
    rows = [[evaluator(f) for f in row] for row in K]

    def combine(x,y,sign):
        z = [i+sign*j for i,j in zip(x,y)]
        assert all(v%2==0 for v in z)
        return [v//2 for v in z]

    def plane(row,i,j):
        return (row[0]-row[i])%2 == (row[1]-row[j])%2 == 0

    for v in product(range(-2,2),repeat=4):  # Halved rows mod 2 depend only on inputs mod 4.
        a,b,c,d = v
        A,B,C,D = [[f(*v) for f in row] for row in rows]
        if sum(v)%2:
            assert rank2([A,B,C,D])==4
        elif (a+b)%2:
            if (a-c)%2==0:
                E,F = combine(D,A,-1),combine(C,B,-1)
                assert all(plane(row,2,3) for row in (A,B,F))
            else:
                E,F = combine(C,A,-1),combine(D,B,-1)
                assert all(plane(row,3,2) for row in (A,B,E))
            assert rank2([A,B,E,F])<=3
        elif (a-c)%2:
            m = [A,C,combine(A,B,1),combine(C,D,1)]
            cols = [[x,z,x+y,z+t] for x,y,z,t in m]
            assert all(i%2==0 for row in cols[:2] for i in row[2:])
            assert rank2(cols)==4
        elif a%2:
            m = [A]+[combine(row,A,-1) for row in (B,C,D)]
            ij = (2,3) if sum(v)%4 else (3,2)
            assert rank2(m)<=2 and all(plane(row,*ij) for row in m)


def exhaustive(H,H0,L,P,Q,primitive,K):
    check_halves(K)
    val,h0,left,p0,q0 = map(evaluator,(H,H0,L,P,Q))
    counts,normalized,branches = Counter(),Counter(),Counter()
    for a,b,c,d in product(range(-16,16),repeat=4):
        v = (a,b,c,d)
        if not (a|b|c|d)&1:
            continue
        h,j,l = val(*v),h0(*v),left(*v)
        assert h%32 and h==j+l, v
        t = (h & -h).bit_length()-1
        counts[t]+=1
        if next(i for i in v if i%2)==1:
            normalized[t]+=1
        if sum(v)%2:
            kind = "odd sum"
            assert j%2 and l%2==0
            expected = 0
        elif (a+b)%2:
            kind = "odd pairs"
            assert j%8==0 and (l+2*(1+b%2+d%2))%8==0
            assert p0(*v)%2==q0(*v)%2==0
            expected = 1 if (a+d)%2 else 2
        elif (a-c)%2:
            kind = "even pairs mixed"
            assert j%8==4 and l%8==0
            expected = 2
        else:
            kind = "all odd"
            p,q = (a-b)//2,(c-d)//2
            assert j%32==0 and p0(*v)%4==q0(*v)%4==0
            assert (h-8*(3-p*p-q*q))%32==0
            expected = 3+(sum(v)//2)%2
        assert t==expected, v
        branches[kind,t]+=1
    assert sum(counts.values())==32**4-16**4
    assert counts==Counter({i:16*n for i,n in normalized.items()})
    print("mod 32 all",sorted(counts.items()),"first odd=1",sorted(normalized.items()))
    print("branches",branches)
    for v in ((1,0,0,1),(1,1,1,1),(1,1,1,-1)):
        print("test",v,"H",val(*v))
    # Lift in four charts by first odd coordinate. Retain common zeros of all primitive minors.
    tests = list(map(evaluator,primitive))
    active = {(v.index(1),v) for v in product(range(2),repeat=4) if any(v)}
    for e in range(1,8):
        m = 2**e
        good = {(i,v) for i,v in active if all(f(*v)%m==0 for f in tests)}
        print("primitive minors mod",m,"tested",len(active),"survive",len(good),
              [sum(i==j for i,v in good) for j in range(4)])
        active = {(i,tuple(x+y*m for x,y in zip(v,w))) for i,v in good
                  for w in product(range(2),repeat=4) if w[i]==0}
    assert not good


def arithmetic():
    x,a,b = variables("xab")
    g = x*x+a*x+b
    assert g*g-2*a*g*x+(a*a-4*b)*x*x == (x*x-b)**2
    assert (3*x*x+2*a*x+b)**2-4*x*g*(a+2*x) == (x*x-b)**2
    m,n,d = variables("mnd")
    # Clear denominators in the descent equation (33) with beta = d*b.
    assert d*m*m*((d*m*m)**2+a*d*m*m*n*n+d*b*n**4) == (
        (d*m)**2*(d*m**4+a*m*m*n*n+b*n**4))
    models = {"E":(14,-15),"E2":(-11,24)}
    for src,dst,r in [("E","E0",2),("E2","E1",1)]:
        u,v = models[src]
        assert (-2*u)%r**2==0 and (u*u-4*v)%r**4==0
        models[dst] = -2*u//r**2,(u*u-4*v)//r**4
        disc = 16*v*v*(u*u-4*v)
        print(src,"disc",disc,"quotient",dst,models[dst])
        for p in (7,11):
            assert disc%p
            roots = Counter(y*y%p for y in range(p))
            nums = [roots[i*(i*i+u*i+v)%p] for i in range(p)]
            print(src,p,nums,1+sum(nums))
    for name,u,v in [("E",5,20),("E0",4,4),("E0",4,-4),("E0",0,0),("E1",0,0)]:
        A,B = models[name]
        assert v*v==u*(u*u+A*u+B)
    for name,(u,v) in models.items():
        cand = [d for d in range(-abs(v),abs(v)+1) if d and v%d==0
                and all(d%(r*r) for r in range(2,isqrt(abs(d))+1))]
        print(name,"signed candidates before real test",cand)
    for name,d,r in [("E",-1,16),("E0",2,9),("E1",-1,3),("E1",5,3),("E1",-5,16)]:
        u,v = models[name]
        residues = {(d*i**4+u*i*i*j*j+(v//d)*j**4)%r
                    for i,j in product(range(r),repeat=2) if gcd(i,j,r)==1}
        assert not residues & {x*x%r for x in range(r)}
        print("local",name,d,r,sorted(residues))


def F(t,k,b,c):
    q,R = t*t+b*b,(t-k)**2+c*c
    U,V,W = 4*t*t*R,4*(t-k)**2*q,q*R
    return (U+V-W)**2-4*U*V


def derivative(t,h,side):
    """Bisect to bound each square root, then enclose half the derivative."""
    low = high = Fraction(side,2)
    for z in (t,t-8):
        left,right = Fraction(h),Fraction(h+abs(z))
        for _ in range(36):
            mid = (left+right)/2
            if mid*mid < z*z+h*h:
                left = mid
            else:
                right = mid
        low += min(z/left,z/right)
        high += max(z/left,z/right)
    print("derivative/2 x10000",t,side,low*10000//1,-((-high*10000)//1))
    return low,high


def certify(f,p):
    """Test irreducibility in F_p[x] by Frobenius powers and gcd for fixed primes."""
    def trim(t):
        while t and not t[-1]:
            t.pop()
        return t

    def mod(a,b):
        r = trim([c%p for c in a])
        inv = pow(b[-1],-1,p)
        while len(r)>=len(b):
            start = len(r)-len(b)
            scale = r[-1]*inv
            for i,c in enumerate(b):
                r[start+i] = (r[start+i]-scale*c)%p
            trim(r)
        return r

    n = max(map(len,f))
    poly = [f.get("x"*i,0)%p for i in range(n+1)]
    assert poly[-1] and p in (7,17)
    z = [0,1]
    for i in range(1,n//2+1):
        h = [0]*(n*p)
        for j,c in enumerate(z):
            h[j*p] = c
        z = mod(h,poly)
        r = z+[0,0]
        r[1] = (r[1]-1)%p
        u,v = poly,trim(r)
        while v:
            u,v = v,mod(u,v)
        assert len(u)==1,(p,i)
    print("Frobenius gcd check",n,"mod",p)


def examples():
    x,y,b,k,c = variables("xybkc")
    q,R = x*x+b*b,(x-k)**2+c*c
    f = F(x,k,b,c)
    assert f.coef(x=8)==Poly(-15)
    assert f == (4*x*x*R-4*(x-k)**2*q+q*R)**2-16*x*x*q*R*R
    assert f.coef(x=0)==b**4*(3*k*k-c*c)**2
    assert f.at(x=k,k=k,b=b,c=c)==c**4*(3*k*k-b*b)**2
    W = (y+16+b*b)**2-64*y
    S = 8*((y-16)**2+b*b*(y+16))
    quartic = (S-W)**2-64*(y-16)**2*W
    assert F(x+4,8,b,b)==quartic.at(y=x*x,b=b)
    pts = [(-1,0),(0,-b),(8,-b),(8,b),(0,b)]
    bounds = []
    for i,(s,t) in enumerate(pts):
        u,v = pts[(i+1)%5]
        areas = [(u-s)*(z-t)-(v-t)*(w-s) for j,(w,z) in enumerate(pts)
                 if j not in (i,(i+1)%5)]
        assert all(set(p)=={"b"} for p in areas)
        bounds.append(min(p["b"] for p in areas))
    assert min(bounds)>0
    print("edge minima / b",bounds)
    for h in (1,3,7,20):
        g = quartic.at(y=y,b=h)
        f = F(x,8,h,h)
        print("F ascending", [f.get("x"*i,0) for i in range(9)])
        print("b",h,"f ascending",[g.get("y"*i,0) for i in range(5)])
        lo,hi = {1:(0,1),3:(1,2),7:(1,2),20:(-1,-1)}[h]
        assert derivative(lo,h,-1 if h==20 else 1)[1]<0<derivative(hi,h,1)[0]
        if h in (3,7):
            # Divide in the centered variable y and substitute back.
            m,n = (7,1) if h==3 else (125,3)
            rem,co = g,Poly()
            for i in range(4,0,-1):
                term = rem.coef(y=i).div(n)*y**(i-1)
                co += term
                rem -= term*(n*y-m)
            assert not rem
            six = co.at(y=(x-4)**2)
            assert six*(n*(x-4)**2-m)==f
            print("sextic ascending",[six.get("x"*i,0) for i in range(7)])
            certify(six,7 if h==3 else 17)
        if h==1:
            certify(f,7)
            vals = [(-g.at(y=i).get("",0))%7 for i in range(7)]
            assert all(vals) and g["yyyy"]%7
            print("-f mod 7 values",vals)
            assert 4*8**2>65 and 4>2  # g(0)<0, 1/sqrt(2)>1/2
        if h==3:
            assert not g.at(y=7) and 2**2<7<3**2
            assert 4**2-7==9 and 4*(8-2*isqrt(9))==8
            assert 4*9-8**2<0
        if h==7:
            assert g==(3*y-125)*(-5*y**3-607*y*y-55087*y+419627)
            assert isqrt(375)**2!=375 and 125>3*9
            assert 25<32 and 53<8**2 and 85>9**2 and 6+3>8
        if h==20:
            assert 401>20**2 and 481>21**2 and 7+60<70


if __name__=="__main__":
    exhaustive(*identities(matrix()))
    arithmetic()
    examples()
    print("PASS")
