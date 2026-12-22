"""Independent exact checks for the prime bounds. Python 3 and SymPy. No Lean imports."""
from itertools import product
from math import gcd
from fractions import Fraction

import sympy as sp


def require(ok, context):
    if not ok:
        raise ValueError(context)


def F(x):
    return x*x+x+1


def polynomials():
    a, s, p, d, b, B, k, x = sp.symbols("a s p d b B k x")
    q, A, U = k*p-1, a*(s-1), 1+B*a*a+b*a
    H = 1 + B*A*A-b*A
    c = a**2-10-10*x-5*x*x-x**3
    m,n,u,r,v = sp.symbols("m n u r v")
    identities = {
        "return via p squared": F(p)**2+d*F(p)+(u+1)*d*d
                -(p*p*(p*p+2*p+3+d)+p*(2+d)+1+d+(u+1)*d*d),
        "return constant": p*p+9*d*d-6*p*d-(p-3*d)**2,
        "shift at p": p*p+p+u+1-(F(p)+u),
        "shift at p^2": p**4+(2*u+1)*p*p+(u+1)**2-(F(p)+u)*(p*p-p+1+u),
        "cancel q and p^2": r*u*(r+1)*p*p*v-p*p*r*(r*u+u)*v,
        "linear overlap": A*(r+1)-(A*r+1)-(A-1),
        "two-square separation": (p+1)**2-F(p)-1-(p-1),
        "square": F(p*p) - F(p)*(p*p-p+1),
        "q": q*q+(k+2)*q+F(k)-k*k*F(p),
        "pq": (p*q)**2+(k-1)*p*q+F(k)-F(p)*(q*q-k*q+k*k),
        "eliminate": A*A*(d*d+b*d+B)-(A*d+1)*(A*d-1+b*A)-H,
        "lift": H+2*s*U-U-s*(b*a+2)-s*s*B*a*a,
        "fifth / x": (x+1)**5+x*a-1-(x*a)**2-x*(a+5-x*c),
        "fifth mod x^2": a+5-15*x-x*x*(c*(a-5)-10-5*x-x*x)
                         -(1+x*(a-5))*(a+5-x*c),
        "near product": (x+m+n+m*n)*x-(x+m)*(x+n)-m*n*(x-1),
        "near geometric": s*(d-a)-(d-1)-((s-1)*d-(s*a-1)),
        "quartic threshold": (s-7*x)*(s+2*x)+7*x*x-(s*s-5*x*s-7*x*x),
        "cubic threshold": (s-4*a)*(s+a)+a*a-(s*s-3*a*s-3*a*a),
    }
    for name, diff in identities.items():
        require(sp.expand(diff) == 0, name)
    print("Polynomial identities:", len(identities))


def weights():
    # Capitals are formal logarithms. B=log(2), W=log(w), T=log(R), S=log(sigma(R)).
    # M below denotes log of the unused cofactor, Q the Euler prime's log.
    # Check exact identities of slacks, using only nonnegative integer multipliers.
    B,W,P,Y,Q,T,S,G,K,A = sp.symbols("B W P Y Q T S G K A")
    checks = []

    def cert(name, target, *terms):
        total = 0
        for coeff, slack in terms:
            require(isinstance(coeff, int) and coeff >= 0, name)
            total += coeff*slack
        require(sp.expand(target-total) == 0, name)
        checks.append(name)

    M,L,J,V,U = sp.symbols("M L J V U")
    n = 2*P+Q+T
    gap = 32*B+4*M-W
    cert("three stages", gap, (2,8*B+M-L), (1,8*B+M+L-J), (1,8*B+M+L+J-W))
    cert("one supplier stage", gap, (1,8*B+M-L), (1,8*B+M+L-W), (16,B),(2,M))
    cert("no supplier stage", gap, (1,8*B+M-W), (24,B),(3,M))
    # S=2P+V+U, where V is log(product of the selected remaining factors).
    keep = 12*B+3*S-G-6*P-2*M
    cert("retain M^2",keep.subs(S,2*P+V+U), (1,12*B+3*V+M-G), (3,U-M))
    core = 16*B+3*n-16*W-2*M
    cert("p does not divide q+1",core,(1,keep),(1,B+Q+G-2*P),
         (3,B+T-S),(14,P-W),(2,Q-W))
    cert("combine at the same M",3*(22*B+2*n-11*W), (2,core),(1,gap),(2,B))
    linked = 25*B+4*n-22*W
    cert("linked p,q",linked,(1,16*B+4*K+4*S-G-4*P-4*Q),
         (4,B+Q-P-K),(4,B+T-S),(1,B+G-2*P),(18,P-W),(4,Q-W))
    cert("linked conclusion",2*(22*B+2*n-11*W),(1,linked),(19,B))
    cert("p^2 divides q+1",6*B+n-6*W,(2,B+Q-2*P),(1,B+T-Q),(6,P-W),(3,B))
    n2 = 2*P+2*Y+T
    cert("two squares",6*B+n2-6*W,(1,5*B+3*Y-4*P),(1,B+T-Y),(6,P-W))
    cert("easy cases",22*B+2*n-11*W,(2,6*B+n-6*W),(10,B),(1,W))
    # New pair and triple estimates. Z=log(N), Y<P<Q are logs of a<b<c.
    Z,I = sp.symbols("Z I")
    cube = 3*B+Z-3*Q
    cert("linear Euler component", cube.subs(Z,Q+I+M),
         (1,B+G+M-Q),(1,B+A-G),(1,B+I-A-Q))
    cert("single selected component", 16*B+2*M-W,
         (1,8*B+M-L),(1,8*B+M+L-W))
    cert("shifted coefficient K", 24*B+4*U-16*B-8*K,(4,2*B+U-2*K))
    shift = 33*B+4*Z-10*P-8*Q
    cert("shifted modulus",shift.subs(Z,n),
         (1,24*B+4*U+4*S-G-8*P),(1,B+G-2*P),(4,B+T-S),(4,B+2*P-Q-U))
    p2 = 22*B+2*Z-11*P
    pair = 60*B+7*Z-15*(P+Q)
    cert("q divides F(p)",26*pair,(45,shift),(30,B+2*P-Q),(45,B),(2,Z))
    outside = 18*B+2*Z-5*P-4*Q
    cert("q divides S",outside.subs(Z,n),(1,16*B+2*S-P-2*Q),(2,B+T-S))
    cert("external supplier",pair,(3,outside),(1,cube),(3,B))
    cert("q at least squared",44*pair,(60,p2),(165,B+Z-4*Q),(1155,B),(23,Z))
    cert("p at least fourth",24*pair,(45,B+Z-8*P),(120,cube),(1035,B),(3,Z))

    total = Y+P+Q
    triple = 48*B+5*Z-9*total
    lower = 8*B+Z-3*Y-P-2*Q
    high = 8*B+Z-5*Y-2*P-Q
    cert("three removed c squared",lower,(1,8*B+T-Y),(1,Z-2*Y-P-2*Q-T))
    cert("three removed fourth",high,(1,8*B+T-Y),(1,Z-4*Y-2*P-Q-T))
    cert("triple c squared",55*triple,(165,lower),(15,p2),(11,pair),(330,B),(3,Z))
    cert("triple fourth",75*triple,(135,high),(45,cube),(27,pair),(765,B),(6,Z))
    n3 = 2*Y+2*P+Q+T
    cert("triple c divides S",2*triple,(9,B+Z-2*total),(87,B),(1,Z))
    cert("c divides S input",(B+Z-2*total).subs(Z,n3),(1,B+T-S),(1,S-Q))
    forced = 18*B+2*Z-5*Y-6*P-2*Q
    cert("b supplied outside",forced.subs(Z,n3),(1,16*B+2*S-Y-2*P),(2,B+T-S))
    cert("triple critical branch",5*triple,(9,forced),(12,B+2*P-Q),(1,pair),(6,B))
    # Refined triple proof. Here V = log(sigma(R)/b).
    cost = 8*B+2*Y+V-Q
    ret = 182*B+19*Z-35*total
    cert("return through the whole square", ret, (19,B+Z-2*Y-3*P-Q-V),
         (11,B+2*P-Q), (5,cost), (7,16*B+2*V-Y))
    cert("c supplied by a",79*B+8*Z-15*total,(4,forced),(7,B+2*Y-Q),(9,P-Y))
    sharp = 400*B+41*Z-75*total
    cert("two squares",7*sharp,(15,185*B+19*Z-35*total),(25,B),(2,Z))
    cert("high exponent",sharp,(15,high),(5,cube),(3,pair),(85,B))
    middle = 33*B+5*Z-12*total+7*P
    cert("linear middle",middle,(4,lower),(1,B+Z-P-4*Q))
    cert("linear middle with P2",517*B+69*Z-132*total,(11,middle),(7,p2))
    cert("5/9 corollary",25*triple, (3,sharp),(2,Z))
    # Section 8 compares exponents up to absolute constants.
    cert("earlier triple",22*Z-40*total,(11,2*Z-5*Y-6*P-2*Q),(5,3*Y-Q),(13,2*P-Q))
    cert("earlier pair",21*Z-44*(P+Q),(3,7*Z-18*P-13*Q),(5,2*P-Q))
    cert("earlier high case",7*Z-4*(3*P+4*Q),(1,7*Z-18*P-13*Q),(3,2*P-Q))
    require(Fraction(11,20)-Fraction(41,75) == Fraction(1,300), "indirect triple")
    require(Fraction(21,44)-Fraction(7,15) == Fraction(7,660), "indirect pair")
    require(Fraction(14,25)-Fraction(41,75) == Fraction(1,75), "sharp saving")
    require(16**75 <= 2**400 and 4**231 < 24576**11 * (2**400)**2, "all crossovers")
    require(Fraction(12,25)-Fraction(7,15) == Fraction(1,75), "pair saving")
    require(Fraction(14,25)-Fraction(5,9) == Fraction(1,225), "triple saving")
    require(2**300 < (2**11*3*1536**3)**3 * 2**167, "pair crossover")
    require(2**1200 < 5**225 * 2**678, "triple crossover")
    require(2**1200*100**225 < 481**225 * 2**700, "triple decimal crossover")
    require(Fraction(4,21)-Fraction(2,11) == Fraction(2,231), "Taylor saving")
    require(Fraction(1,5)-Fraction(2,11) == Fraction(1,55), "Zelinsky saving")
    require(4**231 < 24576**11 * (2**151)**2, "Taylor crossover")
    require(4**55 == 2**11 * (2**99), "Zelinsky crossover")
    require(3**4-1 == 80 and 160 <= 2**8, "abundancy constants")
    print("Exact slack identities:",len(checks),"| exponent savings vs Taylor: 2/231, 1/75, 1/75")


def assignments():
    # Distribute the two required valuations among up to four components.
    # Sufficiently large valuations can be truncated at the requested exponent.
    count = 0
    for length in range(1,5):
        for same in [True,False]:
            for factors in product(range(3) if same else range(4),repeat=length):
                slots = [[a,0] if same else [a % 2,a//2] for a in factors]
                needs = [0,0] if same else [0,1]
                if any(sum(v[i] for v in slots) < needs.count(i) for i in set(needs)):
                    continue
                removed = {}
                for i in needs:
                    k = next(k for k,v in enumerate(slots) if v[i])
                    slots[k][i] -= 1
                    removed.setdefault(k,[0,0])[i] += 1
                allowed = {(1,0),(2,0)} if same else {(1,0),(0,1),(1,1)}
                require(1 <= len(removed) <= 2 and all(tuple(v) in allowed for v in removed.values()),factors)
                require(sum(y for _,y in removed.values()) == (0 if same else 1), factors)
                count += 1
    print("Supply assignments up to four components:",count)


def product_checks():
    from math import isqrt
    linear = shifted = 0
    for s in sp.primerange(3, 80):
        for e in range(1, 9):
            z = (s**(e+1)-1)//(s-1)
            for q in sp.factorint(z):
                require(gcd(q+1,s**e) <= 2*(z//q), (q,s,e))
                linear += 1
            for p in sp.factorint(z):
                if p == 2:
                    continue
                for u in range(1,65):
                    K = isqrt(u)+1
                    require(u+1 <= K*K <= 4*u, u)
                    g = gcd(F(p)+u, s**e)
                    for d,scale in ((p,K),(p*p,K*K)):
                        if z % d == 0:
                            require(g <= 256*(scale*(z//d))**4, (p,s,e,u,d))
                            shifted += 1
    require(linear > 0 and shifted > 0, "empty sample")
    print("Linear and shifted-modulus regression checks:",linear,shifted)


def small_checks():
    # Regression only. The universal arguments are in the proof and Lean sources.
    n = 0
    for s in sp.primerange(3, 100):
        z = 1
        for e in range(1, 13):
            z = z*s+1
            for p in sp.primerange(3, 300):
                g = gcd(s**e,F(p))
                for d in (p,p*p):
                    if z % d == 0:
                        require(g <= 64*(z//d)**3, (s,e,p,d))
                        n += 1
                for k in range(2,22,2):
                    q = k*p-1
                    for d in (q,p*q):
                        if z % d == 0:
                            require(g <= 256*(k*(z//d))**4, (s,e,p,k,d))
                            n += 1
    require(n > 0, n)
    print("Small-input regression checks:", n)


if __name__ == "__main__":
    print("SymPy", sp.__version__)
    polynomials()
    weights()
    assignments()
    small_checks()
    product_checks()
    print("PASS")
