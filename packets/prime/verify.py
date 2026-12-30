"""Finite diagnostics only. All acceptance tests use integers or fractions."""
from fractions import Fraction
from itertools import accumulate, product
from math import factorial, gcd, isqrt, prod
import hashlib
import json
from pathlib import Path
import sys

LIMIT = 4096
DEGREE = 10


def need(ok, label):
    if not ok:
        print("VIOLATION:", label)
        raise SystemExit(10)


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def base(n):
    for p in range(2, isqrt(n) + 1):
        if n % p == 0:
            while n % p == 0:
                n //= p
            return p if n == 1 else 1
    return n


def check_mass(y, a):
    z = y ** DEGREE
    small = prod(base(i) ** (y // i) for i in range(1, y+1))
    large = prod(base(i) ** (z // i) for i in range(1, z+1))
    need(small == factorial(y) and large == factorial(z), "Mangoldt identity")
    need(large >= y ** (a*z), "log factorial lower bound")


def count_smooth(n, m):
    good = [False, True] + [False] * (n-1)
    for i in range(2, n+1):
        good[i] = any(i % j == 0 and good[i//j] for j in range(2, min(m,i)+1))
    return [0] + list(accumulate(good[1:]))


def check_smooth(x, y, m, count):
    # Check the weighted incidence inequality after exponentiation.
    lhs = prod(base(r) ** count[x//r] for r in range(y+1, min(x,m)+1))
    need(lhs <= x ** count[x], "incidence upper")
    t = 0
    while y**t < x:
        t += 1
    if y ** DEGREE <= m:
        need(x <= factorial(t) * count[x], "density")


def check_ap(p, k):
    need(prime(p) and (p-1) % factorial(k+1) == 0, "progression")
    for j in range(1,k+1):
        q = p*j + 1
        need(q % (j+1) == 0 and j+1 < q and not prime(q), "excluded prime")
    for m in (2,3,5,9):
        h = count_smooth(k*p, m)[-1]
        if h > p:
            need(gcd(*(j**p-1 for j in range(2,m+1))) == 1, "smooth gcd")


def check_grid(d, a, b):
    # Regular grid with the origin cube refined. Check all unit cells.
    tiles = [(v,1) for v in product(range(b),repeat=d)]
    tiles.extend((tuple(i*b for i in v),b) for v in product(range(a),repeat=d) if any(v))
    need(len(tiles) == a**d+b**d-1, "substitution count")
    for x in product(range(a*b),repeat=d):
        need(sum(all(i<=j<i+s for i,j in zip(v,x)) for v,s in tiles)==1,"coverage")
    # Discrete telescoping with two arbitrary endpoint potentials.
    f = lambda i: (i*i+3*i) % 7
    g = lambda i: (i**3-i) % 11
    h = sum((f(v[0]+s)-f(v[0]))*(g(v[1]+s)-g(v[1]))*s**(d-2) for v,s in tiles)
    need(h==(f(a*b)-f(0))*(g(a*b)-g(0))*(a*b)**(d-2),"mixed weights")


def main():
    if "--fault" in sys.argv:
        check_mass(2, DEGREE)
        raise SystemExit("missed fault")
    if "--self-test" in sys.argv:
        try:
            check_mass(2, DEGREE)
        except SystemExit as exc:
            if exc.code != 10:
                raise
        else:
            raise SystemExit("missed fault")
        check_mass(2,4)
        print("CONTROL_OK")
        return
    check_mass(2,4)
    check_mass(3,4)
    for y,m in [(2,4),(2,9),(3,7),(2,1024)]:
        counts = count_smooth(LIMIT,m)
        for x in list(range(1,81)) + [127,128,129,255,256,257,1023,1024,1025,2047,2048,2049,LIMIT]:
            check_smooth(x,y,m,counts)
        ratio = Fraction(counts[-1], LIMIT)
        print("smooth",y,m,ratio,format(float(ratio),".6f"))
    for p,k in [(3,1),(7,2),(73,3),(241,4),(2161,5)]:
        check_ap(p,k)
    for d in range(2,5):
        for a,b in [(2,2),(3,2),(2,3)]:
            check_grid(d,a,b)
    for n in list(range(1,101))+[128,243,256,729,1024,2187]:
        g = gcd(2**n-1,3**n-1)
        if g>1 and (prime(n) or n in (4,8,9,16,27,81)):
            print("pair obstruction",n,g)
    need(gcd(2**11-1,3**11-1)==23,"pair reference")
    info = {"script":"verify.py","script_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "constants":{"limit":str(LIMIT),"degree":str(DEGREE)}}
    if "--constants" in sys.argv:
        Path(__file__).with_name("constants.json").write_text(json.dumps(info,indent=2)+"\n")
    print("PASS")

if __name__ == "__main__":
    main()
