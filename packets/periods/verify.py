"""Exact finite tests for endpoint projections and obstructions to extending them."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt, prod
from pathlib import Path
import hashlib
import json
import sys

BOUND = 193

def need(ok, msg):
    if not ok:
        print("VIOLATION:", msg)
        raise SystemExit(10)

def prime(x):
    return x >= 2 and all(x % a for a in range(2,isqrt(x)+1))

def potential(x, r):
    return int(x.numerator % r != 0)

def test_cover(p, periods):
    need(all(prime(r) and r<p for r in periods), "bad period")
    for a in range(2,p):
        r = next((r for r in periods if a%r==0),None)
        need(r is not None, f"uncovered numerator {a} at p={p}")
        for z in [Q(0), Q(1,r), Q(2,7), Q(1,r*r), Q(-13,p)]:
            need(potential(z+Q(a,p),r)==potential(z,r),"periodic action")

def shell(L,d,b,periods):
    # One b-cube, plus the complementary unit cells, in [0,L)^d.
    def weight(v,s):
        return prod(potential(Q(i+s,L),r)-potential(Q(i,L),r)
                    for i,r in zip(v,periods))*Q(s,L)**(d-len(periods))
    big = weight([0]*d,b)
    small = sum(weight(v,1) for v in product(range(L),repeat=d) if max(v)>=b)
    need(big+small==1, "shell tensor sum")
    need(L**d-b**d+1 >= L**(d-len(periods)) or big!=0, "shell survivor count")
    return L**d-b**d+1

def target_test(p, d, b):
    # Outer L=p+1, one p-cube at diagonal offset b, all other cells unit.
    L = p+1
    periods = [L]
    def marker(x):
        return int(x % L != b)
    def weight(x,s):
        return (marker(x+s)-marker(x))*s**(d-1)
    target = weight(b,p)
    others = sum(weight(v[0],1) for v in product(range(L),repeat=d)
                 if any(not b <= x < b+p for x in v))
    need(weight(0,L)==0 and target==-others and abs(target)==p**(d-1),
         "distinguished p-cube")
    need(p**(d-len(periods)) <= L**d-p**d+1,"target lower bound")
    hidden = Q(2**d-1,2**(d-1))
    need(hidden>=1 and (2**d-1+p**d)%p!=1,"hidden refinement")
    print("hidden mass",hidden,format(float(hidden),".6f"))


def check_criterion(n):
    a = 2**n-1
    # Finite grids of arities through n+1 and auxiliary corner merges.
    increments = {j**n-1 for j in range(2,n+2)}
    increments.update(L**n-b**n for L in range(3,n+2) for b in range(2,L))
    for B in sorted(increments):
        usable = [x for x in increments if x<=B]
        obstruction = [p for p in range(2,a+1)
                       if prime(p) and a%p==0 and all(x%p==0 for x in usable)]
        if obstruction:
            continue
        residues = {0:0}
        for x in usable:
            old = residues
            residues = {(r+j*x)%a: w+j*x for r,w in old.items() for j in range(a)}
        need(len(residues)==a and max(residues.values())<2**n*B**2,
             "residue conductor bound")
        break
    need(not obstruction,"no successful grid family")
    print("first tested collective threshold",n,B)


def main():
    if "--fault" in sys.argv:
        test_cover(5,[2])
        raise SystemExit("missed missing period")
    if "--self-test" in sys.argv:
        try:
            test_cover(5,[2])
        except SystemExit as exc:
            if exc.code!=10:
                raise
        else:
            raise SystemExit("missed missing period")
        test_cover(5,[2,3])
        print("CONTROL_OK")
        return
    for p in range(3,BOUND+1):
        if prime(p):
            periods = [r for r in range(2,p) if prime(r)]
            test_cover(p,periods)
            ratio = Q(p-1-len(periods),p-1)
            print("p, normalized exponent",p,ratio,format(float(ratio),".6f"))
    for p in [3,5]:
        periods = [r for r in range(2,p) if prime(r)]
        for b in range(2,p):
            shell(p,p-1,b,periods)
        for b in (0,1):
            target_test(p,p-1,b)
        # p-unit outer size, and a p-divisible numerator
        k = shell(p+1,p-1,p,[p])
        need(k%p!=1,"p-unit outer example")
        # No 1/p lengths in a p-divisible grid of size 2p with a merged q-cube
        q = next(a for a in range(p+1,2*p) if prime(a))
        k = shell(2*p,p-1,q,periods)
        need(k%p!=1 and Q(q,2*p).numerator==q,"large prime survives")
    # Grid substitutions of arities below p preserve the count residue.
    for p in range(3,BOUND+1):
        if prime(p):
            k = 1
            for b in range(2,p):
                k += b**(p-1)-1
                need(k%p==1,"small grid recursion")
    for n in range(1,8):
        check_criterion(n)
    if "--constants" in sys.argv:
        data = {"script":"verify.py","script_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                "constants":{"bound":str(BOUND)}}
        Path(__file__).with_name("constants.json").write_text(json.dumps(data,indent=2)+"\n")
    print("PASS")

if __name__=="__main__":
    main()
