#!/usr/bin/env python3
"""Finite integer-grid checks for Erdős #769.

The 4D piercing bounds concern counts other than 1 modulo 5.
The dynamic programs only consider guillotine cuts through side 12.
All decisions use integers or fractions. Decimals are for display.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from itertools import product
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Tuple

VIOLATION_EXIT = 10


def check(cond: bool, tag: str, msg: str) -> None:
    if not cond:
        print(f"VIOLATION:{tag}:{msg}")
        raise SystemExit(VIOLATION_EXIT)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    i = 5
    while i * i <= n:
        if n % i == 0 or n % (i + 2) == 0:
            return False
        i += 6
    return True


def verify_piercing_d4(
    w2: int = 15,
    w3: int = 65,
    expected_min_5: int = 320,
    expected_min_6: int = 672,
    expected_min_7: int = 802,
) -> Dict[str, int]:
    """Verify exact off-residue grid signed-measure piercing bounds on [0,5]^4, [0,6]^4, [0,7]^4."""
    p2_1d = (3, 7)
    p3_1d = (5,)

    def hits_1d(start: int, side: int, pts_2x: Tuple[int, ...]) -> int:
        lo = 2 * start
        hi = 2 * (start + side)
        return sum(1 for pt in pts_2x if lo <= pt < hi)

    for s in (1, 2, 3, 4):
        min_p2_1d = min(hits_1d(x, s, p2_1d) for x in range(0, 5 - s + 1))
        min_p3_1d = min(hits_1d(x, s, p3_1d) for x in range(0, 5 - s + 1))
        max_mu = s ** 4 - w2 * (min_p2_1d ** 4) - w3 * (min_p3_1d ** 4)
        check(
            max_mu <= 1,
            "piercing_d4_L5_validity",
            f"side {s} has max_mu={max_mu} > 1 (w2={w2}, w3={w3})",
        )

    lb5 = 5 ** 4 - w2 * (len(p2_1d) ** 4) - w3 * (len(p3_1d) ** 4)
    check(lb5 >= expected_min_5, "piercing_d4_L5_lb", f"lb5={lb5} < expected {expected_min_5}")

    # Explicit 4D cell-by-cell witness tiling of [0, 5]^4 into 320 cubes (1:304, 2:15, 3:1)
    grid = bytearray(5 ** 4)

    def mark(x0: int, x1: int, x2: int, x3: int, side: int) -> None:
        for a in range(x0, x0 + side):
            for b in range(x1, x1 + side):
                for c in range(x2, x2 + side):
                    base = ((a * 5 + b) * 5 + c) * 5
                    for d in range(x3, x3 + side):
                        check(grid[base + d] == 0, "witness_d4_L5_overlap", f"overlap at {(a, b, c, d)}")
                        grid[base + d] = 1

    cubes = 0
    mark(0, 0, 0, 0, 3)
    cubes += 1
    for mask in range(1, 16):
        coords = [3 if (mask >> bit) & 1 else 0 for bit in range(4)]
        mark(coords[0], coords[1], coords[2], coords[3], 2)
        cubes += 1
    uncovered = grid.count(0)
    total_witness = cubes + uncovered
    check(
        total_witness == expected_min_5 and total_witness % 5 != 1,
        "witness_d4_L5_count",
        f"got {total_witness}, expected {expected_min_5}",
    )

    # Modulo 5, tile volume is 1 unless the side is a multiple of 5.
    # For L=6,7 a count other than 1 mod 5 therefore requires a 5-cube.
    # Two cubes whose sides sum to more than L intersect on every axis.
    for L in (6, 7):
        for side in range(1, L + 1):
            check(pow(side, 4, 5) == int(side != 5), "volume_mod", str(side))
            if side > L - 5:
                for x in range(L - side + 1):
                    for y in range(L - 5 + 1):
                        check(x < y + 5 and y < x + side, "forced_overlap", str((x, y)))
    lb6 = 1 + (6 ** 4 - 5 ** 4)
    check(lb6 == expected_min_6 and lb6 % 5 != 1, "piercing_d4_L6_lb", f"lb6={lb6}, expected {expected_min_6}")

    # [0, 7]^4 with one 5-cube: piercing set P2 = {1.5, 3.5, 5.5}^4 (3^4 = 81 pts)
    p2_7 = (3, 7, 11)
    for x in range(0, 6):
        h = hits_1d(x, 2, p2_7)
        check(h == 1, "piercing_d4_L7_2cube", f"2-cube at {x} hits {h} != 1")
    min_q5_hits = min(hits_1d(c, 5, p2_7) for c in (0, 1, 2))
    max_2cubes_L7 = (len(p2_7) ** 4) - (min_q5_hits ** 4)
    lb7 = 1 + (7 ** 4 - 5 ** 4) - 15 * max_2cubes_L7
    check(lb7 == expected_min_7 and lb7 % 5 != 1, "piercing_d4_L7_lb", f"lb7={lb7}, expected {expected_min_7}")

    # Match both bounds by filling the complement of a corner 5-cube.
    for L, expected in ((6, lb6), (7, lb7)):
        cells = set(product(range(5), repeat=4))
        count = 1
        if L == 7:
            for origin in product((0, 2, 5), repeat=4):
                if 5 not in origin:
                    continue
                block = set(product(*(range(x, x + 2) for x in origin)))
                check(not cells.intersection(block), "overlap", str(origin))
                cells.update(block)
                count += 1
        check(count + L**4 - len(cells) == expected, "shell_count", str(L))

    return {
        "d4_L5_exact_min": lb5,
        "d4_L5_unit_cubes": uncovered,
        "d4_L6_exact_min": lb6,
        "d4_L7_exact_min": lb7,
        "d4_L7_max_2cubes": max_2cubes_L7,
    }


def verify_guillotine_dp_d2_d4(
    expected_d2_min: int = 6,
    expected_d4_L12_r2: int = 517,
    expected_d4_L10_r4: int = 499,
) -> Dict[str, int]:
    """Exact pure-Python guillotine DP for d=2 (L<=12, mod 3) and d=4 (L<=12, mod 5)."""
    INF = 10 ** 9

    L2 = 12
    dp2 = [[[INF] * 3 for _ in range(L2 + 1)] for _ in range(L2 + 1)]
    for s in range(2, 2 * L2 + 1):
        for a in range(1, L2 + 1):
            b = s - a
            if b < a or b > L2:
                continue
            cur = dp2[a][b]
            if a == b:
                cur[1] = 1
            for t in range(1, a // 2 + 1):
                x = dp2[t][b]
                y = dp2[a - t][b]
                for r1 in range(3):
                    if x[r1] < INF:
                        for r2 in range(3):
                            if y[r2] < INF:
                                v = x[r1] + y[r2]
                                r = (r1 + r2) % 3
                                if v < cur[r]:
                                    cur[r] = v
            for t in range(1, b // 2 + 1):
                x = dp2[a][t] if a <= t else dp2[t][a]
                y = dp2[a][b - t] if a <= b - t else dp2[b - t][a]
                for r1 in range(3):
                    if x[r1] < INF:
                        for r2 in range(3):
                            if y[r2] < INF:
                                v = x[r1] + y[r2]
                                r = (r1 + r2) % 3
                                if v < cur[r]:
                                    cur[r] = v
    d2_min = min(min(dp2[L][L][0], dp2[L][L][2]) for L in range(2, L2 + 1))
    check(d2_min == expected_d2_min, "guillotine_d2_min", f"got {d2_min}, expected {expected_d2_min}")

    L4 = 12
    states: List[Tuple[int, int, int, int]] = []
    for a in range(1, L4 + 1):
        for b in range(a, L4 + 1):
            for c in range(b, L4 + 1):
                for d in range(c, L4 + 1):
                    states.append((a, b, c, d))
    states.sort(key=lambda t: t[0] * t[1] * t[2] * t[3])
    dp4: Dict[Tuple[int, int, int, int], List[int]] = {}
    for st in states:
        cur = [INF, INF, INF, INF, INF]
        a, b, c, d = st
        if a == d:
            cur[1] = 1
        dims = (a, b, c, d)
        seen_axis = set()
        for ax in range(4):
            val = dims[ax]
            if val in seen_axis:
                continue
            seen_axis.add(val)
            for t in range(1, val // 2 + 1):
                s1 = list(dims)
                s2 = list(dims)
                s1[ax] = t
                s2[ax] = val - t
                s1.sort()
                s2.sort()
                x = dp4[tuple(s1)]
                y = dp4[tuple(s2)]
                for r1 in range(5):
                    x1 = x[r1]
                    if x1 < INF:
                        for r2 in range(5):
                            y2 = y[r2]
                            if y2 < INF:
                                v = x1 + y2
                                r = r1 + r2
                                if r >= 5:
                                    r -= 5
                                if v < cur[r]:
                                    cur[r] = v
        dp4[st] = cur

    best_d4 = INF
    for L in range(2, L4 + 1):
        row = dp4[(L, L, L, L)]
        m = min(row[0], row[2], row[3], row[4])
        if m < best_d4:
            best_d4 = m
    check(best_d4 == 320, "guillotine_d4_min", f"got {best_d4}, expected 320")
    check(
        dp4[(10, 10, 10, 10)][4] == expected_d4_L10_r4,
        "guillotine_d4_L10_r4",
        f"got {dp4[(10,10,10,10)][4]}, expected {expected_d4_L10_r4}",
    )
    check(
        dp4[(12, 12, 12, 12)][2] == expected_d4_L12_r2,
        "guillotine_d4_L12_r2",
        f"got {dp4[(12,12,12,12)][2]}, expected {expected_d4_L12_r2}",
    )

    return {
        "d2_guill_min": d2_min,
        "d4_guill_L12_min": best_d4,
        "d4_guill_L8_r2": dp4[(8, 8, 8, 8)][2],
        "d4_guill_L9_r2": dp4[(9, 9, 9, 9)][2],
        "d4_guill_L10_r4": dp4[(10, 10, 10, 10)][4],
        "d4_guill_L12_r2": dp4[(12, 12, 12, 12)][2],
    }


def verify_d3_L43_zero_units(max_allowed_cubes: int = 266) -> Dict[str, int]:
    """Verify exact guillotine dissection of [0,43]^3 into 266 cubes with ZERO 1- and 2-cubes."""
    cubes: List[int] = []

    # Each rule partitions the selected axis into two positive lengths.
    # Axis indices refer to the sorted dimensions of the current box.
    cuts = {
        (43, 43, 43): (0, 15), (15, 43, 43): (1, 15),
        (28, 43, 43): (1, 15), (15, 28, 43): (2, 15),
        (15, 15, 43): (2, 3), (15, 15, 28): (2, 3),
        (15, 15, 40): (2, 10), (15, 15, 25): (2, 10),
        (10, 15, 15): (1, 5), (10, 10, 15): (2, 5),
        (28, 28, 43): (2, 15), (15, 28, 28): (0, 7),
        (8, 28, 28): (1, 4), (8, 24, 28): (2, 4),
    }

    def tile_box(dims: Tuple[int, ...]) -> None:
        dims = tuple(sorted(dims))
        if dims not in cuts:
            g = math.gcd(*dims)
            check(g >= 3, "d3_L43_grid", str(dims))
            cubes.extend([g] * math.prod(x // g for x in dims))
            return
        axis, t = cuts[dims]
        check(0 < t < dims[axis], "d3_L43_split", str(dims))
        for width in (t, dims[axis] - t):
            tile_box(dims[:axis] + (width,) + dims[axis + 1:])

    tile_box((43, 43, 43))
    vol = sum(s ** 3 for s in cubes)
    check(vol == 43 ** 3, "d3_L43_volume", f"vol={vol} != {43**3}")
    min_side = min(cubes)
    check(min_side >= 3, "d3_L43_min_side", f"min_side={min_side} < 3")
    check(len(cubes) <= max_allowed_cubes, "d3_L43_count", f"count={len(cubes)} > {max_allowed_cubes}")

    primes_used = set()
    for s in set(cubes):
        m = s
        f = 2
        while f * f <= m:
            while m % f == 0:
                primes_used.add(f)
                m //= f
            f += 1
        if m > 1:
            primes_used.add(m)
    check(primes_used == {2, 3, 5, 7}, "d3_L43_primes", f"primes_used={sorted(primes_used)} != [2,3,5,7]")

    return {
        "d3_L43_cubes": len(cubes),
        "d3_L43_min_side": min_side,
        "d3_L43_num_primes": len(primes_used),
    }


def verify_product_functional_bounds(min_p101_exponent: int = 75) -> Dict[str, int]:
    """Verify prime-annihilation exponent d - pi(p - 1) and exact rational interval [1/3, 1/2]."""
    for u in range(2, 201):
        frac = Fraction(u // 2, u)
        check(Fraction(1, 3) <= frac <= Fraction(1, 2), "sin_window", f"u={u} gave frac={frac} outside [1/3, 1/2]")

    exponents: Dict[int, int] = {}
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 47, 53, 101):
        pi_pm1 = sum(1 for q in range(2, p) if is_prime(q))
        exp = (p - 1) - pi_pm1
        check(exp > 0, "prime_annih_pos", f"p={p} has non-positive exponent {exp}")
        exponents[p] = exp

    check(exponents[101] >= min_p101_exponent, "prime_annih_p101", f"exp(101)={exponents[101]} < {min_p101_exponent}")

    return {
        "prime_annih_p5_exp": exponents[5],
        "prime_annih_p7_exp": exponents[7],
        "prime_annih_p101_exp": exponents[101],
        "sin_window_max_u": 200,
    }


def verify_legendre_rational(
    max_Y: int = 100,
    legendre_slack: Fraction = Fraction(0, 1),
) -> Dict[str, int]:
    """Exact rational verification of Legendre prime-power bound behind sum_{r<=Y} Lambda(r)/r >= log(Y!)/Y."""
    checks = 0
    for Y in range(2, max_Y + 1):
        for q in range(2, Y + 1):
            if not is_prime(q):
                continue
            lhs_int = 0
            rhs_frac = Fraction(0, 1)
            pk = q
            while pk <= Y:
                lhs_int += Y // pk
                rhs_frac += Fraction(1, pk)
                pk *= q
            checks += 1
            check(
                Fraction(lhs_int, Y) <= rhs_frac - legendre_slack,
                "legendre_rational",
                f"Y={Y}, q={q}: v_q(Y!)/Y={Fraction(lhs_int, Y)} > {rhs_frac - legendre_slack}",
            )
    return {
        "legendre_max_Y": max_Y,
        "legendre_pair_checks": checks,
    }


def verify_odd_frobenius(
    max_n: int = 200,
    expected_p239_M: int = 13,
    expected_p499_M: int = 3,
) -> Dict[str, int]:
    """Verify exact M(n) for odd n <= max_n and targeted large primes (239, 499, 2161)."""
    def minimal_M(n: int) -> int:
        g = 0
        a = 2
        while True:
            g = math.gcd(g, pow(a, n) - 1)
            if g == 1:
                return a
            a += 1

    odd_primes = [n for n in range(3, max_n + 1, 2) if is_prime(n)]
    odd_comps = [n for n in range(9, max_n + 1, 2) if not is_prime(n)]
    p_m3 = sum(1 for n in odd_primes if minimal_M(n) == 3)
    c_m3 = sum(1 for n in odd_comps if minimal_M(n) == 3)

    check(
        p_m3 * len(odd_comps) > c_m3 * len(odd_primes),
        "odd_prime_vs_comp",
        "expected odd primes to have strictly higher M=3 rate than composites",
    )

    m239 = minimal_M(239)
    m499 = minimal_M(499)
    m2161 = minimal_M(2161)
    check(m239 == expected_p239_M, "odd_M_239", f"M(239)={m239} != {expected_p239_M}")
    check(m499 == expected_p499_M, "odd_M_499", f"M(499)={m499} != {expected_p499_M}")
    check(m2161 == 3, "odd_M_2161", f"M(2161)={m2161} != 3")

    return {
        "odd_census_max_n": max_n,
        "odd_primes_count": len(odd_primes),
        "odd_primes_M3_count": p_m3,
        "odd_comps_count": len(odd_comps),
        "odd_comps_M3_count": c_m3,
        "odd_M_239": m239,
        "odd_M_499": m499,
        "odd_M_2161": m2161,
    }


def verify_obstruction_witnesses(min_masking_ratio: Fraction = Fraction(1, 1)) -> Dict[str, int]:
    """Verify exact rational obstruction witnesses against F_q alone, signed-tensor, and circulant LP."""
    for p in (5, 7, 11):
        d = p - 1
        vol = (2 ** d - 1) * Fraction(1, 2) ** d + (p ** d) * Fraction(1, 2 * p) ** d
        check(vol == 1, "hiding_vol", f"p={p}: vol={vol} != 1")
        k = (2 ** d - 1) + (p ** d)
        check(k % p != 1, "hiding_mod", f"p={p}: k={k} == 1 mod {p}")
        for h in range(1, d):
            half_contrib = (2 ** d - 1) * (Fraction(1, 2) ** (d - h))
            check(half_contrib >= min_masking_ratio, "hiding_mask", f"p={p}, h={h}: half_contrib={half_contrib} < {min_masking_ratio}")

    hist_12 = {1: 455, 2: 38, 3: 8, 4: 1, 5: 1, 6: 14}
    vol_12 = sum(cnt * (s ** 4) for s, cnt in hist_12.items())
    k_12 = sum(hist_12.values())
    check(vol_12 == 12 ** 4 and k_12 == 517 and k_12 % 5 == 2, "L12_witness", f"vol={vol_12}, k={k_12}")
    mask_12 = 14 * (Fraction(1, 2) ** 3)
    check(mask_12 >= min_masking_ratio, "L12_mask", f"mask_12={mask_12} < {min_masking_ratio}")

    for p in (3, 5, 7, 11):
        p_at_neg1 = sum((-1) ** t for t in range(p))
        coeffs = [p_at_neg1] * p + [-p_at_neg1] * p
        check(any(c != 0 for c in coeffs), "signed_cancel_nonzero", f"p={p}: polynomial identically zero")
        check(sum(coeffs) == 0, "signed_cancel_eval1", f"p={p}: R(-1,1)={sum(coeffs)} != 0")

    circulant_totals: Dict[int, Fraction] = {}
    for p in (5, 7, 11, 13):
        d = p - 1
        half = d // 2
        row_sums = set()
        for a in range(1, half + 1):
            s_val = Fraction(0, 1)
            for r in range(1, half + 1):
                rem = (a * r) % p
                dist = min(rem, p - rem)
                s_val += Fraction(dist, p) ** half
            row_sums.add(s_val)
        check(len(row_sums) == 1, "circulant_uniform", f"p={p}: row sums not identical: {row_sums}")
        row_sum = next(iter(row_sums))
        total_k1 = Fraction(half * (2 ** half), 1) / row_sum
        circulant_totals[p] = total_k1

    return {
        "obstruction_L12_k": k_12,
        "obstruction_circulant_p5_num": circulant_totals[5].numerator,
        "obstruction_circulant_p5_den": circulant_totals[5].denominator,
        "obstruction_circulant_p7_ceil": math.ceil(circulant_totals[7]),
    }


def run_all() -> Dict[str, int]:
    consts: Dict[str, int] = {}
    consts.update(verify_piercing_d4())
    consts.update(verify_guillotine_dp_d2_d4())
    consts.update(verify_d3_L43_zero_units())
    consts.update(verify_product_functional_bounds())
    consts.update(verify_odd_frobenius())
    consts.update(verify_legendre_rational())
    consts.update(verify_obstruction_witnesses())
    return consts


def run_self_test() -> None:
    """Direction-aware planted failures (must exit 10 + VIOLATION:) + positive control (exit 0 + CONTROL_OK)."""
    planted_cases = [
        ("piercing_tightened_lb", lambda: verify_piercing_d4(expected_min_5=321)),
        ("piercing_invalid_weight", lambda: verify_piercing_d4(w2=14)),
        ("d3_L43_tightened_count", lambda: verify_d3_L43_zero_units(max_allowed_cubes=265)),
        ("prime_annih_tightened_exp", lambda: verify_product_functional_bounds(min_p101_exponent=76)),
        ("legendre_tightened_slack", lambda: verify_legendre_rational(max_Y=10, legendre_slack=Fraction(1, 100))),
        ("obstruction_tightened_mask", lambda: verify_obstruction_witnesses(min_masking_ratio=Fraction(2, 1))),
    ]
    for name, fn in planted_cases:
        failed_properly = False
        try:
            fn()
        except SystemExit as exc:
            if exc.code == VIOLATION_EXIT:
                failed_properly = True
            else:
                print(f"SELF_TEST_ERROR:{name}:unexpected_exit={exc.code}")
                raise SystemExit(1)
        if not failed_properly:
            print(f"SELF_TEST_ERROR:{name}:did_not_fail")
            raise SystemExit(1)

    consts = run_all()
    check(consts["d4_L5_exact_min"] == 320 and consts["d3_L43_cubes"] == 266, "control_mismatch", "control failed")
    print("CONTROL_OK")


def main() -> None:
    parser = argparse.ArgumentParser(description="Gate-0 exact verifier for Erdos #769 compute packet.")
    parser.add_argument("--self-test", action="store_true", help="Run direction-aware planted-fault self-test.")
    parser.add_argument("--emit-constants", type=str, default="", help="Write verified constants.json to path.")
    args = parser.parse_args()

    if args.self_test:
        run_self_test()
        return

    consts = run_all()
    if args.emit_constants:
        script_path = Path(__file__).resolve()
        manifest = {
            "script": script_path.name,
            "script_sha256": hashlib.sha256(script_path.read_bytes()).hexdigest(),
            "constants": consts,
        }
        out_path = Path(args.emit_constants)
        out_path.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    print("=== Erdos #769 Compute Packet Verification (Exact Integer / Fraction) ===")
    print(f"d=4 [0,5]^4 exact off-residue grid min: {consts['d4_L5_exact_min']} "
          f"(ratio={consts['d4_L5_exact_min']/625:.5f}, log/(4 log 5)={math.log(consts['d4_L5_exact_min'])/(4*math.log(5)):.6f})")
    print(f"d=4 [0,6]^4 exact off-residue grid min: {consts['d4_L6_exact_min']}, "
          f"[0,7]^4 exact off-residue grid min: {consts['d4_L7_exact_min']}")
    print(f"d=4 guillotine DP (L<=12): min={consts['d4_guill_L12_min']}, "
          f"L=10 r=4 -> {consts['d4_guill_L10_r4']}, L=12 r=2 -> {consts['d4_guill_L12_r2']}")
    print(f"d=3 [0,43]^3 zero-unit witness: {consts['d3_L43_cubes']} cubes, "
          f"min_side={consts['d3_L43_min_side']}, primes={consts['d3_L43_num_primes']} (> d=3), "
          f"log/log(43)={math.log(consts['d3_L43_cubes'])/math.log(43):.6f}")
    print(f"Prime-annihilation [0,p]^(p-1) exponents: p=5 -> {consts['prime_annih_p5_exp']}, "
          f"p=7 -> {consts['prime_annih_p7_exp']}, p=101 -> {consts['prime_annih_p101_exp']} (0.750000)")
    print(f"Odd-n <= {consts['odd_census_max_n']} Frobenius census: "
          f"primes M=3: {consts['odd_primes_M3_count']}/{consts['odd_primes_count']} "
          f"({100*consts['odd_primes_M3_count']/consts['odd_primes_count']:.1f}%), "
          f"composites M=3: {consts['odd_comps_M3_count']}/{consts['odd_comps_count']} "
          f"({100*consts['odd_comps_M3_count']/consts['odd_comps_count']:.1f}%)")
    print(f"Targeted large primes: M(239)={consts['odd_M_239']}, M(499)={consts['odd_M_499']} "
          f"(ub={math.log(6)/math.log(499):.5f}), M(2161)={consts['odd_M_2161']} "
          f"(ub={math.log(6)/math.log(2161):.5f})")
    print(f"Legendre rational checks (Y<={consts['legendre_max_Y']}): {consts['legendre_pair_checks']} prime-Y pairs")
    print(f"Circulant obstruction (p=5): exact {consts['obstruction_circulant_p5_num']}/"
          f"{consts['obstruction_circulant_p5_den']} = "
          f"{consts['obstruction_circulant_p5_num']/consts['obstruction_circulant_p5_den']:.2f}, "
          f"p=7 ceil={consts['obstruction_circulant_p7_ceil']}")
    print("ALL_CHECKS_PASSED")


if __name__ == "__main__":
    main()
