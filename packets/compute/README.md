# Finite grid checks

Run `python3 scripts/gate0.py` from the repository root. The [verifier](verify_769_compute.py) uses integers and fractions for decisions. Decimal output is for display. [Expected constants](constants.json) include the script hash.

## Exact four-dimensional counts

Restrict all tile corners and side lengths to integers in $[0,L)^4$. Among dissections with $k\not\equiv1\pmod5$, the least counts for $L=5,6,7$ are **320, 672, 802** respectively. Arbitrary grid placements are allowed. These numbers do not give the cutoff $c(4)$.

- For $L=5$, exclude the single tile. Give each box its volume minus 15 for each point of $\{1.5,3.5\}^4$ it contains and minus 65 if it contains the center. One-dimensional interval tests bound each tile’s weight by one. The total is $625-15\cdot16-65=320$. The verifier places a side-three corner cube and fifteen side-two cubes, then counts 304 uncovered unit cells.
- For $L=6,7$, fourth powers modulo five force a side-five cube. All other sides are at most $L-5$ by overlap. At six this leaves only units. At seven each side-two cube consumes one point of $\{1.5,3.5,5.5\}^4$, and the side-five cube consumes at least 16. Thus at most 65 side-two cubes fit. Placing the side-five cube at the origin and all side-two cubes with corners in $\{0,2,5\}^4$ having a coordinate five attains this bound. Unit cells fill the remainder.

## Other diagnostics

- A guillotine cut splits a box across one entire coordinate direction. Dynamic programming combines the two smaller boxes by adding their tile counts modulo $d+1$, retaining the least count per residue. For integer outer sides 2 through 12, the least counts outside residue one are 6 in dimension two and 320 in dimension four. At side 12 the least count in residue two is 517. A separate histogram check tests volume and masking only.
- An explicit recursive cut tree partitions the side-43 cube in three dimensions into 266 cubes of side at least three. Each split divides its parent exactly and each leaf is filled by a regular grid.
- Arithmetic checks cover odd exponents from 3 through 199, primes 239, 499 and 2161, prime-power sums through 100, selected prime-grid exponents, periodic cancellation and uniform residue weights. A feasible weight vector need not arise from a tiling.
- The six negative controls raise the side-five lower bound, change a piercing weight, reduce the permitted side-43 tile count, raise the prime-grid exponent, add slack to the Legendre inequality and raise the masking threshold. Each must trigger its own violation before restoration.
