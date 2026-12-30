# Erdős #769 — How slowly can the cube dissection cutoff grow?

**Partial results · Lean 4 · v0.1.0**
Nicolas Fernando Martini · [nmartini.dev@gmail.com](mailto:nmartini.dev@gmail.com)

Let $c(n)$ be the least threshold such that every integer $k\ge c(n)$ occurs as the number of tiles in a dissection of the unit $n$-cube into homothetic cubes. For every choice of these cutoffs in positive dimensions, this project proves

$$
\liminf_{n\to\infty}\frac{\log c(n)}{n\log n}=0.
$$

In fact, for each positive integer $t$ there are arbitrarily large prime dimensions $p$ with $c(p)^t\le p^{80p}$. Thus a finite limit could only be zero. **Whether the limit exists remains open here.** The proof gives neither a uniform estimate tending to zero nor a positive limit superior.

[The original problem](https://www.erdosproblems.com/769) asks for good bounds and singles out $c(n)\gg n^n$. Star Fleet Math already formalized a disproof of that lower bound. See [prior work and licensing](PRIOR_WORK.md).

## Which question is formalized?

The [upstream growth variant](https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjectures/ErdosProblems/769.lean) asks for one function $c:\mathbb N\to\mathbb N$ giving the cutoff in every positive dimension and one finite real limit of the displayed ratio. The value at zero is free. Dimension zero admits only a single tile, so it has no eventual cutoff.

[Setup](Camp/Setup.lean) retains the upstream namespace and definitions from `Cube` through `IsCutoff`. Each tile has positive real side length and lies inside the closed unit cube. Its half-open version participates in an exact, unique cover of $[0,1)^n$. A single full-size tile is allowed. The cutoff requires every count from the threshold onward and excludes its predecessor when positive.

The verifier fetches the pinned file, checks its SHA-256 and compares both the definition block and the growth proposition byte for byte. The latter is the left side of `Erdos769.growth_iff_escape`. This is a source comparison. No upstream theorem is imported or proved by that comparison.

## Reading the proofs

1. [Grid](Camp/Grid.lean) combines regular grids by replacing one tile at a time. Counts minus one add. Bounded representatives of residue classes give an eventual threshold.
2. [Density](Camp/Density.lean) proves `factorial_density`. If $y\ge2$ and a set contains the integers from one through $y^{10}$ and is closed under multiplication by them, it contains at least $x/t!$ positive integers up to $x\le y^t$. See the [weighted counting argument](packets/prime/proof.md).
3. [Prime](Camp/Prime.lean) chooses $K=t!+1$ and primes $p\equiv1\pmod{(K+1)!}$. A common prime divisor of all the small grid increments would exceed $Kp$. The density lemma would then give more than $p$ distinct $p$-th roots of unity modulo that divisor. This yields `progression_gcd` and `small_cutoff_on_primes`.
4. [Growth](Camp/Growth.lean) proves `cutoff_function_exists`, `small_growth_frequently`, `cutoff_liminf_zero` and `only_zero`.
5. [Criterion](Camp/Criterion.lean) reduces convergence to finding a function $B(n)\ge2^n$ for positive $n$ with $\log B(n)/(n\log n)\to0$. For every prime $q\mid 2^n-1$, some increment $x\le B(n)$ must satisfy $q\nmid x$ and admit a tiling with $x+1$ tiles. The tiling may depend on $q$. The theorem `cutoff_of_escape` then gives $c(n)\le B(n)^3$. Constructing such a function remains open.

### Geometric restrictions

[Boxes](Camp/Boxes.lean) proves additivity of products of endpoint differences. [Rational](Camp/Rational.lean) applies a rational linear functional on two axes to prove rationality of every side in dimension at least two. [Residue](Camp/Residue.lean) clears denominators. In dimension $p-1$ for prime $p$, the number of integral tile sides coprime to $p$ is congruent to $L^{p-1}$ modulo $p$, where $L$ is the outer side after scaling.

[Periods](Camp/Periods.lean) proves that a dissection on the prime scale $L=p$ with integral sides strictly below $p$ has at least $p^{d-\pi(p-1)}$ unit tiles when $d\ge\pi(p-1)$. [Marked](Camp/Marked.lean) gives $k-1\ge p^{d-h}$ if $h\le d$ moduli miss the marked side $A$, hit the outer side and hit every other side greater than $A/p$. These restrictions matter. For example, refining one tile in a binary grid into $p^d$ pieces leaves repeated half-size tiles. On scale $2p$, every divisor of their side $p$ also divides the outer side. See the [period tests](packets/periods/proof.md).

## Verification

Run the following in a Git checkout on Linux with Bash, Git, curl, GNU coreutils, Python 3.10+ and [elan](https://github.com/leanprover/elan). Internet access is needed for the upstream comparison and first-time dependency downloads.

```sh
./verify.sh
```

[CI](.github/workflows/verify.yml) runs the same command. It checks the file inventory, hashes, forbidden Lean constructs and upstream statement. It reruns [Gate-0](scripts/gate0.py), removes the local project build directory, builds all 11 modules, checks all nine dependency revisions and replays each project module in a separate `leanchecker` process with `LEAN_NUM_THREADS=1`. The [axiom audit](scripts/audit.py) issues `#print axioms` for all 59 named lemmas and theorems, allowing only `propext`, `Classical.choice` and `Quot.sound`. The trusted dependencies include Lean 4.34.1 and [Mathlib at d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). Dependency modules are not individually replayed.

To run just the finite diagnostics, use `python3 scripts/gate0.py`. The three packets recompute 35 constants, reject eight planted faults and check restored controls. The [grid calculations](packets/compute/README.md) include small exact optima and explicit constructions. No Lean proof depends on these experiments.

## License and citation

Original work is licensed under [Apache-2.0](LICENSE). The definition extract keeps the Formal Conjectures copyright notice and replaces the upstream module scaffolding with a Mathlib import. The adapted Star Fleet portions of Grid and Prime retain [Will Blair’s MIT license](LICENSE-StarFleet). See [CITATION.cff](CITATION.cff) for citation metadata.
