import Camp.Setup

/- Adapted excerpts from Star Fleet Math, Will Blair 2026, see LICENSE-StarFleet. -/
namespace Erdos769

/-- Reindex a tiling carried by any finite type into the canonical `Fin k`
indexing used by `Admissible`. -/
theorem admissible_of_fintype_tiling {n k : ℕ} {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι = k) (tiles : ι → Cube n)
    (hinside : ∀ i, (tiles i).InsideUnit)
    (hcover : ∀ x, InUnit x → ∃! i, (tiles i).Mem x) :
    Admissible n k := by
  classical
  let e : ι ≃ Fin k := (Fintype.equivFin ι).trans (finCongr hcard)
  refine ⟨fun i => tiles (e.symm i), ?_⟩
  constructor
  · intro i
    exact hinside (e.symm i)
  · intro x hx
    obtain ⟨i, hi, hui⟩ := hcover x hx
    refine ⟨e i, ?_, ?_⟩
    · simpa [e] using hi
    · intro j hj
      have heq : e.symm j = i := hui (e.symm j) (by simpa [e] using hj)
      apply e.symm.injective
      simpa using heq

/-- The cube in position `q` of the regular base-`m` grid. -/
noncomputable def regularGridCube {n m : ℕ} (q : Fin n → Fin m) : Cube n where
  lower j := (q j : ℝ) / m
  side := 1 / (m : ℝ)

/-- Every positive-base regular grid is an exact canonical tiling. -/
theorem regularGrid_admissible (n m : ℕ) (hm : 0 < m) :
    Admissible n (m ^ n) := by
  classical
  let tiles : (Fin n → Fin m) → Cube n := regularGridCube
  apply admissible_of_fintype_tiling (ι := Fin n → Fin m)
      (k := m ^ n) (by simp) tiles
  · intro q
    constructor
    · dsimp [tiles, regularGridCube]
      positivity
    · intro j
      dsimp [tiles, regularGridCube]
      constructor
      · positivity
      · have hq : (q j : ℕ) + 1 ≤ m := q j |>.isLt
        have hmR : (0 : ℝ) < m := by exact_mod_cast hm
        rw [← add_div]
        rw [div_le_one hmR]
        exact_mod_cast hq
  · intro x hx
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    let q : Fin n → Fin m := fun j =>
      ⟨⌊(m : ℝ) * x j⌋₊, (Nat.floor_lt (mul_nonneg hmR.le (hx j).1)).2 <| by
        nlinarith [(hx j).2]⟩
    have hqmem : (tiles q).Mem x := by
      intro j
      have hmx0 : (0 : ℝ) ≤ (m : ℝ) * x j := mul_nonneg hmR.le (hx j).1
      have hf := (Nat.floor_eq_iff hmx0).1 rfl
      dsimp [tiles, regularGridCube]
      constructor <;> (field_simp; nlinarith [hf.1, hf.2])
    refine ⟨q, hqmem, ?_⟩
    intro r hr
    funext j
    apply Fin.ext
    change (r j : ℕ) = ⌊(m : ℝ) * x j⌋₊
    symm
    have hmx0 : (0 : ℝ) ≤ (m : ℝ) * x j := mul_nonneg hmR.le (hx j).1
    apply (Nat.floor_eq_iff hmx0).2
    have hrj := hr j
    dsimp [tiles, regularGridCube] at hrj
    constructor <;> (field_simp at hrj ⊢; nlinarith [hrj.1, hrj.2])

end Erdos769
namespace Erdos769

/-- Affinely scale a unit-cube tile into an outer cube. -/
noncomputable def Cube.embed {n : ℕ} (outer inner : Cube n) : Cube n where
  lower j := outer.lower j + outer.side * inner.lower j
  side := outer.side * inner.side

/-- Coordinates of a point after normalizing an outer cube to the unit cube. -/
noncomputable def Cube.normalize {n : ℕ} (outer : Cube n) (x : Fin n → ℝ) :
    Fin n → ℝ := fun j => (x j - outer.lower j) / outer.side

lemma Cube.embed_mem_iff_normalize_mem {n : ℕ} {outer inner : Cube n}
    (hs : 0 < outer.side) (x : Fin n → ℝ) :
    (outer.embed inner).Mem x ↔ inner.Mem (outer.normalize x) := by
  constructor
  · intro h j
    have hj := h j
    dsimp [Cube.embed, Cube.normalize] at hj ⊢
    constructor
    · rw [le_div_iff₀ hs]
      nlinarith [hj.1]
    · rw [div_lt_iff₀ hs]
      nlinarith [hj.2]
  · intro h j
    have hj := h j
    dsimp [Cube.embed, Cube.normalize] at hj ⊢
    constructor
    · rw [le_div_iff₀ hs] at hj
      nlinarith [hj.1]
    · rw [div_lt_iff₀ hs] at hj
      nlinarith [hj.2]

lemma Cube.normalize_inUnit {n : ℕ} {outer : Cube n} {x : Fin n → ℝ}
    (ho : outer.InsideUnit) (hx : outer.Mem x) :
    InUnit (outer.normalize x) := by
  intro j
  have hs := ho.1
  have hj := hx j
  dsimp [Cube.normalize]
  constructor
  · exact div_nonneg (sub_nonneg.mpr hj.1) hs.le
  · rw [div_lt_one hs]
    nlinarith [hj.2]

lemma Cube.embed_inside {n : ℕ} {outer inner : Cube n}
    (ho : outer.InsideUnit) (hi : inner.InsideUnit) :
    (outer.embed inner).InsideUnit := by
  constructor
  · dsimp [Cube.embed]
    exact mul_pos ho.1 hi.1
  · intro j
    have hos := ho.1
    have his := hi.1
    have hoj := ho.2 j
    have hij := hi.2 j
    dsimp [Cube.embed]
    constructor
    · nlinarith [mul_nonneg hos.le hij.1]
    · have hmul : outer.side * (inner.lower j + inner.side) ≤ outer.side := by
        nlinarith [mul_le_mul_of_nonneg_left hij.2 hos.le]
      nlinarith [hoj.2]

lemma Cube.embed_mem_outer {n : ℕ} {outer inner : Cube n} {x : Fin n → ℝ}
    (ho : outer.InsideUnit) (hi : inner.InsideUnit)
    (hx : (outer.embed inner).Mem x) : outer.Mem x := by
  intro j
  have hos := ho.1
  have hij := hi.2 j
  have hxj := hx j
  dsimp [Cube.embed] at hxj
  constructor
  · nlinarith [mul_nonneg hos.le hij.1]
  · have hmul : outer.side * (inner.lower j + inner.side) ≤ outer.side := by
      nlinarith [mul_le_mul_of_nonneg_left hij.2 hos.le]
    nlinarith [hxj.2]

/-- Replacing a selected tile of a `k`-tiling by a scaled copy of an
`m`-tiling gives a `k+m-1` tiling. -/
theorem admissible_substitute {n k m : ℕ}
    (hk : Admissible n k) (hm : Admissible n m) (i0 : Fin k) :
    Admissible n (k + m - 1) := by
  classical
  obtain ⟨outer, houter⟩ := hk
  obtain ⟨inner, hinner⟩ := hm
  let ι := {i : Fin k // i ≠ i0} ⊕ Fin m
  let newTiles : ι → Cube n
    | Sum.inl i => outer i.1
    | Sum.inr b => (outer i0).embed (inner b)
  have hkpos : 0 < k := Nat.zero_lt_of_lt i0.isLt
  apply admissible_of_fintype_tiling (ι := ι) (k := k + m - 1)
      (by dsimp [ι]; simp; omega) newTiles
  · intro z
    cases z with
    | inl i =>
        exact houter.1 i.1
    | inr b =>
        exact Cube.embed_inside (houter.1 i0) (hinner.1 b)
  · intro x hx
    obtain ⟨i, hi, hui⟩ := houter.2 x hx
    by_cases hio : i = i0
    · subst i
      let y := (outer i0).normalize x
      have hy : InUnit y := Cube.normalize_inUnit (houter.1 i0) hi
      obtain ⟨b, hb, hub⟩ := hinner.2 y hy
      refine ⟨Sum.inr b, ?_, ?_⟩
      · exact (Cube.embed_mem_iff_normalize_mem (houter.1 i0).1 x).2 hb
      · intro z hz
        cases z with
        | inl a =>
            have haold : (outer a.1).Mem x := hz
            have hae : a.1 = i0 := hui a.1 haold
            exact (a.2 hae).elim
        | inr b' =>
            have hb' : (inner b').Mem y :=
              (Cube.embed_mem_iff_normalize_mem (houter.1 i0).1 x).1 hz
            have hbe : b' = b := hub b' hb'
            simp [hbe]
    · let a : {i : Fin k // i ≠ i0} := ⟨i, hio⟩
      refine ⟨Sum.inl a, hi, ?_⟩
      intro z hz
      cases z with
      | inl a' =>
          have haold : (outer a'.1).Mem x := hz
          have hae : a'.1 = i := hui a'.1 haold
          have hasub : a' = a := Subtype.ext hae
          simp [hasub]
      | inr b =>
          have hbold : (outer i0).Mem x :=
            Cube.embed_mem_outer (houter.1 i0) (hinner.1 b) hz
          have hbe : i0 = i := hui i0 hbold
          exact (hio hbe.symm).elim

/-- In particular, substituting a regular base-`m` grid increases the count by
exactly `m^n-1`. -/
theorem admissible_add_regular_increment {n k m : ℕ}
    (hk : Admissible n k) (i0 : Fin k) (hm : 0 < m) :
    Admissible n (k + (m ^ n - 1)) := by
  have hs := admissible_substitute hk (regularGrid_admissible n m hm) i0
  convert hs using 1
  have hp : 0 < m ^ n := pow_pos hm n
  omega

end Erdos769
namespace Erdos769

/-- Any explicit eventual-admissibility threshold bounds an actual minimal
cutoff.  This uses only well-ordering of `ℕ`; no pre-existing cutoff theorem is
needed. -/
theorem exists_cutoff_le_of_eventually_admissible {n U : ℕ}
    (hU : ∀ k, U ≤ k → Admissible n k) :
    ∃ c, IsCutoff n c ∧ c ≤ U := by
  classical
  let P : ℕ → Prop := fun c => ∀ k, c ≤ k → Admissible n k
  have hex : ∃ c, P c := ⟨U, hU⟩
  let c := Nat.find hex
  have hcP : P c := Nat.find_spec hex
  have hcU : c ≤ U := Nat.find_min' hex hU
  refine ⟨c, ?_, hcU⟩
  constructor
  · exact hcP
  · by_cases hc0 : c = 0
    · exact Or.inl hc0
    · right
      intro hadm
      have hprev : P (c - 1) := by
        intro k hk
        by_cases hck : c ≤ k
        · exact hcP k hck
        · have hkeq : k = c - 1 := by omega
          simpa [hkeq] using hadm
      have hlt : c - 1 < c := by omega
      exact (Nat.find_min hex hlt) hprev

end Erdos769
namespace Erdos769

/-- The set of all positive-base regular-grid substitution increments in
dimension `n`. -/
def regularIncrements (n : ℕ) : Set ℕ :=
  {x | ∃ m : ℕ, 0 < m ∧ x = m ^ n - 1}

/-- Every nonnegative sum of regular-grid increments is geometrically
realizable, starting from the one-tile tiling. -/
theorem admissible_one_add_of_mem_regularIncrementClosure {n x : ℕ}
    (hx : x ∈ AddSubmonoid.closure (regularIncrements n)) :
    Admissible n (1 + x) := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
      obtain ⟨m, hm, rfl⟩ := hx
      have hg := regularGrid_admissible n m hm
      have hp : 0 < m ^ n := pow_pos hm n
      convert hg using 1
      omega
  | zero =>
      simpa using regularGrid_admissible n 1 (by omega)
  | add x y hx hy ihx ihy =>
      let i0 : Fin (1 + x) := ⟨0, by omega⟩
      have hs := admissible_substitute ihx ihy i0
      convert hs using 1
      omega

/-- A conductor bound for the additive semigroup of regular-grid increments
immediately gives the corresponding bound (shifted by one) for an actual
minimal cubical cutoff. -/
theorem exists_cutoff_le_of_regularIncrement_conductor {n C : ℕ}
    (hC : ∀ x, C ≤ x →
      x ∈ AddSubmonoid.closure (regularIncrements n)) :
    ∃ c, IsCutoff n c ∧ c ≤ C + 1 := by
  apply exists_cutoff_le_of_eventually_admissible
  intro k hk
  have hsub : C ≤ k - 1 := by omega
  have hadm := admissible_one_add_of_mem_regularIncrementClosure (hC (k - 1) hsub)
  convert hadm using 1
  omega

end Erdos769
namespace Erdos769

/-- If an additive submonoid contains `a` and has a representative at most
`R` for every residue modulo `a`, it contains every integer at least `R`. -/
theorem AddSubmonoid.all_ge_of_bounded_complete_residues
    (S : AddSubmonoid ℕ) {a R : ℕ} (ha0 : 0 < a) (ha : a ∈ S)
    (hres : ∀ r < a, ∃ w, w ≤ R ∧ w ∈ S ∧ w % a = r) :
    ∀ N, R ≤ N → N ∈ S := by
  intro N hRN
  obtain ⟨w, hwR, hwS, hwmod⟩ := hres (N % a) (Nat.mod_lt N ha0)
  have hwN : w ≤ N := le_trans hwR hRN
  have hwmodeq : w ≡ N % a [MOD a] := by
    change w % a = (N % a) % a
    rw [Nat.mod_eq_of_lt (Nat.mod_lt N ha0)]
    exact hwmod
  have hmodeq : w ≡ N [MOD a] := hwmodeq.trans (Nat.mod_modEq N a)
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_exists_eq_add hwN).1 hmodeq
  rw [hq]
  exact S.add_mem hwS (by simpa [mul_comm] using S.nsmul_mem ha q)

end Erdos769
namespace Erdos769

lemma intCast_finset_gcd (s : Finset ℕ) (f : ℕ → ℕ) :
    ((s.gcd f : ℕ) : ℤ) = s.gcd (fun i => (f i : ℤ)) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.gcd_insert, Finset.gcd_insert, ← ih]
    rw [← Int.coe_gcd, Int.gcd_natCast_natCast]
    rfl

/-- Quantitative Bezout residues.  If the values of `f` on `s` have gcd one,
lie below `L`, and belong to `S`, then every residue modulo `a` has a
representative in `S` bounded by `s.card * (a-1) * L`. -/
theorem AddSubmonoid.bounded_residues_of_finset_gcd_one
    (S : AddSubmonoid ℕ) (s : Finset ℕ) (f : ℕ → ℕ) {a L : ℕ}
    (ha : 0 < a) (hgcd : s.gcd f = 1)
    (hbound : ∀ i ∈ s, f i ≤ L)
    (hmem : ∀ i ∈ s, f i ∈ S) :
    ∀ r < a, ∃ w,
      w ≤ s.card * (a - 1) * L ∧ w ∈ S ∧ w % a = r := by
  let : NeZero a := ⟨Nat.ne_of_gt ha⟩
  have hgcdInt : s.gcd (fun i => (f i : ℤ)) = 1 := by
    rw [← intCast_finset_gcd, hgcd]
    norm_num
  obtain ⟨g, hg⟩ := Finset.gcd_eq_sum_mul s (fun i => (f i : ℤ))
  rw [hgcdInt] at hg
  intro r hr
  let coeff : ℕ → ℕ := fun i => ((r : ZMod a) * (g i : ZMod a)).val
  let w : ℕ := ∑ i ∈ s, coeff i * f i
  refine ⟨w, ?_, ?_, ?_⟩
  · calc
      w ≤ ∑ i ∈ s, (a - 1) * L := by
        dsimp [w]
        apply Finset.sum_le_sum
        intro i hi
        have hc : coeff i ≤ a - 1 := by
          have := ZMod.val_lt ((r : ZMod a) * (g i : ZMod a))
          dsimp [coeff]
          omega
        exact Nat.mul_le_mul hc (hbound i hi)
      _ = s.card * (a - 1) * L := by
        simp [mul_assoc]
  · dsimp [w]
    apply S.sum_mem
    intro i hi
    exact S.nsmul_mem (hmem i hi) (coeff i)
  · have hgmod := congrArg (fun z : ℤ => (z : ZMod a)) hg
    have hcast : (w : ZMod a) = (r : ZMod a) := by
      dsimp [w]
      push_cast
      simp_rw [show ∀ i, ((coeff i : ℕ) : ZMod a) =
          (r : ZMod a) * (g i : ZMod a) by
        intro i
        exact ZMod.natCast_zmod_val _]
      calc
        ∑ i ∈ s, ((r : ZMod a) * (g i : ZMod a)) * (f i : ZMod a) =
            (r : ZMod a) * ∑ i ∈ s, (f i : ZMod a) * (g i : ZMod a) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i hi
              ring
        _ = (r : ZMod a) * 1 := by
              congr 1
              simpa using hgmod.symm
        _ = (r : ZMod a) := mul_one _
    have hmod := (ZMod.natCast_eq_natCast_iff' w r a).mp hcast
    simpa [Nat.mod_eq_of_lt hr] using hmod

lemma regularIncrement_mem {n j : ℕ} (hj : 0 < j) :
    j ^ n - 1 ∈ AddSubmonoid.closure (regularIncrements n) := by
  apply AddSubmonoid.subset_closure
  exact ⟨j, hj, rfl⟩

end Erdos769
