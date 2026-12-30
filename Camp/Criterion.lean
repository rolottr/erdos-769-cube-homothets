import Camp.Growth

open Filter Finset
open scoped Topology
namespace Erdos769

/-- Only one small exceptional count is needed per prime, and the counts
can depend on the prime. Here x is the increment, so the count is x+1. -/
def Escape (n B : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ 2^n-1 → ∃ x : ℕ, x ≤ B ∧ Admissible n (x+1) ∧ ¬ q ∣ x

lemma escape_of_cutoff {n c : ℕ} (h : IsCutoff n c) : Escape n c := by
  intro q hq _
  by_cases hd : q ∣ c
  · refine ⟨c-1, Nat.sub_le _ _, h.1 _ (by have := cutoff_positive h; omega), ?_⟩
    intro hdiv
    have H := Nat.dvd_sub hd hdiv
    rw [Nat.sub_sub_self (cutoff_positive h)] at H
    exact hq.not_dvd_one H
  exact ⟨c,le_rfl,h.1 _ (by omega),hd⟩

def increments (n : ℕ) : AddSubmonoid ℕ where
  carrier := {x | Admissible n (x+1)}
  zero_mem' := by simpa using regularGrid_admissible n 1 one_pos
  add_mem' := by
    intro x y hx hy
    change Admissible n (x+1) at hx
    change Admissible n (y+1) at hy
    change Admissible n (x+y+1)
    convert admissible_substitute hx hy ⟨0,by omega⟩ using 1
    omega

theorem cutoff_of_escape {n B c : ℕ} (hn : 0 < n) (hb : 2^n ≤ B)
    (he : Escape n B) (hc : IsCutoff n c) : c ≤ B^3 := by
  classical
  let a := 2^n-1
  have h2 : 1 < 2^n := one_lt_pow₀ (by decide) hn.ne'
  have ha : 0 < a := by dsimp [a]; omega
  have haS : a ∈ increments n := by
    change Admissible n (2^n-1+1)
    rw [Nat.sub_add_cancel h2.le]
    exact regularGrid_admissible n _ (by decide)
  let s := (Ioc 0 B).filter (· ∈ increments n)
  have hg : s.gcd id = 1 := by
    by_contra hne
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hne
    have hqd : ∀ j ∈ s, q ∣ j := Finset.dvd_gcd_iff.mp hd
    have hqa := hqd a (mem_filter.mpr ⟨mem_Ioc.mpr ⟨ha,by dsimp [a]; omega⟩,haS⟩)
    obtain ⟨x,hxB,hx,hqx⟩ := he q hq hqa
    have hx0 : 0 < x := Nat.pos_of_ne_zero (fun h => hqx (h.symm ▸ dvd_zero q))
    exact hqx (hqd x (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hx0,hxB⟩,hx⟩))
  have hr := AddSubmonoid.bounded_residues_of_finset_gcd_one (increments n) s id
    (L := B) ha hg (fun _ hj => (mem_Ioc.mp (mem_filter.mp hj).1).2)
    (fun _ hj => (mem_filter.mp hj).2)
  have hall := AddSubmonoid.all_ge_of_bounded_complete_residues (increments n) ha haS hr
  have hcard : s.card ≤ B := by
    simpa using (card_filter_le (s := Ioc 0 B) (fun i => i ∈ increments n))
  have hbound : s.card * (a-1) * B < B^3 := by
    rw [pow_succ, sq]
    exact Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt (Nat.mul_le_mul_right _ hcard)
      (Nat.mul_lt_mul_of_pos_left (by dsimp [a]; omega) (by omega))) (by omega)
  by_contra! h
  have hmem : Admissible n (c-2+1) := hall (c-2) (by omega)
  rw [show c-2+1=c-1 by omega] at hmem
  exact (hc.2.resolve_left (by omega)) hmem

/-- An arithmetic-geometric criterion for the exact positive-dimension growth question. -/
theorem growth_iff_escape :
    (∃ c : ℕ → ℕ, (∀ n, 0 < n → IsCutoff n (c n)) ∧
      ∃ γ : ℝ, Tendsto (fun n : ℕ => Real.log (c n) / (n * Real.log n)) atTop (𝓝 γ)) ↔
    ∃ B : ℕ → ℕ, (∀ n, 0 < n → 2^n ≤ B n ∧ Escape n (B n)) ∧
      Tendsto (fun n : ℕ => Real.log (B n) / (n * Real.log n)) atTop (𝓝 0) := by
  constructor
  · rintro ⟨c,hc,γ,hγ⟩
    rw [only_zero hc hγ] at hγ
    refine ⟨fun n => 2^n*c n, ?_, ?_⟩
    · intro n hn
      have hp := cutoff_positive (hc n hn)
      refine ⟨Nat.le_mul_of_pos_right _ hp, ?_⟩
      intro q hq hd
      obtain ⟨x,hx,hx',hnd⟩ := escape_of_cutoff (hc n hn) q hq hd
      exact ⟨x,hx.trans (Nat.le_mul_of_pos_left _ (by positivity)),hx',hnd⟩
    have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hsmall := (tendsto_const_nhds (x := Real.log 2)).div_atTop hlog
    have hsum := hsmall.add hγ
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hc0 := cutoff_positive (hc n hn)
    have hn' : (n:ℝ) ≠ 0 := by positivity
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Real.log_mul (by positivity : (2:ℝ)^n ≠ 0) (by positivity : (c n:ℝ) ≠ 0), Real.log_pow]
    rw [add_div, mul_div_mul_left _ _ hn']
  · rintro ⟨B,hB,hlim⟩
    obtain ⟨c,hc⟩ := cutoff_function_exists
    refine ⟨c,hc,0,?_⟩
    have hu := hlim.const_mul 3
    rw [mul_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hp := cutoff_positive (hc n hn)
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp))
        (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hn)))
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hp := cutoff_positive (hc n hn)
      have bound := cutoff_of_escape hn (hB n hn).1 (hB n hn).2 (hc n hn)
      have hl := Real.log_le_log (by positivity : 0 < (c n:ℝ))
        (show (c n:ℝ) ≤ ↑(B n^3 : ℕ) by exact_mod_cast bound)
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hl
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hl (mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast hn)))

end Erdos769
