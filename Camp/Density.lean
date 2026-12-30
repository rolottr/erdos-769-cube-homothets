import Mathlib

open Finset Nat
open scoped ArithmeticFunction

namespace Erdos769
noncomputable section

/-- Count elements of a multiplicatively closed set. -/
def initial (S : Set ℕ) (x : ℕ) : Finset ℕ := by
  classical
  exact (Ioc 0 x).filter (· ∈ S)

lemma mem_initial {S : Set ℕ} {x i : ℕ} :
    i ∈ initial S x ↔ (0 < i ∧ i ≤ x) ∧ i ∈ S := by
  classical
  simp [initial]

lemma multiples (x r : ℕ) : #{i ∈ Ioc 0 x | r ∣ i} = x / r := by
  rw [← Nat.card_multiples']
  congr 1
  ext i
  simp only [mem_filter, mem_Ioc, mem_range]
  omega

lemma sum_divisor_weight (A : Finset ℕ) (x : ℕ) (hA : A ⊆ Ioc 0 x) :
    ∑ i ∈ A, Real.log i =
      ∑ r ∈ Ioc 0 x, Λ r * (#{i ∈ A | r ∣ i} : ℝ) := by
  calc
    _ = ∑ i ∈ A, ∑ r ∈ Ioc 0 x, if r ∣ i then Λ r else 0 := by
      refine sum_congr rfl fun i hi => ?_
      rw [← ArithmeticFunction.vonMangoldt_sum, ← sum_filter]
      congr 1
      obtain ⟨hi0, hix⟩ := mem_Ioc.mp (hA hi)
      ext r
      rw [mem_divisors, mem_filter, mem_Ioc]
      exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hi0, (le_of_dvd hi0 h.1).trans hix⟩, h.1⟩,
        fun h => ⟨h.2, hi0.ne'⟩⟩
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

lemma log_mass (x : ℕ) :
    ∑ i ∈ Ioc 0 x, Real.log i = ∑ r ∈ Ioc 0 x, Λ r * (↑(x / r : ℕ) : ℝ) := by
  simpa only [multiples] using sum_divisor_weight (Ioc 0 x) x (Subset.refl _)

def W (x : ℕ) : ℝ := ∑ r ∈ Ioc 0 x, Λ r / (r : ℝ)

lemma floor_bounds {r x : ℕ} (hr : 0 < r) (hrx : r ≤ x) :
    (↑(x / r : ℕ) : ℝ) ≤ (x : ℝ) / r ∧
    (x : ℝ) / r ≤ 2 * (↑(x / r : ℕ) : ℝ) := by
  have hr' : 0 < (r : ℝ) := by positivity
  rw [le_div_iff₀ hr', div_le_iff₀ hr']
  have aux : x ≤ 2 * (x / r) * r := by
    have := Nat.mod_add_div x r
    have h := Nat.mul_le_mul_left r (Nat.div_pos hrx hr)
    nlinarith [Nat.mod_lt x hr]
  exact ⟨by exact_mod_cast Nat.div_mul_le_self x r, by exact_mod_cast aux⟩

lemma mass_bounds {x : ℕ} (hx : 0 < x) :
    ∑ i ∈ Ioc 0 x, Real.log i ≤ W x * x ∧ W x ≤ 2 * Real.log x := by
  have hx' : 0 < (x : ℝ) := by positivity
  constructor
  · rw [log_mass, W, sum_mul]
    refine sum_le_sum fun r hr => ?_
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (floor_bounds (mem_Ioc.mp hr).1 (mem_Ioc.mp hr).2).1
      ArithmeticFunction.vonMangoldt_nonneg
  apply le_of_mul_le_mul_right _ hx'
  calc
    _ ≤ 2 * ∑ i ∈ Ioc 0 x, Real.log i := by
      rw [log_mass, W, sum_mul, mul_sum]
      refine sum_le_sum fun r hr => ?_
      rw [div_mul_eq_mul_div, mul_div_assoc, mul_left_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (floor_bounds (mem_Ioc.mp hr).1 (mem_Ioc.mp hr).2).2
        ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ 2 * ∑ _i ∈ Ioc 0 x, Real.log x := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by norm_num)
      obtain ⟨hi0,hix⟩ := mem_Ioc.mp hi
      exact Real.log_le_log (by positivity) (by exact_mod_cast hix)
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]; ring

lemma mass_interval {y : ℕ} (hy : 2 ≤ y) :
    2 * Real.log y ≤ ∑ r ∈ Ioc y (y^10), Λ r / (r : ℝ) := by
  have y0 : 0 < y := by omega
  have hy5 : 5 ≤ y^5 := (show 5 ≤ 2^5 by decide).trans (Nat.pow_le_pow_left hy _)
  have hy10 : 5 * y^5 ≤ y^10 := by
    rw [show 10 = 5+5 by rfl, pow_add]
    exact Nat.mul_le_mul_right _ hy5
  have hsub : Ioc 0 (y^5) ⊆ Ioc 0 (y^10) := Ioc_subset_Ioc le_rfl (by omega)
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ y by exact_mod_cast y0)
  have hlow : 4 * Real.log y ≤ W (y^10) := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < ↑(y^10 : ℕ) by positivity)
    refine le_trans ?_ (mass_bounds (by positivity : 0 < y^10)).1
    calc
      _ ≤ ∑ _i ∈ Ioc (y^5) (y^10), 5 * Real.log y := by
        rw [sum_const, nsmul_eq_mul, Nat.card_Ioc]
        have h : 4 * (↑(y^10 : ℕ) : ℝ) ≤ 5 * ↑(y^10 - y^5 : ℕ) := by
          exact_mod_cast (show 4*y^10 ≤ 5*(y^10 - y^5) by omega)
        nlinarith [mul_le_mul_of_nonneg_right h hlog]
      _ ≤ ∑ i ∈ Ioc (y^5) (y^10), Real.log i := by
        refine sum_le_sum fun i hi => ?_
        have h := (mem_Ioc.mp hi).1.le
        have h' := Real.log_le_log (by positivity : (0:ℝ) < ↑(y^5 : ℕ))
          (show (↑(y^5 : ℕ) : ℝ) ≤ i by exact_mod_cast h)
        simpa [Real.log_pow] using h'
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc (Nat.zero_le _) le_rfl)
        intro i hi _
        exact Real.log_nonneg (by exact_mod_cast (mem_Ioc.mp hi).1)
  have hle : y ≤ y^10 := Nat.le_self_pow (by decide) _
  have h : W y + (∑ r ∈ Ioc y (y^10), Λ r / (r : ℝ)) = W (y^10) := by
    unfold W
    exact sum_Ioc_consecutive _ (by omega) hle
  linarith [(mass_bounds y0).2]

lemma incidence {S : Set ℕ} {y x : ℕ} (hx : y^10 ≤ x)
    (hS : ∀ i ∈ S, ∀ j, 0 < j → j ≤ y^10 → i*j ∈ S) :
    ∑ r ∈ Ioc y (y^10), Λ r * (#(initial S (x/r)) : ℝ) ≤
      (#(initial S x) : ℝ) * Real.log x := by
  have hsub : initial S x ⊆ Ioc 0 x := fun i hi => mem_Ioc.mpr (mem_initial.mp hi).1
  calc
    _ ≤ ∑ r ∈ Ioc y (y^10), Λ r * (#{i ∈ initial S x | r ∣ i} : ℝ) := by
      refine sum_le_sum fun r hr => mul_le_mul_of_nonneg_left ?_
        ArithmeticFunction.vonMangoldt_nonneg
      have hr0 : 0 < r := (Nat.zero_le _).trans_lt (mem_Ioc.mp hr).1
      norm_cast
      apply card_le_card_of_injOn (fun i => i*r)
      · intro i hi
        obtain ⟨⟨hi0,hix⟩,hiS⟩ := mem_initial.mp hi
        exact mem_filter.mpr ⟨mem_initial.mpr ⟨⟨by positivity, (Nat.le_div_iff_mul_le hr0).mp hix⟩,
          hS i hiS r hr0 (mem_Ioc.mp hr).2⟩, dvd_mul_left _ _⟩
      · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hr0 h
    _ ≤ ∑ i ∈ initial S x, Real.log i := by
      rw [sum_divisor_weight _ _ hsub]
      exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc (Nat.zero_le _) hx)
        (fun _ _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
    _ ≤ _ := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hi0,hix⟩ := mem_Ioc.mp (hsub hi)
      exact Real.log_le_log (by positivity) (by exact_mod_cast hix)

theorem factorial_density {y : ℕ} (hy : 2 ≤ y) {S : Set ℕ}
    (hbase : ∀ i, 0 < i → i ≤ y^10 → i ∈ S)
    (hS : ∀ i ∈ S, ∀ j, 0 < j → j ≤ y^10 → i*j ∈ S)
    (t x : ℕ) (hx : x ≤ y^t) :
    x ≤ t.factorial * #(initial S x) := by
  induction t generalizing x <;> by_cases h : x ≤ y^10
  all_goals
    try
      have heq : initial S x = Ioc 0 x := by
        ext i
        rw [mem_initial, mem_Ioc]
        exact ⟨And.left, fun hi => ⟨hi,hbase i hi.1 (hi.2.trans h)⟩⟩
      rw [heq, Nat.card_Ioc, Nat.sub_zero]
      exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  · simp only [pow_zero] at hx
    exact (h (hx.trans (Nat.one_le_pow _ _ (by omega)))).elim
  · rename_i t ih
    have hlog := Real.log_pos (show (1:ℝ) < y by exact_mod_cast hy)
    have hx0 : 0 < x := by omega
    have hu : Real.log x ≤ (↑(t+1 : ℕ) : ℝ) * Real.log y := by
      have hh := Real.log_le_log (by positivity : 0 < (x : ℝ))
        (show (x : ℝ) ≤ ↑(y^(t+1) : ℕ) by exact_mod_cast hx)
      simpa only [Nat.cast_pow, Real.log_pow] using hh
    have hl : (x : ℝ) * (2 * Real.log y) ≤
        (2 * (t.factorial : ℝ)) * (#(initial S x) * Real.log x) := by
      refine le_trans (mul_le_mul_of_nonneg_left (mass_interval hy) (by positivity : (0:ℝ) ≤ x)) ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (incidence (le_of_not_ge h) hS) (by positivity))
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun r hr => ?_
      obtain ⟨hyr,hrx⟩ := mem_Ioc.mp hr
      have hr0 : 0 < r := by omega
      have hq : x / r ≤ y^t := by
        rw [pow_succ] at hx
        exact Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self x r).trans
          (hx.trans (Nat.mul_le_mul_left _ hyr.le))) hr0
      have hi : (↑(x/r : ℕ) : ℝ) ≤ (t.factorial : ℝ) * #(initial S (x/r)) := by
        exact_mod_cast ih _ hq
      have hf := (floor_bounds hr0 (show r ≤ x by omega)).2.trans
        (mul_le_mul_of_nonneg_left hi (by norm_num))
      convert mul_le_mul_of_nonneg_left hf
        (ArithmeticFunction.vonMangoldt_nonneg (n := r)) using 1 <;> ring
    have hw := hl.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ #(initial S x))) (by positivity))
    rw [factorial_succ]
    have : (x : ℝ) ≤ ↑(t+1 : ℕ) * t.factorial * #(initial S x) := by
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2 * Real.log y by positivity)
      convert hw using 1
      ring
    exact_mod_cast this
end
end Erdos769
