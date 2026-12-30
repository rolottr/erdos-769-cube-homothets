import Camp.Boxes
open Finset
namespace Erdos769

noncomputable def cut (L r : ℕ) (x : ℝ) : ℝ := if r ∣ ⌊L*x⌋₊ then 0 else 1

lemma cut_outer {L r : ℕ} (h : ¬r ∣ L) : cut L r 1 - cut L r 0 = 1 := by
  simp [cut,h]

lemma cut_period {L r a : ℕ} {x s : ℝ} (hx : 0 ≤ x) (hs : L*s = (a:ℝ))
    (hr : r ∣ a) : cut L r (x+s) = cut L r x := by
  unfold cut
  rw [mul_add, hs, Nat.floor_add_natCast (by positivity)]
  exact if_congr (Nat.dvd_add_iff_left hr).symm rfl rfl

lemma cut_abs (L r : ℕ) (x y : ℝ) : |cut L r x - cut L r y| ≤ 1 := by
  unfold cut
  split_ifs <;> norm_num

/-- Assign one axis to each modulus. A tile hit by any modulus disappears. -/
theorem period_bound {d k L : ℕ} {tiles : Fin k → Cube d} (ht : IsTiling tiles)
    (a : Fin k → ℕ) (ha : ∀ i, L*(tiles i).side = (a i : ℝ))
    (A : Finset ℕ) (hd : A.card ≤ d) (hL : ∀ r ∈ A, ¬ r ∣ L) :
    L^(d-A.card) ≤ ∑ i ∈ univ.filter (fun i => ∀ r ∈ A, ¬ r ∣ a i), (a i)^(d-A.card) := by
  classical
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_sub_cancel_left]
  let e : Fin A.card ≃ A := A.equivFin.symm
  let F : Fin (A.card+b) → ℝ → ℝ := Fin.append (fun j => cut L (e j).val)
    (fun _ x => L*x)
  have he := box_identity ht F
  have hout : ∏ j, (F j 1 - F j 0) = (L:ℝ)^b := by
    rw [Fin.prod_univ_add]
    simp only [F,Fin.append_left,Fin.append_right,mul_one,mul_zero,sub_zero,
      prod_const,card_univ,Fintype.card_fin]
    rw [prod_eq_one (fun j _ => cut_outer (hL _ (e j).property)), one_mul]
  rw [hout] at he
  suffices (L:ℝ)^b ≤
      ∑ i ∈ univ.filter (fun i => ∀ r ∈ A, ¬ r ∣ a i), (a i : ℝ)^b by exact_mod_cast this
  rw [he, sum_filter]
  refine sum_le_sum fun i _ => ?_
  rw [Fin.prod_univ_add]
  simp only [F, Fin.append_left,Fin.append_right,mul_add,add_sub_cancel_left,ha,
    prod_const,card_univ,Fintype.card_fin]
  split_ifs with h
  · apply mul_le_of_le_one_left (by positivity)
    apply le_trans (le_abs_self _)
    rw [Finset.abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => cut_abs _ _ _ _)
  · push Not at h
    obtain ⟨r,hr,hra⟩ := h
    obtain ⟨j,hj⟩ := e.surjective ⟨r,hr⟩
    rw [prod_eq_zero (mem_univ j), zero_mul]
    rw [hj]
    exact sub_eq_zero.mpr (cut_period ((ht.1 i).2 _).1 (ha i) hra)

theorem prime_grid_units {p d k : ℕ} {tiles : Fin k → Cube d} (ht : IsTiling tiles)
    (hp : p.Prime) (a : Fin k → ℕ) (ha : ∀ i, p*(tiles i).side = (a i : ℝ))
    (hlt : ∀ i, a i < p) (hd : p.primesBelow.card ≤ d) :
    p^(d-p.primesBelow.card) ≤ #(univ.filter (fun i => a i = 1)) := by
  have hL : ∀ r ∈ p.primesBelow, ¬r ∣ p := by
    intro r hr hrp
    obtain ⟨hlt',hr'⟩ := Nat.mem_primesBelow.mp hr
    rcases (Nat.dvd_prime hp).mp hrp with h|h
    · exact hr'.ne_one h
    · exact hlt'.ne h
  refine (period_bound ht a ha p.primesBelow hd hL).trans ?_
  rw [card_eq_sum_ones (univ.filter (fun i => a i = 1)), sum_filter, sum_filter]
  refine sum_le_sum fun i _ => ?_
  split_ifs with h h' h'
  · simp [h']
  · obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd h'
    have hpos : 0 < (a i : ℝ) := by
      rw [← ha]
      exact mul_pos (by exact_mod_cast hp.pos) (ht.1 i).1
    have hrlt := (Nat.le_of_dvd (by exact_mod_cast hpos : 0 < a i) hrd).trans_lt (hlt i)
    exact (h r (Nat.mem_primesBelow.mpr ⟨hrlt,hr⟩) hrd).elim
  · omega
  · omega
end Erdos769
