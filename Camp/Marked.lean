import Camp.Periods
open Finset
namespace Erdos769

noncomputable def mark (L r : ℕ) (u x : ℝ) : ℝ :=
  if ⌊L*x⌋₊ % r = ⌊L*u⌋₊ % r then 0 else 1

lemma mark_period {L r a : ℕ} {u x s : ℝ} (hx : 0 ≤ x) (hs : L*s = (a:ℝ))
    (hr : r ∣ a) : mark L r u (x+s) = mark L r u x := by
  unfold mark
  rw [mul_add, hs, Nat.floor_add_natCast (by positivity), Nat.add_mod, Nat.mod_eq_zero_of_dvd hr,
    add_zero, Nat.mod_mod]

lemma mark_target {L r a : ℕ} {x s : ℝ} (hx : 0 ≤ x) (hs : L*s = (a:ℝ))
    (hr : ¬ r ∣ a) : mark L r x (x+s) - mark L r x x = 1 := by
  have hn : (⌊L*x⌋₊ + a) % r ≠ ⌊L*x⌋₊ % r := by
    intro he
    have hh : ⌊L*x⌋₊ + a ≡ ⌊L*x⌋₊ + 0 [MOD r] := by rw [add_zero]; exact he
    have h0 := Nat.ModEq.add_left_cancel' ⌊L*x⌋₊ hh
    exact hr (Nat.modEq_zero_iff_dvd.mp h0)
  unfold mark
  rw [mul_add, hs, Nat.floor_add_natCast (by positivity)]
  simp [hn]

lemma mark_abs (L r : ℕ) (u x y : ℝ) : |mark L r u x - mark L r u y| ≤ 1 := by
  unfold mark
  split_ifs <;> norm_num

/-- Isolate a marked tile even if the outer side is a unit modulo p.
Every unmarked term (including the outer box) must be small or hit by a period. -/
theorem marked_bound {d k L p : ℕ} {tiles : Fin k → Cube d} (ht : IsTiling tiles)
    (a : Fin k → ℕ) (ha : ∀ i, L*(tiles i).side = (a i : ℝ))
    (i : Fin k) (hi : 0 < a i)
    (A : Finset ℕ) (hd : A.card ≤ d) (hA : ∀ r ∈ A, ¬ r ∣ a i)
    (hout : ∃ r ∈ A, r ∣ L)
    (hcover : ∀ j, j ≠ i → a i < p * a j → ∃ r ∈ A, r ∣ a j) :
    p^(d-A.card) ≤ k-1 := by
  classical
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_sub_cancel_left]
  let e : Fin A.card ≃ A := A.equivFin.symm
  let u := fun j : Fin A.card => (tiles i).lower (Fin.castAdd b j)
  let F : Fin (A.card+b) → ℝ → ℝ := Fin.append (fun j => mark L (e j).val (u j))
    (fun _ x => L*x)
  let w (j : Fin k) := ∏ t, (F t ((tiles j).lower t + (tiles j).side) - F t ((tiles j).lower t))
  have hz : (∑ j, w j) = 0 := by
    unfold w
    rw [← box_identity ht F]
    obtain ⟨r,hr,hrL⟩ := hout
    obtain ⟨l,hl⟩ := e.surjective ⟨r,hr⟩
    apply prod_eq_zero (mem_univ (Fin.castAdd b l))
    simp only [F,Fin.append_left,hl]
    have h := mark_period (L := L) (r := r) (u := u l) (x := 0) (s := 1)
      le_rfl (by simp) hrL
    simpa using sub_eq_zero.mpr h
  have hw (j : Fin k) : w j = (∏ t, (mark L (e t).val (u t)
      ((tiles j).lower (Fin.castAdd b t) + (tiles j).side) -
      mark L (e t).val (u t) ((tiles j).lower (Fin.castAdd b t)))) * (a j : ℝ)^b := by
    unfold w
    rw [Fin.prod_univ_add]
    simp only [F, Fin.append_left,Fin.append_right,mul_add,add_sub_cancel_left,ha,
      prod_const,card_univ,Fintype.card_fin]
  have hwi : w i = (a i : ℝ)^b := by
    rw [hw, prod_eq_one (fun j _ =>
      mark_target ((ht.1 i).2 (Fin.castAdd b j)).1 (ha i) (hA _ (e j).property)), one_mul]
  have hsmall (j : Fin k) (hj : j ≠ i) : |w j| * (p:ℝ)^b ≤ (a i : ℝ)^b := by
    rw [hw]
    by_cases h : a i < p*a j
    · obtain ⟨r,hr,hrj⟩ := hcover j hj h
      obtain ⟨l,hl⟩ := e.surjective ⟨r,hr⟩
      rw [prod_eq_zero (mem_univ l), zero_mul, abs_zero, zero_mul]
      · positivity
      rw [hl]
      exact sub_eq_zero.mpr (mark_period ((ht.1 j).2 _).1 (ha j) hrj)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (a j : ℝ)^b), Finset.abs_prod,
      mul_assoc, ← mul_pow]
    refine le_trans (mul_le_of_le_one_left (by positivity)
      (prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => mark_abs _ _ _ _ _))) ?_
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_comm]
    exact_mod_cast not_lt.mp h
  have hsum : (∑ j ∈ univ.erase i, w j) = - (a i : ℝ)^b := by
    rw [sum_erase_eq_sub (mem_univ i), hz, hwi, zero_sub]
  have hh : (a i : ℝ)^b * (p:ℝ)^b ≤ (↑(k-1 : ℕ) : ℝ) * (a i : ℝ)^b := by
    calc
      _ = |∑ j ∈ univ.erase i, w j| * (p:ℝ)^b := by
        rw [hsum, abs_neg, abs_of_nonneg (by positivity)]
      _ ≤ (∑ j ∈ univ.erase i, |w j|) * (p:ℝ)^b :=
        mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ ∑ _j ∈ univ.erase i, (a i : ℝ)^b := by
        rw [sum_mul]
        exact sum_le_sum fun j hj => hsmall j (mem_erase.mp hj).1
      _ = _ := by rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,
                       Fintype.card_fin]
  rw [mul_comm] at hh
  exact_mod_cast le_of_mul_le_mul_right hh (by positivity)

end Erdos769
