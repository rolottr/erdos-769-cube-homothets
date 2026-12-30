import Camp.Boxes
open Finset
namespace Erdos769

theorem volume {d k : ℕ} {tiles : Fin k → Cube d} (ht : IsTiling tiles) :
    ∑ i, (tiles i).side ^ d = 1 := by
  simpa using (box_identity ht (fun _ x => x)).symm

lemma mixed {d k : ℕ} {tiles : Fin k → Cube (d+2)} (ht : IsTiling tiles)
    (f : Module.Dual ℚ ℝ) :
    f 1 ^ 2 = ∑ i, f (tiles i).side ^ 2 * (tiles i).side ^ d := by
  let F : Fin (d+2) → ℝ → ℝ := Fin.cases (fun x => f x)
    (Fin.cases (fun x => f x) (fun _ x => x))
  have h := box_identity ht F
  simp only [Fin.prod_univ_succ, F, Fin.cases_zero, Fin.cases_succ, map_zero, sub_zero,
    prod_const_one, map_add, add_sub_cancel_left, prod_const, card_univ, Fintype.card_fin] at h
  push_cast at h
  simpa [sq, mul_assoc] using h

/-- Rationality of every side, with no restriction on the other tiles. -/
theorem rational_side {d k : ℕ} (hd : 2 ≤ d) {tiles : Fin k → Cube d}
    (ht : IsTiling tiles) (i : Fin k) : ∃ q : ℚ, 0 < q ∧ (q : ℝ) = (tiles i).side := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' hd
  let W := Submodule.span ℚ ({1} : Set ℝ)
  have hs : (tiles i).side ∈ W := by
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).mp ?_
    intro φ hφ
    rw [Submodule.mem_dualAnnihilator] at hφ
    have h1 : φ 1 = 0 := hφ 1 (Submodule.subset_span (Set.mem_singleton _))
    have h := mixed ht φ
    rw [h1, Rat.cast_zero, zero_pow (by decide : 2 ≠ 0)] at h
    have hnon (j : Fin k) (_ : j ∈ univ) :
        0 ≤ φ (tiles j).side ^ 2 * (tiles j).side ^ d :=
      mul_nonneg (sq_nonneg _) (pow_nonneg (ht.1 j).1.le _)
    have hz := (sum_eq_zero_iff_of_nonneg hnon).mp h.symm i (mem_univ _)
    have hf := (mul_eq_zero.mp hz).resolve_right (pow_pos (ht.1 i).1 d).ne'
    exact_mod_cast sq_eq_zero_iff.mp hf
  obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp hs
  rw [Rat.smul_def, mul_one] at hq
  have hpos : (0 : ℝ) < q := hq.symm ▸ (ht.1 i).1
  exact ⟨q,by exact_mod_cast hpos, hq⟩

end Erdos769
