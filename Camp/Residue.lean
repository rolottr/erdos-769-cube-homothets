import Camp.Rational
open Finset
namespace Erdos769

theorem integer_sides {n k : ℕ} (hn : 2 ≤ n) {tiles : Fin k → Cube n}
    (ht : IsTiling tiles) :
    ∃ (L : ℕ) (a : Fin k → ℕ), 0 < L ∧ ∀ i, 0 < a i ∧ L * (tiles i).side = (a i : ℝ) := by
  choose q hq he using rational_side hn ht
  let L := ∏ i, (q i).den
  have hl : 0 < L := prod_pos fun i _ => (q i).den_pos
  have hex (i : Fin k) : ∃ a : ℕ, 0 < a ∧ L * (tiles i).side = (a : ℝ) := by
    obtain ⟨r,hr⟩ : (q i).den ∣ L := dvd_prod_of_mem _ (mem_univ i)
    have hnum : 0 < (q i).num := Rat.num_pos.mpr (hq i)
    have hr0 : 0 < r := Nat.pos_of_ne_zero (fun h => by simp [h] at hr; omega)
    refine ⟨(q i).num.toNat * r, Nat.mul_pos (by omega) hr0, ?_⟩
    rw [hr, ← he i, Rat.cast_def, Nat.cast_mul, Nat.cast_mul, ← Int.cast_natCast (q i).num.toNat, Int.toNat_of_nonneg hnum.le]
    have := (q i).den_pos
    field_simp
  choose a ha using hex
  exact ⟨L,a,hl,ha⟩

theorem integer_volume {n k L : ℕ} {tiles : Fin k → Cube n} (ht : IsTiling tiles)
    (a : Fin k → ℕ) (ha : ∀ i, L * (tiles i).side = (a i : ℝ)) :
    ∑ i, (a i)^n = L^n := by
  suffices (∑ i, (a i : ℝ)^n) = (L : ℝ)^n by exact_mod_cast this
  simp_rw [← ha, mul_pow]
  rw [← mul_sum, volume ht, mul_one]

/-- At every integral scale the unit tiles modulo p have a prescribed count.
No primality or coprimality assumption is imposed on the outer scale L. -/
theorem count_units_mod {p k L : ℕ} (hp : p.Prime) {tiles : Fin k → Cube (p-1)}
    (ht : IsTiling tiles) (a : Fin k → ℕ) (ha : ∀ i, L * (tiles i).side = (a i : ℝ)) :
    #(univ.filter (fun i => ¬ p ∣ a i)) ≡ (if p ∣ L then 0 else 1) [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  have hpow (x : ℕ) : (x : ZMod p)^(p-1) = if p ∣ x then 0 else 1 := by
    split_ifs with h
    · rw [(ZMod.natCast_eq_zero_iff x p).mpr h, zero_pow (by have := hp.two_le; omega)]
    exact ZMod.pow_card_sub_one_eq_one (mt (ZMod.natCast_eq_zero_iff x p).mp h)
  have he := congrArg (fun z : ℕ => (z : ZMod p)) (integer_volume ht a ha)
  push_cast at he
  simp_rw [hpow] at he
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [card_eq_sum_ones (univ.filter (fun i => ¬ p ∣ a i)),sum_filter]
  simpa [apply_ite (Nat.cast : ℕ → ZMod p)] using he

theorem off_residue {p k L : ℕ} (hp : p.Prime) {tiles : Fin k → Cube (p-1)}
    (ht : IsTiling tiles) (a : Fin k → ℕ) (ha : ∀ i, L * (tiles i).side = (a i : ℝ))
    (hk : ¬ k ≡ 1 [MOD p]) : p ∣ L ∨ ∃ i, p ∣ a i := by
  by_contra! h
  have he := count_units_mod hp ht a ha
  exact hk (by simpa [h.1,h.2] using he)

end Erdos769
