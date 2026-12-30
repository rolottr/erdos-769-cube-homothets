import Camp.Prime

open Filter
open scoped Topology
namespace Erdos769

theorem cutoff_positive {n c : ℕ} (hc : IsCutoff n c) : 0 < c := by
  by_contra! h
  obtain ⟨_,_,hcov⟩ := hc.1 0 h
  obtain ⟨i,_⟩ := hcov (fun _ => 0) (by intro j; norm_num)
  exact Fin.elim0 i

theorem cutoff_function_exists : ∃ c : ℕ → ℕ, ∀ n, 0 < n → IsCutoff n (c n) := by
  classical
  exact ⟨fun n => if h : 0 < n then Classical.choose (exists_cutoff n h) else 0,
    fun n hn => by simp only [dite_eq_left hn]; exact Classical.choose_spec (exists_cutoff n hn)⟩

theorem small_growth_frequently {c : ℕ → ℕ} (hc : ∀ n, 0 < n → IsCutoff n (c n))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ n : ℕ in atTop, n.Prime ∧ Real.log (c n) / (n * Real.log n) < ε := by
  obtain ⟨t,ht⟩ := exists_nat_gt (80 / ε)
  have ht0 : (0 : ℝ) < t := lt_trans (by positivity) ht
  have he := (div_lt_iff₀ hε).mp ht
  refine frequently_atTop.2 fun N => ?_
  obtain ⟨p,b,hp,hN,hb,hs⟩ := small_cutoff_on_primes t N (by exact_mod_cast ht0)
  rw [← cutoff_unique (hc p hp.pos) hb] at hs
  refine ⟨p,hN.le,hp,?_⟩
  have cp := cutoff_positive (hc p hp.pos)
  have hpl := Real.log_pos (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
  have hp0 := hp.pos
  have h := Real.log_le_log (by positivity : 0 < (↑((c p)^t : ℕ) : ℝ))
    (show (↑((c p)^t : ℕ) : ℝ) ≤ ↑(p^(80*p) : ℕ) by exact_mod_cast hs)
  rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, Nat.cast_mul,
    Nat.cast_ofNat] at h
  rw [div_lt_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_left _ ht0.le
  have hlt := mul_lt_mul_of_pos_right he (show (0:ℝ) < p * Real.log p by positivity)
  exact h.trans_lt (by linarith only [hlt])

theorem cutoff_liminf_zero {c : ℕ → ℕ} (hc : ∀ n, 0 < n → IsCutoff n (c n)) :
    liminf (fun n : ℕ => Real.log (c n) / (n * Real.log n)) atTop = 0 := by
  let f := fun n : ℕ => Real.log (c n) / (n * Real.log n)
  have hn : ∀ᶠ n : ℕ in atTop, 0 ≤ f n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hc' : 1 ≤ c n := cutoff_positive (hc n hn)
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hc'))
      (mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast hn)))
  have hb : atTop.IsBoundedUnder (· ≥ ·) f := ⟨0, hn⟩
  have hf (ε : ℝ) (he : 0 < ε) : ∃ᶠ n in atTop, f n < ε :=
    (small_growth_frequently hc he).mono fun _ h => h.2
  have hu : atTop.IsCoboundedUnder (· ≥ ·) f :=
    IsCoboundedUnder.of_frequently_le ((hf 1 one_pos).mono fun _ h => h.le)
  exact le_antisymm ((liminf_le_iff hu hb).mpr hf) (le_liminf_of_le hu hn)

/-- The only possible value of the limit in the growth-rate question. -/
theorem only_zero {c : ℕ → ℕ} (hc : ∀ n, 0 < n → IsCutoff n (c n))
    {γ : ℝ} (h : Tendsto (fun n : ℕ => Real.log (c n) / (n * Real.log n)) atTop (𝓝 γ)) :
    γ = 0 := h.liminf_eq.symm.trans (cutoff_liminf_zero hc)

end Erdos769
