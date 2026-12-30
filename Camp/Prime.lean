import Camp.Density
import Camp.Grid

open Finset Nat
namespace Erdos769

/-- Count distinct representatives of roots using the cyclic unit group.
The unit group construction follows Star Fleet Math, OddGcdTruncation. -/
lemma root_count {q p x : ℕ} (hq : q.Prime) (hx : x < q) :
    #(initial {i : ℕ | (i : ZMod q)^p = 1} x) ≤ (q-1).gcd p := by
  let S := initial {i : ℕ | (i : ZMod q)^p = 1} x
  let : Fact q.Prime := ⟨hq⟩
  let : IsCyclic (ZMod q)ˣ := ZMod.isCyclic_units_prime hq
  let H := (powMonoidHom p : (ZMod q)ˣ →* (ZMod q)ˣ).ker
  have cop (i : S) : i.val.Coprime q :=
    (Nat.coprime_of_lt_prime (mem_initial.mp i.property).1.1.ne'
      ((mem_initial.mp i.property).1.2.trans_lt hx) hq).symm
  let f : S → H := fun i => ⟨ZMod.unitOfCoprime i.val (cop i), by
    apply MonoidHom.mem_ker.mpr
    rw [powMonoidHom_apply]
    apply Units.ext
    have hh : (i.val : ZMod q)^p = 1 := (mem_initial.mp i.property).2
    simpa [ZMod.coe_unitOfCoprime] using hh⟩
  have hinj : Function.Injective f := by
    intro i j h
    have hz : (i.val : ZMod q) = (j.val : ZMod q) := by
      simpa [f, ZMod.coe_unitOfCoprime] using
        congrArg (fun z : H => ((z.val : (ZMod q)ˣ) : ZMod q)) h
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt ((mem_initial.mp i.property).1.2.trans_lt hx),
        ZMod.val_natCast_of_lt ((mem_initial.mp j.property).1.2.trans_lt hx)] at hv
    exact Subtype.ext hv
  have hh := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_coe, ← Nat.card_eq_fintype_card (α := H)] at hh
  unfold H at hh
  rw [IsCyclic.card_powMonoidHom_ker, Nat.card_eq_fintype_card, ZMod.card_units] at hh
  exact hh

lemma exclude_small_cofactor {p q K : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hap : p ≡ 1 [MOD (K+1).factorial]) (hd : p ∣ q-1) :
    K*p < q := by
  obtain ⟨k,hk⟩ := hd
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hqeq : q = 1+p*k := by omega
  by_contra! h
  have hk0 : 0 < k := by
    by_contra! hz
    simp [show k = 0 by omega] at hk
    omega
  have hkK : k ≤ K := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    rw [mul_comm p K]
    omega
  have hd' := Nat.dvd_factorial (Nat.succ_pos k) (Nat.succ_le_succ hkK)
  have he := Nat.ModEq.of_dvd hd' hap
  obtain ⟨r, hr⟩ := (Nat.modEq_iff_exists_eq_add (by omega : 1 ≤ p)).mp he.symm
  have hdiv : k+1 ∣ q := by
    refine ⟨1+r*k, ?_⟩
    rw [hqeq, hr, Nat.succ_eq_add_one]
    ring
  have hlt : k+1 < q := by nlinarith
  rcases (Nat.dvd_prime hq).mp hdiv with h1|h1 <;> omega

/-- If all small bases are roots, a prime exponent forces the characteristic
to be 1 modulo that exponent. -/
lemma roots_force_dvd {p q M : ℕ} (hp : p.Prime) (hq : q.Prime) (hm : 2 ≤ M)
    (hall : ∀ i : ℕ, 0 < i → i ≤ M → (i : ZMod q)^p = 1) :
    p ∣ q-1 := by
  have hqM : M < q := by
    by_contra! h
    have : Fact q.Prime := ⟨hq⟩
    have he := hall q hq.pos h
    simp [hp.ne_zero] at he
  have hc := root_count (p := p) hq hqM
  have he : initial {i : ℕ | (i : ZMod q)^p = 1} M = Ioc 0 M := by
    ext i
    rw [mem_initial, mem_Ioc]
    exact ⟨And.left, fun h => ⟨h, hall i h.1 h.2⟩⟩
  rw [he, Nat.card_Ioc, Nat.sub_zero] at hc
  rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right (q-1) p) with hg|hg
  · omega
  · exact hg ▸ Nat.gcd_dvd_left (q-1) p

theorem progression_gcd {t p y K : ℕ} (hp : p.Prime)
    (hK : t.factorial < K) (hap : p ≡ 1 [MOD (K+1).factorial])
    (hy : 2 ≤ y) (hx : K*p ≤ y^t) :
    (Icc 2 (y^10)).gcd (fun j => j^p-1) = 1 := by
  by_contra hne
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hne
  have hall (j : ℕ) (hj : 0 < j) (hjm : j ≤ y^10) : (j : ZMod q)^p = 1 := by
    by_cases hj1 : j = 1
    · simp [hj1]
    have hdiv : q ∣ j^p-1 :=
      (Finset.dvd_gcd_iff.mp hd) j (mem_Icc.mpr ⟨by omega,hjm⟩)
    obtain ⟨a,ha⟩ := hdiv
    have hpos := pow_pos hj p
    have he : j^p = 1+q*a := by omega
    simpa using congrArg (fun n : ℕ => (n : ZMod q)) he
  have hbig := exclude_small_cofactor hp hq hap
    (roots_force_dvd hp hq (hy.trans (Nat.le_self_pow (by decide) _)) hall)
  have hc := (root_count (p := p) hq hbig).trans (Nat.le_of_dvd hp.pos (Nat.gcd_dvd_right _ _))
  have hdensity := factorial_density hy (S := {i : ℕ | (i : ZMod q)^p = 1}) hall
    (by
      intro i hi j hj hjm
      change (i : ZMod q)^p = 1 at hi
      change (↑(i*j) : ZMod q)^p = 1
      rw [Nat.cast_mul, mul_pow, hi, hall j hj hjm, one_mul]) t _ hx
  exact (not_lt_of_ge (hdensity.trans (Nat.mul_le_mul_left _ hc)))
    (Nat.mul_lt_mul_of_pos_right hK hp.pos)

theorem cutoff_from_gcd {n M : ℕ} (hn : 0 < n) (hM : 2 ≤ M)
    (hg : (Icc 2 M).gcd (fun j => j^n-1) = 1) :
    ∃ c, IsCutoff n c ∧ c ≤ (M^4)^n := by
  let S := AddSubmonoid.closure (regularIncrements n)
  have ha : 0 < 2 ^ n - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hn.ne')
  have hres := AddSubmonoid.bounded_residues_of_finset_gcd_one S (Icc 2 M)
    (fun j => j^n-1) (L := M^n) ha hg
    (by intro i hi; exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_left (mem_Icc.mp hi).2 n))
    (by intro i hi; exact regularIncrement_mem (lt_of_lt_of_le (by decide) (mem_Icc.mp hi).1))
  have hs : 2^n-1 ∈ S := regularIncrement_mem (by decide : 0 < 2)
  obtain ⟨c,hc,hb⟩ := exists_cutoff_le_of_regularIncrement_conductor
    (AddSubmonoid.all_ge_of_bounded_complete_residues S ha hs hres)
  refine ⟨c,hc,hb.trans ?_⟩
  have hm : M ≤ M^n := Nat.le_self_pow hn.ne' _
  have hm' : #(Icc 2 M) ≤ M^n := by rw [Nat.card_Icc]; omega
  have h2 := Nat.pow_le_pow_left hM n
  have h3 := Nat.mul_le_mul_right (M^n)
    (Nat.mul_le_mul hm' (show 2^n-1-1 ≤ M^n by omega))
  rw [← pow_mul, mul_comm 4, pow_mul]
  have h4 : 1 < M^n := by omega
  exact Nat.succ_le_of_lt (h3.trans_lt (by
    rw [show M^n * M^n * M^n = (M^n)^3 by ring]
    exact pow_lt_pow_right₀ h4 (by decide)))

theorem exists_cutoff (n : ℕ) (hn : 0 < n) : ∃ c, IsCutoff n c := by
  have h2 : 1 < 2^n := one_lt_pow₀ (by decide) hn.ne'
  suffices (Icc 2 (2^n)).gcd (fun j => j^n-1) = 1 by
    obtain ⟨c,hc,_⟩ := cutoff_from_gcd hn h2 this
    exact ⟨c,hc⟩
  by_contra hne
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hne
  have hdiv : q ∣ 2^n-1 := Finset.dvd_gcd_iff.mp hd 2 (mem_Icc.mpr ⟨le_rfl,h2⟩)
  have hqle := Nat.le_of_dvd (by omega : 0 < 2^n-1) hdiv
  have hdiv' : q ∣ q^n-1 :=
    Finset.dvd_gcd_iff.mp hd q (mem_Icc.mpr ⟨hq.two_le,by omega⟩)
  have hdq := dvd_pow_self q hn.ne'
  have := Nat.dvd_sub hdq hdiv'
  rw [Nat.sub_sub_self (Nat.one_le_pow _ _ hq.pos)] at this
  exact hq.not_dvd_one this

lemma cutoff_unique {n c c' : ℕ} (hc : IsCutoff n c) (hc' : IsCutoff n c') : c = c' := by
  rcases lt_trichotomy c c' with h|h|h
  · exact False.elim ((hc'.2.resolve_left (by omega)) (hc.1 _ (by omega)))
  · exact h
  · exact False.elim ((hc.2.resolve_left (by omega)) (hc'.1 _ (by omega)))

theorem small_cutoff_on_primes (t N : ℕ) (ht : 0 < t) :
    ∃ p c : ℕ, p.Prime ∧ N < p ∧ IsCutoff p c ∧ c^t ≤ p^(80*p) := by
  let K := t.factorial + 1
  obtain ⟨p,hp,hlarge,hap⟩ := Nat.exists_prime_gt_modEq_one (N + 2^t*K)
    (Nat.factorial_pos (K+1)).ne'
  have hK : 0 < K := Nat.succ_pos _
  have hex : ∃ y : ℕ, K*p ≤ y^t := ⟨K*p,Nat.le_self_pow ht.ne' _⟩
  let y := Nat.find hex
  have hx : K*p ≤ y^t := Nat.find_spec hex
  have hkp : 1 < K*p := hp.one_lt.trans_le (Nat.le_mul_of_pos_left _ hK)
  have hy : 2 ≤ y := by
    by_contra! h
    have hu := Nat.pow_le_pow_left (show y ≤ 1 by omega) t
    rw [one_pow] at hu
    omega
  have hm : (y-1)^t < K*p := lt_of_not_ge (Nat.find_min hex (show y-1 < y by omega))
  have hu : y^t ≤ p^2 := by
    calc
      _ ≤ (2*(y-1))^t := Nat.pow_le_pow_left (by omega) _
      _ = 2^t * (y-1)^t := mul_pow _ _ _
      _ ≤ 2^t * (K*p) := Nat.mul_le_mul_left _ hm.le
      _ ≤ p^2 := by rw [← mul_assoc, sq]; exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨c,hc,hb⟩ := cutoff_from_gcd hp.pos (hy.trans (Nat.le_self_pow (by decide) _))
    (progression_gcd hp (show t.factorial < K by omega) hap hy hx)
  refine ⟨p,c,hp,by omega,hc, (Nat.pow_le_pow_left hb t).trans ?_⟩
  calc
    _ = (y^t)^(40*p) := by simp only [← pow_mul]; ring_nf
    _ ≤ (p^2)^(40*p) := Nat.pow_le_pow_left hu _
    _ = p^(80*p) := by rw [← pow_mul]; ring_nf
end Erdos769
