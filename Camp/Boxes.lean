import Camp.Setup
open Finset
namespace Erdos769

/-- On a finite set of endpoints every potential is a constant plus a cumulative sum. -/
lemma prefix_weights (s : Finset ℝ) (F : ℝ → ℝ) :
    ∃ (w : ℝ → ℝ) (c : ℝ), ∀ b ∈ s, F b = c + ∑ x ∈ s, if x < b then w x else 0 := by
  induction s using Finset.induction_on_min with
  | empty => exact ⟨0,0,by simp⟩
  | insert a s ha ih =>
    obtain ⟨w,c,hw⟩ := ih
    have han : a ∉ s := fun h => (ha _ h).false
    refine ⟨fun x => if x = a then c-F a else w x,F a,?_⟩
    intro b hb
    rw [sum_insert han]
    have hsum : (∑ x ∈ s, if x < b then (if x = a then c-F a else w x) else 0)
        = ∑ x ∈ s, if x < b then w x else 0 := by
      exact sum_congr rfl fun x hx => by rw [ite_eq_right (ha x hx).ne']
    rw [hsum]
    rcases mem_insert.mp hb with rfl|hb
    · have hzero : (∑ x ∈ s, if x < b then w x else 0) = 0 :=
        sum_eq_zero fun x hx => ite_eq_right (ha x hx).not_gt
      simp [hzero]
    · simp only [ite_eq_left (ha b hb), ite_true, hw b hb]
      ring

lemma interval_weights (s : Finset ℝ) (F : ℝ → ℝ) :
    ∃ w : s → ℝ, ∀ a ∈ s, ∀ b ∈ s, a ≤ b →
      (∑ x : s, if a ≤ x.val ∧ x.val < b then w x else 0) = F b - F a := by
  obtain ⟨w,c,hw⟩ := prefix_weights s F
  refine ⟨fun x => w x.val, fun a ha b hb hab => ?_⟩
  rw [hw b hb, hw a ha, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  rw [← sum_attach s (fun x => (if x < b then w x else 0) - (if x < a then w x else 0))]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x.val < a
  · simp [h, h.not_ge, h.trans_le hab]
  · simp [h, le_of_not_gt h]

/-- Product weights are finitely additive for the exact half-open model. -/
lemma box_identity {d k : ℕ} {tiles : Fin k → Cube d} (ht : IsTiling tiles)
    (F : Fin d → ℝ → ℝ) :
    (∏ j, (F j 1 - F j 0)) =
    ∑ i, ∏ j, (F j ((tiles i).lower j + (tiles i).side) - F j ((tiles i).lower j)) := by
  classical
  let s : Finset ℝ := insert 0 (insert 1 (univ.biUnion fun i : Fin k =>
    univ.biUnion fun j : Fin d => {(tiles i).lower j, (tiles i).lower j + (tiles i).side}))
  have h0 : (0:ℝ) ∈ s := mem_insert_self _ _
  have h1 : (1:ℝ) ∈ s := mem_insert_of_mem (mem_insert_self _ _)
  have hl (i : Fin k) (j : Fin d) : (tiles i).lower j ∈ s :=
    mem_insert_of_mem (mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr
      ⟨j,mem_univ _,mem_insert_self _ _⟩⟩))
  have hr (i : Fin k) (j : Fin d) : (tiles i).lower j + (tiles i).side ∈ s :=
    mem_insert_of_mem (mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr
      ⟨j,mem_univ _,mem_insert_of_mem (mem_singleton_self _)⟩⟩))
  choose w hw using fun j => interval_weights s (F j)
  let weight (x : Fin d → s) := ∏ j, w j (x j)
  have expand (a b : Fin d → ℝ) (ha : ∀ j, a j ∈ s) (hb : ∀ j, b j ∈ s)
      (hle : ∀ j, a j ≤ b j) :
      ∏ j, (F j (b j) - F j (a j)) =
        ∑ x : Fin d → s, if ∀ j, a j ≤ (x j).val ∧ (x j).val < b j then weight x else 0 := by
    calc
      _ = ∏ j, ∑ u : s, if a j ≤ u.val ∧ u.val < b j then w j u else 0 :=
        prod_congr rfl fun j _ => (hw j _ (ha j) _ (hb j) (hle j)).symm
      _ = _ := by
        rw [Fintype.prod_sum]
        refine sum_congr rfl fun x _ => ?_
        split_ifs with h
        · exact prod_congr rfl fun j _ => ite_eq_left (h j)
        · push Not at h
          obtain ⟨j,hj⟩ := h
          exact prod_eq_zero (mem_univ j) (ite_eq_right (fun h => (hj h.1).not_gt h.2))
  have left := expand (fun _ => 0) (fun _ => 1) (fun _ => h0) (fun _ => h1)
    (fun _ => zero_le_one)
  have right (i : Fin k) := expand (tiles i).lower
    (fun j => (tiles i).lower j + (tiles i).side) (hl i) (hr i)
    (fun _ => le_add_of_nonneg_right (ht.1 i).1.le)
  rw [left]
  simp_rw [right]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  let z := fun j => (x j).val
  by_cases h : InUnit z
  · obtain ⟨i,hi,hu⟩ := ht.2 z h
    unfold InUnit at h
    unfold Cube.Mem at hi
    dsimp [z] at h hi
    rw [ite_eq_left h, sum_eq_single i, ite_eq_left hi]
    · intro j _ hji
      exact ite_eq_right fun hj => hji (hu _ hj)
    · simp
  · unfold InUnit at h
    dsimp [z] at h
    rw [ite_eq_right h]
    symm
    refine sum_eq_zero fun i _ => ite_eq_right fun hi => h fun j => ?_
    have hj := (ht.1 i).2 j
    exact ⟨hj.1.trans (hi j).1, (hi j).2.trans_le hj.2⟩

end Erdos769
