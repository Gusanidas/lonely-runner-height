module

public import LonelyRunner.EulerCoordinates

@[expose] public section

namespace LonelyRunner

open Finset
variable {I α : Type*} [Fintype I] [LinearOrder I]

private def digitWeight (l : I → ℝ) (p i : I) (z : ℕ × ℕ) :=
  l i ^ (z.1+z.2-(if i=p then 1 else 0))

/-- Sum of the signed smooth remainders whose numerator is still nontrivial at the stopping point. -/
theorem numerator_euler_charge (T : Finset α) (key : α → I → ℕ × ℕ) (pivot : α → I) (l : I → ℝ)
    (hl : ∀ i, 0 ≤ l i ∧ l i < 1) (hi : Set.InjOn key (T:Set α))
    (haxis : ∀ t ∈ T,∀ i,(key t i).1=0 ∨ (key t i).2=0)
    (hpos : ∀ t ∈ T, 0 < (key t (pivot t)).1)
    (hmin : ∀ t ∈ T,∀ i < pivot t,(key t i).1=0) :
    (∑ t ∈ T,∏ i, l i ^ ((key t i).1+(key t i).2-(if i=pivot t then 1 else 0))) ≤
      (∏ i,(1+l i)/(1-l i)) * ∑ p : I, ∏ i : I, (if i ≤ p then (1+l i)⁻¹ else 1) := by
  classical
  let Z := ∏ i,(1+l i)/(1-l i)
  have he (p : I) : (∑ t ∈ T.filter (fun t => pivot t=p),∏ i,digitWeight l p i (key t i)) ≤
      Z*∏ i : I, (if i ≤ p then (1+l i)⁻¹ else 1) := by
    let U := T.filter (fun t => pivot t=p)
    let V (i : I) := U.image (fun t => key t i)
    have hprod := coordinate_product_bound U key (digitWeight l p)
      (fun i z => pow_nonneg (hl i).1 _) (hi.mono (Finset.filter_subset _ _))
    apply hprod.trans
    have hlocal (i : I) : (∑ z ∈ V i,digitWeight l p i z) ≤
        (1+l i)/(1-l i)*(if i ≤ p then (1+l i)⁻¹ else 1) := by
      have ha (z : ℕ × ℕ) (hz : z ∈ V i) : z.1=0 ∨ z.2=0 := by
        obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz; exact haxis t (Finset.mem_filter.mp ht).1 i
      rcases lt_trichotomy i p with h|h|h
      · have H := one_sided_coordinate_sum (V i) (hl i).1 (hl i).2 0 (fun z hz => by
          obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
          exact hmin t (Finset.mem_filter.mp ht).1 i ((Finset.mem_filter.mp ht).2 ▸ h)) (fun _ _ => Nat.zero_le _)
        simp only [digitWeight,ite_eq_right h.ne,ite_eq_left h.le,Nat.sub_zero] at H ⊢
        exact H.trans_eq (by field_simp [show 1+l i ≠ 0 by linarith [(hl i).1]])
      · subst i
        have H := positive_coordinate_sum (V p) (hl p).1 (hl p).2 (fun z hz => by
          obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
          have hp : 0 < (key t p).1 := (Finset.mem_filter.mp ht).2 ▸ hpos t (Finset.mem_filter.mp ht).1
          exact ⟨(haxis t (Finset.mem_filter.mp ht).1 p).resolve_left hp.ne',hp⟩)
        simp only [digitWeight,ite_true,le_refl] at H ⊢
        exact H.trans_eq (by field_simp [show 1+l p ≠ 0 by linarith [(hl p).1]])
      · have H := signed_coordinate_sum (V i) (hl i).1 (hl i).2 ha
        simpa [digitWeight,h.ne',h.not_ge] using H
    rw [show Z = ∏ i,(1+l i)/(1-l i) from rfl,← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀
    · intro i _; exact Finset.sum_nonneg fun z _ => pow_nonneg (hl i).1 _
    · intro i _; exact hlocal i
  have H := Finset.sum_le_sum (s := (Finset.univ:Finset I)) (fun p _ => he p)
  rw [← Finset.mul_sum] at H
  apply le_trans _ H
  apply le_of_eq
  rw [← Finset.sum_fiberwise_of_maps_to (s := T) (t := (Finset.univ:Finset I)) (g := pivot) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl; intro p _
  apply Finset.sum_congr rfl; intro t ht; simp only [digitWeight,(Finset.mem_filter.mp ht).2]

/-- Pure denominator remainders omit every prime before their pivot. -/
theorem denominator_euler_charge (T : Finset α) (key : α → I → ℕ) (pivot : α → I) (l : I → ℝ)
    (hl : ∀ i,0 ≤ l i ∧ l i < 1) (hi : Set.InjOn key (T:Set α))
    (hpos : ∀ t ∈ T, 0 < key t (pivot t)) (hmin : ∀ t ∈ T,∀ i < pivot t,key t i=0) :
    (∑ t ∈ T,∏ i,l i^(key t i-(if i=pivot t then 1 else 0))) ≤
      (∏ i,1/(1-l i)) * ∑ p : I, ∏ i : I,(if i < p then 1-l i else 1) := by
  classical
  let Z := ∏ i,1/(1-l i)
  let w (p i : I) (z : ℕ) := l i^(z-(if i=p then 1 else 0))
  have he (p : I) : (∑ t ∈ T.filter (fun t => pivot t=p),∏ i,w p i (key t i)) ≤
      Z*∏ i : I,(if i < p then 1-l i else 1) := by
    let U := T.filter (fun t => pivot t=p)
    let V (i : I) := U.image (fun t => key t i)
    have H := coordinate_product_bound U key (w p) (fun i z => pow_nonneg (hl i).1 _) (hi.mono (Finset.filter_subset _ _))
    apply H.trans
    rw [show Z = ∏ i,1/(1-l i) from rfl,← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀
    · intro i _; exact Finset.sum_nonneg (fun z _ => pow_nonneg (hl i).1 _)
    · intro i _
      by_cases h : i < p
      · have hsub : V i ⊆ {0} := by
          intro z hz; obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
          exact Finset.mem_singleton.mpr (hmin t (Finset.mem_filter.mp ht).1 i ((Finset.mem_filter.mp ht).2 ▸ h))
        have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := w p i) hsub (fun z _ _ => pow_nonneg (hl i).1 _)
        simpa [w,h,h.ne,sub_ne_zero.mpr (hl i).2.ne'] using hh
      · let offset := if i=p then 1 else 0
        have hlo (z : ℕ) (hz : z ∈ V i) : offset ≤ z := by
          obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz; dsimp [offset]; split_ifs with heq
          · subst i; exact (Finset.mem_filter.mp ht).2 ▸ hpos t (Finset.mem_filter.mp ht).1
          · exact Nat.zero_le _
        have hin : Set.InjOn (fun z => z-offset) (V i:Set ℕ) := by
          intro a ha b hb heq; dsimp at heq; have := hlo a ha; have := hlo b hb; omega
        have hh := geometric_coordinate_bound (V i) (fun z => z-offset) (hl i).1 (hl i).2 hin
        simpa [w,offset,h] using hh
  have H := Finset.sum_le_sum (s := (Finset.univ:Finset I)) (fun p _ => he p)
  rw [← Finset.mul_sum] at H
  apply le_trans _ H; apply le_of_eq
  rw [← Finset.sum_fiberwise_of_maps_to (s := T) (t := (Finset.univ:Finset I)) (g := pivot) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl; intro p _
  apply Finset.sum_congr rfl; intro t ht; simp only [w,(Finset.mem_filter.mp ht).2]

end LonelyRunner
