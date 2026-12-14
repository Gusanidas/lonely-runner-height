module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace LonelyRunner

open Finset

/-- Distinct exponent vectors give a sub-sum of the product of their local sums. -/
theorem coordinate_product_bound {I α β : Type*} [Fintype I] [DecidableEq β] (T : Finset α)
    (key : α → I → β) (w : I → β → ℝ) (hw : ∀ i j,0 ≤ w i j) (hi : Set.InjOn key (T:Set α)) :
    (∑ a ∈ T,∏ i,w i (key a i)) ≤ ∏ i,∑ j ∈ T.image (fun a => key a i), w i j := by
  classical
  let V (i : I) := T.image (fun a => key a i)
  have hsub : T.image key ⊆ Fintype.piFinset V := by
    intro f hf; obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hf
    exact Fintype.mem_piFinset.mpr (fun i => Finset.mem_image_of_mem _ ha)
  rw [Finset.prod_univ_sum]
  calc
    _ = ∑ f ∈ T.image key,∏ i,w i (f i) := (Finset.sum_image hi).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun f _ _ => Finset.prod_nonneg (fun i _ => hw i (f i)))

theorem geometric_coordinate_bound {α : Type*} (U : Finset α) (j : α → ℕ) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (hj : Set.InjOn j (U:Set α)) : ∑ v ∈ U,r^(j v) ≤ 1/(1-r) := by
  classical
  have H := sum_le_hasSum (U.image j) (fun n _ => pow_nonneg hr n) (hasSum_geometric_of_lt_one hr hr1)
  rwa [Finset.sum_image hj,← one_div] at H

/-- Local Euler factor for a coprime numerator/denominator exponent pair. -/
theorem signed_coordinate_sum (U : Finset (ℕ × ℕ)) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (hU : ∀ z ∈ U,z.1=0 ∨ z.2=0) :
    (∑ z ∈ U,r^(z.1+z.2)) ≤ (1+r)/(1-r) := by
  let A := U.filter (fun z => z.1=0)
  let B := U.filter (fun z => ¬z.1=0)
  have hA : Set.InjOn Prod.snd (A:Set (ℕ × ℕ)) := by
    intro v hv w hw he; exact Prod.ext ((Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hw).2.symm) he
  have hB (z : ℕ × ℕ) (hz : z ∈ B) : z.2=0 := (hU z (Finset.mem_filter.mp hz).1).resolve_left (Finset.mem_filter.mp hz).2
  have hI : Set.InjOn (fun z : ℕ × ℕ => z.1-1) (B:Set (ℕ × ℕ)) := by
    intro v hv w hw he; dsimp at he
    have H := (Finset.mem_filter.mp hv).2; have J := (Finset.mem_filter.mp hw).2
    exact Prod.ext (by omega) ((hB _ hv).trans (hB _ hw).symm)
  have hrowA (z : ℕ × ℕ) (hz : z ∈ A) : r^(z.1+z.2)=r^z.2 := by rw [(Finset.mem_filter.mp hz).2,zero_add]
  have hrowB (z : ℕ × ℕ) (hz : z ∈ B) : r^(z.1+z.2)=r^(z.1-1)*r := by
    have H := (Finset.mem_filter.mp hz).2
    rw [hB _ hz,add_zero,← pow_succ]; congr 1; omega
  have H := Finset.sum_filter_add_sum_filter_not U (fun z => z.1=0) (fun z => r^(z.1+z.2))
  change (∑ z ∈ A,_)+(∑ z ∈ B,_) = _ at H
  rw [← H,Finset.sum_congr rfl hrowA,Finset.sum_congr rfl hrowB,← Finset.sum_mul]
  exact (add_le_add (geometric_coordinate_bound A _ hr hr1 hA) (mul_le_mul_of_nonneg_right (geometric_coordinate_bound B _ hr hr1 hI) hr)).trans_eq (by ring)

/-- One-sided, positive, and pivot coordinates are geometric sums once the exponent
is known to determine the local pair. -/
theorem one_sided_coordinate_sum (U : Finset (ℕ × ℕ)) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (offset : ℕ)
    (hU : ∀ z ∈ U,z.1=0) (ho : ∀ z ∈ U,offset ≤ z.2) :
    (∑ z ∈ U,r^(z.1+z.2-offset)) ≤ 1/(1-r) := by
  apply geometric_coordinate_bound U _ hr hr1
  intro v hv w hw he
  change v.1+v.2-offset=w.1+w.2-offset at he
  rw [hU v hv,hU w hw,zero_add,zero_add] at he
  exact Prod.ext ((hU _ hv).trans (hU _ hw).symm) (by have := ho v hv; have := ho w hw; omega)

theorem positive_coordinate_sum (U : Finset (ℕ × ℕ)) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (hU : ∀ z ∈ U, z.2=0 ∧ 0 < z.1) :
    (∑ z ∈ U,r^(z.1+z.2-1)) ≤ 1/(1-r) := by
  apply geometric_coordinate_bound U _ hr hr1
  intro v hv w hw he
  change v.1+v.2-1=w.1+w.2-1 at he
  rw [(hU v hv).1,(hU w hw).1,add_zero,add_zero] at he
  exact Prod.ext (by have := (hU v hv).2; have := (hU w hw).2; omega) ((hU _ hv).1.trans (hU _ hw).1.symm)

end LonelyRunner
