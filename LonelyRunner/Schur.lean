module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

open Finset

namespace LonelyRunner

/-- The weighted Schur estimate on the all-ones test vectors, stated directly
for a finite bipartite graph. -/
theorem schur_edge_count {α β : Type*} [DecidableEq α] [DecidableEq β]
    (L : Finset α) (R : Finset β) (E : Finset (α × β)) (hE : E ⊆ L ×ˢ R)
    (l : α → ℝ) (r : β → ℝ) (hl : ∀ x ∈ L, 0 < l x) (hr : ∀ y ∈ R, 0 < r y) {C : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ x ∈ L, ∑ e ∈ E with e.1 = x, r e.2 ≤ C*l x)
    (hcol : ∀ y ∈ R, ∑ e ∈ E with e.2 = y, l e.1 ≤ C*r y) :
    (E.card:ℝ)^2 ≤ C^2 * L.card * R.card := by
  have hL (e) (he : e ∈ E) := (Finset.mem_product.mp (hE he)).1
  have hR (e) (he : e ∈ E) := (Finset.mem_product.mp (hE he)).2
  have hrow' : (∑ e ∈ E, r e.2 / l e.1) ≤ L.card*C := by
    rw [← Finset.sum_fiberwise_of_maps_to hL]
    calc
      _ ≤ ∑ _x ∈ L, C := by
        apply Finset.sum_le_sum; intro x hx
        calc
          _ = (∑ e ∈ E with e.1 = x, r e.2)/l x := by
            simp only [div_eq_mul_inv, Finset.sum_mul]; apply Finset.sum_congr rfl; intro e he; rw [(Finset.mem_filter.mp he).2]
          _ ≤ _ := (div_le_iff₀ (hl x hx)).mpr (hrow x hx)
      _ = _ := by simp
  have hcol' : (∑ e ∈ E, l e.1 / r e.2) ≤ R.card*C := by
    rw [← Finset.sum_fiberwise_of_maps_to hR]
    calc
      _ ≤ ∑ _y ∈ R, C := by
        apply Finset.sum_le_sum; intro y hy
        calc
          _ = (∑ e ∈ E with e.2 = y, l e.1)/r y := by
            simp only [div_eq_mul_inv, Finset.sum_mul]; apply Finset.sum_congr rfl; intro e he; rw [(Finset.mem_filter.mp he).2]
          _ ≤ _ := (div_le_iff₀ (hr y hy)).mpr (hcol y hy)
      _ = _ := by simp
  have H := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul E
    (f := fun e => r e.2 / l e.1) (g := fun e => l e.1 / r e.2) (r := fun _ => (1:ℝ))
    (fun e he => (div_pos (hr _ (hR e he)) (hl _ (hL e he))).le)
    (fun e he => (div_pos (hl _ (hL e he)) (hr _ (hR e he))).le)
    (fun e he => by rw [div_mul_div_comm]; field_simp [(hl _ (hL e he)).ne', (hr _ (hR e he)).ne']; ring_nf; rfl)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at H
  have hsum : 0 ≤ ∑ e ∈ E, l e.1/r e.2 := Finset.sum_nonneg fun e he => (div_pos (hl _ (hL e he)) (hr _ (hR e he))).le
  exact H.trans ((mul_le_mul hrow' hcol' hsum (mul_nonneg (Nat.cast_nonneg _) hC)).trans_eq (by ring))

/-- Exact positive weights for the axis/interior matrix `[[i,j],[4a,j]]`. -/
theorem schur_two_type_weights {a i j : ℝ} (ha : 0 < a) (hj : 0 < j) :
    let D := (i+j+Real.sqrt ((i-j)^2+16*a*j))/2
    0 < D-j ∧ i*(D-j)+j*(4*a) = D*(D-j) ∧ (4*a)*(D-j)+j*(4*a) = D*(4*a) := by
  dsimp only
  let s := Real.sqrt ((i-j)^2+16*a*j)
  have hs : s^2 = (i-j)^2+16*a*j := Real.sq_sqrt (by positivity)
  have hs' : 0 ≤ s := Real.sqrt_nonneg _
  have hgap : |i-j| < s := by
    apply (sq_lt_sq₀ (abs_nonneg _) hs').mp
    rw [sq_abs,hs]; linarith [mul_pos ha hj]
  change 0 < (i+j+s)/2-j ∧ _
  refine ⟨by linarith [(abs_lt.mp hgap).1],?_,?_⟩
  · change i*((i+j+s)/2-j)+j*(4*a) = (i+j+s)/2*((i+j+s)/2-j); nlinarith only [hs]
  · ring

end LonelyRunner
