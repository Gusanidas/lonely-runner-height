module

public import LonelyRunner.WeightedPacking
public import LonelyRunner.BoxWeight
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace LonelyRunner

open Real Finset

noncomputable def boxKernel (R : ℝ) := min (4*Real.sqrt R) (2+(21/5)*Real.log (max R (37/5)))

private theorem exp_two_bound : exp 2 ≤ 37/5 := by
  rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
  have H := Real.exp_one_lt_d9
  nlinarith only [H,Real.exp_pos 1,mul_self_le_mul_self (exp_pos 1).le H.le]

theorem boxKernel_nonneg (R : ℝ) : 0 ≤ boxKernel R := by
  apply le_min (by positivity)
  have H := Real.log_nonneg ((by norm_num : (1:ℝ) ≤ 37/5).trans (le_max_right R _))
  positivity

theorem boxKernel_mono : Monotone boxKernel := by
  intro r s h
  apply min_le_min (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by norm_num))
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Real.log_le_log ((by norm_num : (0:ℝ) < 37/5).trans_le (le_max_right _ _)) (max_le_max_right _ h)

/-- The complete weighted bound for a single interior neighbor set, including small budget ratios. -/
theorem hyperbola_kernel_bound {ι : Type*} (T : Finset ι) (f g : ι → ℝ) {b X Y L : ℝ}
    (hb : 0 ≤ b) (hX : 0 < X) (hY : 0 < Y) (hL : 0 < L)
    (hf : ∀ i ∈ T,0 < f i ∧ f i ≤ X) (hg : ∀ i ∈ T,0 < g i ∧ g i ≤ Y)
    (hprod : ∀ i ∈ T,f i*g i ≤ L)
    (hbox : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      ((T.filter (fun i => f i ≤ A ∧ g i ≤ B)).card:ℝ) ≤ b*A*B) :
    (∑ i ∈ T,1/Real.sqrt (f i*g i)) ≤ b*Real.sqrt L*boxKernel (X*Y/L) := by
  let R := X*Y/L
  have hR : 0 < R := div_pos (mul_pos hX hY) hL
  let R' := max R (37/5)
  have hR' : 0 < R' := hR.trans_le (le_max_left _ _)
  let X' := L*R'/Y
  have hX' : 0 < X' := div_pos (mul_pos hL hR') hY
  have hm : X ≤ X' := by
    apply (le_div_iff₀ hY).mpr
    have H := mul_le_mul_of_nonneg_left (le_max_left R (37/5)) hL.le
    dsimp [R] at H; simpa only [mul_div_cancel₀ _ hL.ne',mul_div_cancel_left₀] using H
  have hxy : exp 2*L ≤ X'*Y := by
    dsimp [X']; rw [div_mul_cancel₀ _ hY.ne',mul_comm L]
    exact mul_le_mul_of_nonneg_right (exp_two_bound.trans (le_max_right _ _)) hL.le
  have H := hyperbola_log_weight T f g hb hX' hY hL hxy (fun i hi => ⟨(hf i hi).1,(hf i hi).2.trans hm⟩) hg hprod hbox
  have hR'eq : X'*Y/L=R' := by dsimp [X']; field_simp
  rw [hR'eq] at H
  have hsqrt : Real.sqrt L*Real.sqrt R=Real.sqrt (X*Y) := by
    rw [← Real.sqrt_mul hL.le]; congr 1; dsimp [R]; field_simp
  change _ ≤ b*Real.sqrt L*min _ _
  rw [mul_min_of_nonneg _ _ (mul_nonneg hb (Real.sqrt_nonneg _))]
  refine le_min ?_ (H.trans (mul_le_mul_of_nonneg_left (by
    have hlog := Real.log_nonneg ((by norm_num : (1:ℝ) ≤ 37/5).trans (le_max_right R _))
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by linarith only [exp_two_bound] : (1+exp 2)/2 ≤ 21/5) hlog) _) (mul_nonneg hb (Real.sqrt_nonneg _))))
  apply (weighted_box_sqrt T f g hX hY hf hg hbox).trans_eq
  rw [← hsqrt]; ring

/-- Apply the kernel to the three oriented ratio budgets at one center. -/
theorem interior_neighbor_row {ι : Type*} (T : Finset ι) (f g : ι → ℝ) {b U V S c d : ℝ}
    (hb : 0 ≤ b) (hU : 0 < U) (hV : 0 < V) (hS : 0 < S) (hc : 0 < c) (hd : 0 < d)
    (hpos : ∀ i ∈ T, 0 < f i ∧ 0 < g i)
    (hedge : ∀ i ∈ T,c*g i ≤ U ∧ d*f i ≤ V ∧ c*d*(f i*g i) ≤ S)
    (hbox : ∀ A B : ℝ,0 ≤ A → 0 ≤ B → ((T.filter (fun i => f i ≤ A ∧ g i ≤ B)).card:ℝ) ≤ b*A*B) :
    (∑ i ∈ T,1/Real.sqrt (f i*g i)) ≤ b*Real.sqrt (S/(c*d))*boxKernel (U*V/S) := by
  have H := hyperbola_kernel_bound T f g hb (div_pos hV hd) (div_pos hU hc) (div_pos hS (mul_pos hc hd))
    (fun i hi => ⟨(hpos _ hi).1,(le_div_iff₀ hd).mpr ((mul_comm _ _).le.trans (hedge _ hi).2.1)⟩)
    (fun i hi => ⟨(hpos _ hi).2,(le_div_iff₀ hc).mpr ((mul_comm _ _).le.trans (hedge _ hi).1)⟩)
    (fun i hi => (le_div_iff₀ (mul_pos hc hd)).mpr ((mul_comm _ _).le.trans (hedge _ hi).2.2)) hbox
  rwa [show V/d*(U/c)/(S/(c*d))=U*V/S by field_simp] at H

end LonelyRunner
