module

public import LonelyRunner.RatioGraph
public import LonelyRunner.PackingConstants

@[expose] public section

namespace LonelyRunner
open Finset

/-- Apply the same separated class estimate to the full preliminary graph and
to the final graph after excluding all its low-product unit edges. -/
theorem labelled_separated_bound {G L R F N U V S} (H : RatioGeometry G L R F N U V S)
    {E : SpeedEdges} (hE : E ⊆ G) (hU : 0 < U) (hV : 0 < V) (hS : 0 < S)
    {α β σ s a b : ℝ} (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ)
    (hfactor : ∀ z ∈ E, α ≤ (N z).1 ∧ β ≤ (N z).2 ∧ σ ≤ ((N z).1:ℝ)*(N z).2)
    {k : ℕ} (hk : k ≤ 109) (he : 109-k=53 ∨ 109-k=87)
    (hheight : ∀ z ∈ E,∀ z' ∈ E,quotientHeight (N z) (N z') ≤ 2^k)
    (ha : axisDensity (109-k) ≤ a) (hb : interiorDensity (109-k) ≤ b)
    (ha0 : 171133064/10^10 ≤ a)
    (hmode : s=31/1000 ∨ (s=1 ∧ ∀ z ∈ E,F z.1≠(1,1) ∧ F z.2≠(1,1))) :
    s*E.card ≤ separatedNorm ((U/α)*(V/β)/(S/σ)) a b*Real.sqrt (S/σ)*Real.sqrt ((L.card:ℝ)*R.card) := by
  have HC := H.classGeometry hE hα hβ hσ hfactor
  have HS := H.classSeparation hE hk hheight
  have hu := div_pos hU hα; have hv := div_pos hV hβ; have hss := div_pos hS hσ
  rcases hmode with rfl|⟨rfl,hn⟩
  · have Hc := inclusive_class_count HC he hu hv hss ha hb (fun x _ => HS.1 x) (fun y _ => HS.2 y)
    have Hp := norm_pays_units ha0 ((interiorDensity_pos _).trans_le hb) (div_pos (mul_pos hu hv) hss)
    have H₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right Hp (Real.sqrt_nonneg (S/σ))) (Real.sqrt_nonneg ((L.card:ℝ)*R.card))
    have H₄ := mul_le_mul_of_nonneg_left Hc (by norm_num : (0:ℝ) ≤ 31/1000)
    linarith only [H₃,H₄]
  · simpa only [one_mul] using separated_class_count HC he hu hv hss ha hb (fun x _ => HS.1 x) (fun y _ => HS.2 y) hn

/-- Distinct rough fractions suffice for the groups above the small-product cutoff. -/
theorem labelled_distinct_bound {G L R F N U V S} (H : RatioGeometry G L R F N U V S)
    {E : SpeedEdges} (hE : E ⊆ G) (hU : 0 < U) (hV : 0 < V) (hS : 0 < S)
    {α β σ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ)
    (hfactor : ∀ z ∈ E, α ≤ (N z).1 ∧ β ≤ (N z).2 ∧ σ ≤ ((N z).1:ℝ)*(N z).2)
    (hheight : ∀ z ∈ E,∀ z' ∈ E,quotientHeight (N z) (N z') ≤ 2^109) :
    (E.card:ℝ) ≤ boxKernel ((U/α)*(V/β)/(S/σ))*Real.sqrt (S/σ)*Real.sqrt ((L.card:ℝ)*R.card) := by
  have HC := H.classGeometry hE hα hβ hσ hfactor
  have HS := H.classSeparation hE (le_refl 109) hheight
  exact distinct_class_count HC (div_pos hU hα) (div_pos hV hβ) (div_pos hS hσ)
    (fun x _ => distinct_of_rough_separation _ _ (fun _ hz => H.positive _ (HC.row x hz).1) (HS.1 x))
    (fun y _ => distinct_of_rough_separation _ _ (fun _ hz => H.positive _ (HC.col y hz).1) (HS.2 y))

/-- The first two ranges of small products retain the height separation without dyadic subdivision. -/
theorem early_class_cost {G L R F N U V S} (H : RatioGeometry G L R F N U V S)
    {E : SpeedEdges} (hE : E ⊆ G) (hU : 0 < U) (hV : 0 < V) (hS : 0 < S)
    {m : ℕ} (hm : m=11 ∨ m=28) {σ s a b : ℝ} (hσ : 0 < σ)
    (hfactor : ∀ z ∈ E,σ ≤ ((N z).1:ℝ)*(N z).2 ∧ (N z).1*(N z).2 ≤ 2^m)
    (ha : axisDensity (109-2*m) ≤ a) (hb : interiorDensity (109-2*m) ≤ b) (ha0 : 171133064/10^10 ≤ a)
    (hmode : s=31/1000 ∨ (s=1 ∧ ∀ z ∈ E,F z.1≠(1,1) ∧ F z.2≠(1,1))) :
    s*E.card ≤ separatedNorm (σ*(U*V/S)) a b*(1/Real.sqrt σ)*Real.sqrt S*Real.sqrt ((L.card:ℝ)*R.card) := by
  have hk : 2*m ≤ 109 := by omega
  have he : 109-2*m=53 ∨ 109-2*m=87 := by omega
  have Hc := labelled_separated_bound H hE hU hV hS (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1) hσ
    (fun z hz => ⟨by exact_mod_cast (H.small z (hE hz)).1,by exact_mod_cast (H.small z (hE hz)).2.1,(hfactor z hz).1⟩)
    hk he (fun z hz z' hz' => by
      have A := H.small z (hE hz); have B := H.small z' (hE hz')
      have h := small_product_class A.1 A.2.1 B.1 B.2.1 (hfactor z hz).2 (hfactor z' hz').2
      simpa only [← pow_mul,mul_comm m 2] using h) ha hb ha0 hmode
  rw [div_one,div_one,show U*V/(S/σ)=σ*(U*V/S) by field_simp,Real.sqrt_div hS.le] at Hc
  exact Hc.trans_eq (by ring)

end LonelyRunner
