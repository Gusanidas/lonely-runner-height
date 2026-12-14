module

public import LonelyRunner.SlabArithmetic
public import LonelyRunner.EnvelopeIntegral
public import LonelyRunner.EnvelopeOperator
public import LonelyRunner.ThresholdCoordinates

@[expose] public section

namespace LonelyRunner

set_option maxRecDepth 16384
open MeasureTheory

private theorem slab_height_cast (j : ℕ) : (slabHeightQ j:ℝ)=slabHeightBudget j := by
  by_cases h : j<6 <;> simp only [slabHeightQ,slabHeightBudget,h,ite_true,ite_false,Rat.cast_min,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat]

private theorem slab_product_cast (j : ℕ) : (slabProductQ j:ℝ)=slabProductBudget j := by
  by_cases h : j<6 <;> simp only [slabProductQ,slabProductBudget,h,ite_true,ite_false,Rat.cast_min,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat]

set_option maxHeartbeats 0 in
private theorem slab_heights_positive : ∀ j : Fin 64,0 < slabHeightQ j.val := by decide +kernel

/-- At the threshold selected by the analytic layer argument, the exact budgets of
both reduced speeds and the powered norm receipt hold simultaneously. -/
theorem chosen_cell_geometry_of (budgets : ∀ {j : ℕ},j<64 → ∀ {t x y : ℝ},0 ≤ y → y < x → 0 < t →
    (607255/10^6)*(j:ℝ)/64 ≤ t → t ≤ (607255/10^6)*((j:ℝ)+1)/64 →
    t*(x^2-y^2) ≤ denseDeviation x-denseDeviation y →
    t*(x+y) ≤ slabHeightBudget j ∧ t*(x^2-y^2) ≤ slabProductBudget j) {V W : Finset ℕ} (hn : 0 < V.card) (hp : ∀ u ∈ W,0 < u)
    {t : ℝ} (ht : 0 < t) (hC : t ≤ 607255/10^6) (hf : certifiedEnvelope t < 1) :
    ∃ B d : ℝ,0 < B ∧ 0 < d ∧
      (∀ z ∈ thresholdEdges V W t, ((z.1/z.1.gcd z.2:ℕ):ℝ) ≤ B*V.card/t ∧
        ((z.2/z.2.gcd z.1:ℕ):ℝ) ≤ B*V.card/t ∧
        ((z.1/z.1.gcd z.2:ℕ):ℝ)*((z.2/z.2.gcd z.1:ℕ):ℝ) ≤ d*(V.card:ℝ)^2/t) ∧
      d^11*(denseCoefficient (B^2/(d*t)))^22 ≤ (certifiedEnvelope t)^40*t^11*(951664/10^6)^22 := by
  obtain ⟨i,hi,hi₀,hl,hr,hf',hm,hd,hcert⟩ := chosen_envelope_cell ht hC hf
  let j := i/32
  have hj : j<64 := by dsimp [j]; omega
  have hj₁ : j*32 ≤ i := Nat.div_mul_le_self i 32
  have hj₂ : i+1 ≤ (j+1)*32 := by dsimp [j]; omega
  have hj₁' : (j:ℝ)*32 ≤ i := by exact_mod_cast hj₁
  have hj₂' : (i:ℝ)+1 ≤ ((j:ℝ)+1)*32 := by exact_mod_cast hj₂
  have hl' : 607255/10^6*(i:ℝ)/2048 < t := by simpa only [leftThresholdQ,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat] using hl
  have htl : 607255/10^6*(j:ℝ)/64 ≤ t := by linarith only [hl',hj₁']
  have hth : t ≤ 607255/10^6*((j:ℝ)+1)/64 := by linarith only [hr,hj₂']
  have hgeo (x y : ℝ) (hy : 0≤y) (hyx : y<x) (hc : t*(x^2-y^2) ≤ denseDeviation x-denseDeviation y) :=
    budgets hj hy hyx ht htl hth hc
  let B : ℝ := slabHeightQ j; let d : ℝ := slabProductQ j
  have hB : 0 < B := by dsimp only [B]; exact_mod_cast (slab_heights_positive ⟨j,hj⟩)
  have hd' : 0 < d := by dsimp only [d,j]; exact_mod_cast hd
  refine ⟨B,d,hB,hd',?_,?_⟩
  · intro z hz
    obtain ⟨h₁,h₂,h₃⟩ := threshold_edge_budgets hn hp ht (B := B) (D := d)
      (fun x y hy hyx hc => by simpa only [B,d,slab_height_cast,slab_product_cast] using hgeo x y hy hyx hc) hz
    exact ⟨(le_div_iff₀ ht).mpr ((mul_comm _ _).le.trans h₁),(le_div_iff₀ ht).mpr ((mul_comm _ _).le.trans h₂),
      (le_div_iff₀ ht).mpr ((by ring : ((z.1/z.1.gcd z.2:ℕ):ℝ)*((z.2/z.2.gcd z.1:ℕ):ℝ)*t=t*((z.1/z.1.gcd z.2:ℕ):ℝ)*((z.2/z.2.gcd z.1:ℕ):ℝ)).le.trans h₃)⟩
  · rw [hf']; exact cell_operator_budget hm (by unfold leftThresholdQ; positivity) hl.le hd hcert

end LonelyRunner
