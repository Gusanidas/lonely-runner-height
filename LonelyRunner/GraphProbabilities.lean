module

public import LonelyRunner.ValuationGraph
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace LonelyRunner

/-- Convert the integer quality comparison into the relative cell probability
used for the prime-valuation estimates. Setting `m = 1` gives the free rectangle bound. -/
theorem valuation_probability_bound {e f a b u v m : ℕ} (he : 0 < e) (ha : 0 < a) (hb : 0 < b) (hm : 0 < m)
    (H : f^40*m^11*(a*b)^28 ≤ e^40*(u*v)^28) :
    (f:ℝ)/e ≤ (((u:ℝ)/a)*((v:ℝ)/b))^(7/10:ℝ)/(m:ℝ)^(11/40:ℝ) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hab : (0:ℝ) < (a:ℝ)*b := by positivity
  have he' : (0:ℝ) < e := by exact_mod_cast he
  have huv : 0 ≤ (u:ℝ)*v := by positivity
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hm' _)).mpr
  rw [div_mul_div_comm]
  apply le_of_pow_le_pow_left₀ (n := 40) (by decide) (Real.rpow_nonneg (div_nonneg huv hab.le) _)
  rw [mul_pow,← Real.rpow_mul_natCast hm'.le, ← Real.rpow_mul_natCast (div_nonneg huv hab.le)]
  norm_num only [Nat.cast_ofNat,show (11/40:ℝ)*40=11 by norm_num,show (7/10:ℝ)*40=28 by norm_num,
    Real.rpow_ofNat, div_pow]
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos he' _) (pow_pos hab _)]
  have hcast : (f:ℝ)^40*m^11*((a:ℝ)*b)^28 ≤ (e:ℝ)^40*((u:ℝ)*v)^28 := by exact_mod_cast H
  exact hcast.trans_eq (mul_comm _ _)

/-- Counting possible pairs in a subrectangle supplies its absolute-density bound. -/
theorem rectangle_probability_bound (E : Finset (ℕ × ℕ)) (L R U T : Finset ℕ)
    (he : (rectangleEdges E L R).Nonempty) :
    ((rectangleEdges E L R).card / ((L.card:ℝ)*R.card)) * ((rectangleEdges E U T).card/(rectangleEdges E L R).card : ℝ) ≤
      ((U.card:ℝ)/L.card)*((T.card:ℝ)/R.card) := by
  have hpos : (0:ℝ) < (rectangleEdges E L R).card := by exact_mod_cast Finset.card_pos.mpr he
  have hc : (rectangleEdges E U T).card ≤ U.card*T.card :=
    (Finset.card_le_card (show rectangleEdges E U T ⊆ U ×ˢ T from Finset.inter_subset_right)).trans_eq (Finset.card_product _ _)
  calc
    _ = (rectangleEdges E U T).card/((L.card:ℝ)*R.card) := by field_simp [hpos.ne']
    _ ≤ ((U.card:ℝ)*T.card)/((L.card:ℝ)*R.card) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = _ := (div_mul_div_comm _ _ _ _).symm

end LonelyRunner
