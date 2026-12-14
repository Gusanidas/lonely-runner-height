module

public import LonelyRunner.SlabGrid

@[expose] public section

namespace LonelyRunner

theorem slab_range_of_grid {i : ℕ} (hc : gridValueOK i=true) {t : ℝ} (ht : (i:ℝ)/96 ≤ t) (ht' : t ≤ ((i:ℝ)+1)/96) :
    (slabLower i:ℝ)/2^28 ≤ denseDeviation t ∧ denseDeviation t ≤ (slabUpper i:ℝ)/2^28 := by
  let m := (2*(i:ℚ)+1)/192
  have H := of_decide_eq_true hc
  change (slabLower i:ℚ)/2^28 ≤ denseDeviationQ m-1194600/(10^6*192) ∧
    denseDeviationQ m+1194600/(10^6*192) ≤ (slabUpper i:ℚ)/2^28 at H
  have HL := (Rat.cast_le (K := ℝ)).mpr H.1
  have HR := (Rat.cast_le (K := ℝ)).mpr H.2
  simp only [Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_add,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_intCast,denseDeviationQ_cast] at HL HR
  have hm : (m:ℝ) = (2*(i:ℝ)+1)/192 := by simp [m]
  have hm0 : 0 ≤ (m:ℝ) := by rw [hm]; positivity
  by_cases h : (m:ℝ) ≤ t
  · have H := abs_le.mp (dense_deviation_lipschitz hm0 h)
    constructor <;> linarith only [H.1,H.2,HL,HR,hm,ht,ht']
  · have H := abs_le.mp (dense_deviation_lipschitz ((by positivity : 0 ≤ (i:ℝ)/96).trans ht) (le_of_not_ge h))
    constructor <;> linarith only [H.1,H.2,HL,HR,hm,ht,ht']

/-- For any feasible cell, both coordinate budgets are certified for every eligible slab. -/
theorem slab_budget_of_cell {i k j : ℕ} (hc : slabPairOK i k=true) (hj : 6 ≤ j) (hj' : j<64)
    (hheight : j*(607255*(i+k)) ≤ 1194600*96*64) (hgap : 0 ≤ slabUpper i-slabLower k)
    (harea : j*(2^28*607255*(i^2-(k+1)^2)) ≤ (slabUpper i-slabLower k).toNat*96^2*64*10^6) :
    i+k+2 ≤ slabHeight j ∧ (i+1)^2-k^2 ≤ slabArea j := by
  have hn : j ≤ slabLevel i k ∧ slabLevel i k ≤ 63 := by
    unfold slabLevel
    simp only [not_lt.mpr hgap,ite_false]
    have H : j ≤ (if i+k=0 then 63 else min 63 (1194600*96*64/(607255*(i+k)))) := by
      split_ifs with h
      · omega
      · exact le_min (by omega) ((Nat.le_div_iff_mul_le (by positivity : 0 < 607255*(i+k))).mpr hheight)
    have J : (if i+k=0 then 63 else min 63 (1194600*96*64/(607255*(i+k)))) ≤ 63 := by split_ifs <;> first | rfl | apply min_le_left
    by_cases hz : i^2-(k+1)^2=0
    · simp only [hz,ite_true]; exact ⟨H,J⟩
    · simp only [ite_eq_right hz]
      have hpos : 0 < i^2-(k+1)^2 := Nat.pos_of_ne_zero hz
      exact ⟨le_min H ((Nat.le_div_iff_mul_le (by positivity : 0 < 2^28*607255*(i^2-(k+1)^2))).mpr harea),(min_le_left _ _).trans J⟩
  have H := of_decide_eq_true hc
  change slabLevel i k < 6 ∨ (_ ∧ _) at H
  obtain ⟨h1,h2⟩ := H.resolve_left (by omega)
  obtain ⟨h3,h4⟩ := slab_monotone_limits ⟨j,hj'⟩ ⟨slabLevel i k,by omega⟩ hj hn.1
  exact ⟨h1.trans h3,h2.trans h4⟩

end LonelyRunner
