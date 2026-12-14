module

public import Height.Task6.Centres
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! Regroup the periodized sum and compare the noncentral grid terms
with the real-line integral. -/
@[expose] public section
noncomputable section
namespace Height.Work6

open MeasureTheory Finset
open scoped ENNReal Classical

def residueEquiv (l : ℕ) [NeZero l] : ℤ ≃ (ZMod l × ℤ) where
  toFun j := ((j : ZMod l), j / l)
  invFun p := (p.1.val : ℤ) + p.2*l
  left_inv j := by
    dsimp
    rw [ZMod.val_intCast]
    simpa [mul_comm] using Int.emod_add_mul_ediv j l
  right_inv p := by
    rcases p with ⟨r,j⟩
    have hr : (r.val:ℤ) < l := by exact_mod_cast ZMod.val_lt r
    have hmod : (r.val:ℤ) / l = 0 := Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) hr
    ext
    · simp [Int.cast_add, Int.cast_mul]
    · change ((r.val:ℤ) + j*l) / l = j
      rw [Int.add_mul_ediv_right _ _ (by exact_mod_cast NeZero.ne l : (l:ℤ) ≠ 0), hmod, zero_add]

theorem periodized_grid_sum (l : ℕ) [NeZero l] (f : ℤ → ℝ≥0∞) :
    (∑ r : ZMod l, ∑' j : ℤ, f ((r.val : ℤ)+j*l)) = ∑' j : ℤ, f j := by
  calc
    _ = ∑' r : ZMod l, ∑' j : ℤ, f ((r.val : ℤ)+j*l) := by rw [tsum_fintype]
    _ = ∑' p : ZMod l × ℤ, f ((p.1.val : ℤ)+p.2*l) := (tsum_prod' (f := fun p : ZMod l × ℤ => f ((p.1.val : ℤ)+p.2*l))).symm
    _ = _ := (residueEquiv l).symm.tsum_eq f

theorem noncentral_grid_le {f : ℝ → ℝ≥0∞} (hf : AntitoneOn f (Set.Ici 0))
    (he : Function.Even f) {δ : ℝ} (hδ : 0 < δ) :
    (∑' j : ℤ, (if j = 0 then 0 else f (j*δ)) * ENNReal.ofReal δ) ≤
      ∫⁻ x, f x := by
  let cell (j : ℤ) := if 0 < j then Set.Ioc (((j:ℝ)-1)*δ) ((j:ℝ)*δ)
    else if j < 0 then Set.Ico ((j:ℝ)*δ) (((j:ℝ)+1)*δ) else ∅
  have hm (j : ℤ) : MeasurableSet (cell j) := by
    unfold cell
    split_ifs
    · exact measurableSet_Ioc
    · exact measurableSet_Ico
    · exact MeasurableSet.empty
  have hpair : Pairwise (fun i j => Disjoint (cell i) (cell j)) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (by omega)).symm
    have hcast : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
    apply Set.disjoint_left.mpr
    intro t
    dsimp [cell]
    split_ifs with hi hi' hj hj' hj hj' <;>
      simp only [Set.mem_Ioc, Set.mem_Ico, Set.mem_empty_iff_false] <;>
      try tauto
    all_goals
      intro hti htj
      have ht := mul_le_mul_of_nonneg_right hcast hδ.le
      have ht' : (i:ℝ)*δ ≤ ((j:ℝ)-1)*δ :=
        mul_le_mul_of_nonneg_right (by linarith) hδ.le
      first
      | linarith only [hti.1, hti.2, htj.1, htj.2, ht, ht']
      | have hi0 : (i:ℝ)+1 ≤ 0 := by exact_mod_cast (show i+1 ≤ 0 by omega)
        have hj0 : 0 ≤ (j:ℝ)-1 := by
          have hj1 : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
          linarith
        linarith only [hti.2, htj.1, mul_nonpos_of_nonpos_of_nonneg hi0 hδ.le,
          mul_nonneg hj0 hδ.le]
  calc
    _ ≤ ∑' j : ℤ, ∫⁻ x in cell j, f x := by
      apply tsum_le_tsum
      intro j
      change (if j = 0 then 0 else f ((j:ℝ)*δ)) * ENNReal.ofReal δ ≤ ∫⁻ x in cell j, f x
      rcases lt_trichotomy j 0 with hneg | rfl | hpos
      · have hc : volume (cell j) = ENNReal.ofReal δ := by
          dsimp [cell]
          rw [ite_eq_right (by omega : ¬ 0 < j), ite_eq_left hneg, Real.volume_Ico]
          congr 1; ring
        rw [ite_eq_right hneg.ne, ← hc, ← setLIntegral_const]
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (hm j)] with t ht
        have hj : (j:ℝ)+1 ≤ 0 := by exact_mod_cast (show j+1 ≤ 0 by omega)
        dsimp [cell] at ht
        rw [ ite_eq_right (by omega : ¬ 0 < j), ite_eq_left hneg] at ht
        rw [← he ((j:ℝ)*δ), ← he t]
        exact hf (neg_nonneg.mpr (ht.2.le.trans (mul_nonpos_of_nonpos_of_nonneg hj hδ.le)))
          (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le))
          (neg_le_neg ht.1)
      · simp [cell]
      · have hc : volume (cell j) = ENNReal.ofReal δ := by
          dsimp [cell]
          rw [ite_eq_left hpos, Real.volume_Ioc]
          congr 1; ring
        rw [ite_eq_right hpos.ne', ← hc, ← setLIntegral_const]
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (hm j)] with t ht
        have hj : 1 ≤ (j:ℝ) := by exact_mod_cast hpos
        dsimp [cell] at ht
        rw [ ite_eq_left hpos] at ht
        exact hf ((mul_nonneg (by linarith : 0 ≤ (j:ℝ)-1) hδ.le).trans ht.1.le)
          (mul_nonneg (by linarith) hδ.le) ht.2
    _ = ∫⁻ x in ⋃ j, cell j, f x := (lintegral_iUnion hm hpair _).symm
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

end Height.Work6
