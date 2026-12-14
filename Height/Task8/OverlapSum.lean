module

public import Height.Task8.ArcLift
public import Height.Task8.Parallel

@[expose] public section
namespace Height.Work8

open Finset MeasureTheory Set
open scoped Classical
noncomputable section

lemma circle_overlap_sum {N c d : ℕ} [NeZero c] [NeZero d] (hN : 4 ≤ N)
    (s : ℝ) (J : ZMod c → Finset ℤ)
    (hJ : ∀ i j, (Set.Icc (-(1 / (N : ℝ) / c)) (1 / (N : ℝ) / c) ∩
      liftedArc (1 / (N : ℝ)) d ((d : ℝ) * (i.val / (c : ℝ) + s)) j).Nonempty → j ∈ J i) :
    volume.real (shiftedCirclePair N (c : ℤ) (d : ℤ) (s : UnitAddCircle)) =
      ∑ i : ZMod c, ∑ j ∈ J i,
        overlap (1 / (N : ℝ) / c) (1 / (N : ℝ) / d)
          ((j : ℝ) / d - (i.val / (c : ℝ) + s)) := by
  let δ : ℝ := 1 / N
  let B : Set UnitAddCircle := {t | (d : ℤ) • (t + (s : UnitAddCircle)) ∈ Model.block N}
  let A (i : ZMod c) := translatedArc (δ / c) (ZMod.toAddCircle i)
  let S (i : ZMod c) := A i ∩ B
  have hB : MeasurableSet B := by
    have h : Continuous (fun t : UnitAddCircle => (d : ℤ) • (t + (s : UnitAddCircle))) := by
      fun_prop
    exact (block_measurable N).preimage h.measurable
  have h : shiftedCirclePair N (c : ℤ) (d : ℤ) (s : UnitAddCircle) = ⋃ i, S i := by
    change ((fun t : UnitAddCircle => (c : ℤ) • t) ⁻¹' Model.block N) ∩ B = _
    simp only [natCast_zsmul, circle_nsmul_block hN, iUnion_inter, S, A, δ]
  rw [h, measureReal_iUnion_fintype
    (fun i j hij => Disjoint.mono inter_subset_left inter_subset_left (circle_nsmul_arcs_disjoint hN hij))
    (fun i => (translatedArc_measurable _ _).inter hB)]
  refine sum_congr rfl fun i _ => ?_
  let z : UnitAddCircle := ZMod.toAddCircle i
  let Bi : Set UnitAddCircle := (fun t : UnitAddCircle => t + z) ⁻¹' B
  have hBi : MeasurableSet Bi := hB.preimage (measurable_id.add_const z)
  have hs : S i = (fun t : UnitAddCircle => t + (-z)) ⁻¹' (centeredArc (δ/c) ∩ Bi) := by
    ext t
    simp [S, A, translatedArc, Bi, z, sub_eq_add_neg, add_assoc]
  change volume.real (S i) = _
  rw [hs, (measurePreserving_add_right (volume : Measure UnitAddCircle) (-z)).measureReal_preimage
    ((centeredArc_measurable _).inter hBi).nullMeasurableSet]
  have hpre : ((↑) : ℝ → UnitAddCircle) ⁻¹' Bi =
      (fun t : ℝ => (((d : ℝ)*t + (d : ℝ) * (i.val / (c : ℝ) + s) : ℝ) : UnitAddCircle))
        ⁻¹' Model.block N := by
    ext t
    change (d : ℤ) • ((t : UnitAddCircle) + z + (s : UnitAddCircle)) ∈ Model.block N ↔ _
    rw [show z = ((i.val / (c : ℝ) : ℝ) : UnitAddCircle) from ZMod.toAddCircle_apply i,
      ← AddCircle.coe_add, ← AddCircle.coe_add, natCast_zsmul, ← AddCircle.coe_nsmul]
    simp only [Set.mem_preimage, nsmul_eq_mul]
    rw [show (d : ℝ) * (t + i.val / (c : ℝ) + s) =
      d*t + d*(i.val / (c : ℝ) + s) by ring]
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast NeZero.pos c
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hd' : δ / c < 1 / 2 := by
    have hh : δ ≤ 1/4 := by
      dsimp [δ]
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < N)]
      linarith
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < c)]
    linarith
  unfold centeredArc
  rw [centered_arc_inter_lifted hN (by positivity) hd' hd _ (J i) (hJ i) hBi hpre]
  apply sum_congr rfl
  intro j _
  rw [sub_div, mul_div_cancel_left₀ _ hd.ne']

end
end Height.Work8
