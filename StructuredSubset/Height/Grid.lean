module

public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! A uniform estimate for translates of the prime grid on the unit circle.
Compact thickening allows arbitrary closed forbidden sets, even if their
boundaries have positive measure. -/

open MeasureTheory Filter Metric Finset
open scoped ENNReal Topology

namespace StructuredSubset.Strips
noncomputable section

def gridHits (E : Set UnitAddCircle) (p : ℕ) [NeZero p] (x : UnitAddCircle) :
    Finset (ZMod p) := by
  classical
  exact univ.filter fun i => x + ZMod.toAddCircle i ∈ E

@[simp] lemma mem_gridHits {E : Set UnitAddCircle} {p : ℕ} [NeZero p]
    {x : UnitAddCircle} {i : ZMod p} :
    i ∈ gridHits E p x ↔ x + ZMod.toAddCircle i ∈ E := by
  classical
  simp [gridHits]

lemma grid_separation {p : ℕ} [NeZero p] (x : UnitAddCircle)
    {a b : ZMod p} (hab : a ≠ b) :
    1 / (p:ℝ) ≤ dist (x + ZMod.toAddCircle a) (x + ZMod.toAddCircle b) := by
  have hp := NeZero.pos p
  let z := ZMod.toAddCircle (a-b)
  have hz : z ≠ 0 := by simp [z, sub_ne_zero, hab]
  have hord : addOrderOf z ∣ p := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [show z = _ from rfl, ← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
  have hf : IsOfFinAddOrder z := addOrderOf_pos_iff.mp (Nat.pos_of_dvd_of_pos hord hp)
  have step := AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder hf hz
  rw [nsmul_eq_mul] at step
  rw [dist_add_left, dist_eq_norm, ← map_sub, div_le_iff₀ (by positivity), mul_comm]
  exact step.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_dvd hp hord)
    (norm_nonneg z))

lemma grid_mass {p : ℕ} [NeZero p] (x : UnitAddCircle) (A : Finset (ZMod p)) :
    volume.real (⋃ i ∈ A, ball (x + ZMod.toAddCircle i) (1/(2*p : ℝ))) =
      (A.card:ℝ) / p := by
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (NeZero.one_le : 1 ≤ p)
  have hp' : (0:ℝ) < p := by linarith
  have single (c : UnitAddCircle) :
      volume.real (ball c (1/(2*p : ℝ))) = 1 / p := by
    rw [Measure.real, ← measure_congr AddCircle.closedBall_ae_eq_ball,
      AddCircle.volume_closedBall, show (2:ℝ)*(1/(2*p:ℝ)) = 1/p by field_simp,
      min_eq_right (by rw [div_le_iff₀ hp', one_mul]; exact hp),
      ENNReal.toReal_ofReal (by positivity)]
  rw [measureReal_biUnion_finset _ (fun _ _ => measurableSet_ball)]
  · simp_rw [single]
    rw [sum_const, nsmul_eq_mul, mul_one_div]
  · intro i _ j _ hij
    refine Set.disjoint_left.mpr fun y hi hj => ?_
    have a := mem_ball.mp hi
    have b := mem_ball.mp hj
    rw [dist_comm] at a
    have := (grid_separation x hij).trans (dist_triangle _ y _)
    have eq : (1:ℝ)/(2*p) + 1/(2*p) = 1/p := by field_simp; ring
    linarith

/-- For all large p and *all* translates, the grid density is smaller
than any strict upper bound on the measure of the closure. -/
theorem grid_upper {E : Set UnitAddCircle} {b : ℝ}
    (h : volume.real (closure E) < b) :
    ∀ᶠ p : ℕ in atTop, ∀ [NeZero p], ∀ x : UnitAddCircle,
      ((gridHits E p x).card:ℝ) < b * p := by
  have hm : volume (closure E) < ENNReal.ofReal b := by
    have hpos : 0 < b := lt_of_le_of_lt measureReal_nonneg h
    rwa [← ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hpos.le]
  obtain ⟨U,hU,ho,hμ⟩ := (closure E).exists_isOpen_lt_of_lt _ hm
  obtain ⟨δ,hδ,hsub⟩ := (isClosed_closure (s := E)).isCompact.exists_thickening_subset_open ho hU
  have ht : Tendsto (fun p : ℕ => (1:ℝ)/p) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with p hlt
  intro hne x
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have hlt' : 1/(2*p:ℝ) < δ :=
    lt_of_le_of_lt (one_div_le_one_div_of_le hp (by linarith)) hlt
  rw [← div_lt_iff₀ hp, ← grid_mass x]
  apply lt_of_le_of_lt (measureReal_mono (μ := volume) (s₂ := U) ?_)
  · rw [Measure.real]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hμ |>.trans_le
      (by rw [ENNReal.toReal_ofReal (measureReal_nonneg.trans h.le)])
  · intro y hy
    obtain ⟨i,hi,hi'⟩ := Set.mem_iUnion₂.mp hy
    exact hsub (Metric.mem_thickening_iff.mpr
      ⟨_, subset_closure (mem_gridHits.mp hi), (mem_ball.mp hi').trans hlt'⟩)

#print axioms grid_upper
end
end StructuredSubset.Strips
