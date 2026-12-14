module

public import Height.Round2
public import Height.Task2.Boundary
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Instances.AddCircle.Real

@[expose] public section
namespace Height.Work8

open Finset MeasureTheory
open Translation
open scoped Classical
noncomputable section

variable {d N M : ℕ}

def residue (q : ℕ) (j : Fin q) : UnitAddCircle := ↑((j.val : ℝ) / q)

def blockIndicator (N : ℕ) : UnitAddCircle → ℝ :=
  (Model.block N).indicator (fun _ => 1)

lemma block_measurable (N : ℕ) : MeasurableSet (Model.block N) :=
  measurableSet_le continuous_norm.measurable measurable_const

lemma block_width (hN : 4 ≤ N) : volume.real (Model.block N) = 2 / (N : ℝ) := by
  have hn : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hr : 2 * (1 / (N : ℝ)) ≤ 1 := by
    rw [mul_one_div, div_le_iff₀ (by linarith : (0 : ℝ) < N)]
    linarith
  have hset : Model.block N = Metric.closedBall 0 (1 / (N : ℝ)) := by
    ext t
    simp [Model.block, Metric.mem_closedBall, dist_eq_norm]
  rw [hset, measureReal_def, AddCircle.volume_closedBall, min_eq_right hr,
    ENNReal.toReal_ofReal (by positivity), mul_one_div]

lemma density_eq_sum (q : ℕ) (t : UnitAddCircle) :
    density N q t = (∑ j : Fin q, blockIndicator N (t + residue q j)) / q := by
  rw [density]
  congr 1
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  simp only [Nat.cast_one]
  rfl

lemma Z_eq_sum (r : Row d) (x : Torus d) :
    Z N M r x = (∑ j : Fin r.q, blockIndicator N (phase M r x + residue r.q j)) / r.q :=
  density_eq_sum r.q _

lemma Z_range (r : Row d) (x : Torus d) : 0 ≤ Z N M r x ∧ Z N M r x ≤ 1 := by
  have hq : (0 : ℝ) < r.q := by exact_mod_cast r.pos
  refine ⟨by unfold Z density; positivity, ?_⟩
  rw [Z, density, div_le_one hq]
  exact_mod_cast (card_filter_le _ _).trans_eq (by simp)

lemma Z_measurable (r : Row d) : Measurable (Z N M r) := by
  have h (j : Fin r.q) :
      Measurable (fun x => blockIndicator N (phase M r x + residue r.q j)) :=
    (measurable_const.indicator (block_measurable N)).comp
      ((Work2.phase_cont M r).measurable.add_const _)
  rw [show Z N M r = fun x => _ from funext (Z_eq_sum r)]
  exact (Finset.measurable_sum _ (fun j _ => h j)).div_const _

def phaseHom (M : ℕ) (r : Row d) : Torus d →+ UnitAddCircle where
  toFun := phase M r
  map_zero' := by simp [phase]
  map_add' := Work2.phase_add M r

lemma phase_uniform (r : Row d) (hM : 0 < M) (hdiv : r.q ∣ M) :
    MeasurePreserving (phase M r) volume volume := by
  have hk : M / r.q ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hM hdiv) r.pos).ne'
  refine AddMonoidHom.measurePreserving (f := phaseHom M r) (Work2.phase_cont M r) ?_ ?_
  swap
  · rw [volume_pi, Measure.pi_univ]
    simp [AddCircle.measure_univ]
  intro t
  obtain ⟨i, hi⟩ := Function.ne_iff.mp r.nz
  change r.a i ≠ 0 at hi
  obtain ⟨u, hu⟩ := DivisibleBy.surjective_smul UnitAddCircle ℤ
    (Int.natCast_ne_zero.mpr hk) t
  obtain ⟨w, hw⟩ := DivisibleBy.surjective_smul UnitAddCircle ℤ hi u
  refine ⟨Pi.single i w, ?_⟩
  change phase M r (Pi.single i w) = t
  rw [phase, Finset.sum_eq_single i]
  · change r.a i • w = u at hw
    change ((M / r.q : ℕ) : ℤ) • u = t at hu
    rw [Pi.single_eq_same, hw, ← natCast_zsmul, hu]
  · intro j _ hj; simp [hj]
  · simp

/-- The count stays fixed when a shift adds a residue of the same grid. -/
lemma density_add_residue {q : ℕ} (hq : 0 < q) (t : UnitAddCircle) (a : Fin q) :
    density N q (t + residue q a) = density N q t := by
  have : NeZero q := ⟨hq.ne'⟩
  let e : Fin q ≃ ZMod q :=
    { toFun := fun j => (j.val : ZMod q)
      invFun := fun j => ⟨j.val, j.val_lt⟩
      left_inv := fun j => Fin.ext (ZMod.val_natCast_of_lt j.isLt)
      right_inv := fun j => ZMod.natCast_zmod_val j }
  have he (j : Fin q) : ZMod.toAddCircle (e j) = residue q j :=
    ZMod.toAddCircle_natCast _
  let f : ZMod q → ℝ := fun j => blockIndicator N (t + ZMod.toAddCircle j)
  rw [density_eq_sum, density_eq_sum]
  congr 1
  simp_rw [← he, add_assoc, ← map_add]
  change (∑ j : Fin q, f (e a + e j)) = ∑ j : Fin q, f (e j)
  rw [Equiv.sum_comp e (fun j => f (e a + j)), Equiv.sum_comp e f]
  exact Equiv.sum_comp (Equiv.addLeft (e a)) f

lemma phase_torsion (r : Row d) (hdiv : r.q ∣ M) (y : Torus d) (hy : M • y = 0) :
    r.q • phase M r y = 0 := by
  calc
    _ = M • (∑ i, r.a i • y i) := by rw [phase, smul_smul, Nat.mul_div_cancel' hdiv]
    _ = 0 := by
      rw [smul_sum]
      refine sum_eq_zero fun i _ => ?_
      have hi : M • y i = 0 := congrFun hy i
      rw [smul_comm, hi, smul_zero]

lemma torsion_residue {q : ℕ} (hq : 0 < q) (t : UnitAddCircle) (ht : q • t = 0) :
    ∃ j : Fin q, t = residue q j := by
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
  change q • (s : UnitAddCircle) = 0 at ht
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at ht
  obtain ⟨k, hk⟩ := ht
  have hqr : (q : ℝ) ≠ 0 := by positivity
  have hs : s = (k : ℝ) / q := by
    rw [eq_div_iff hqr]
    simpa [nsmul_eq_mul, zsmul_eq_mul, mul_comm] using hk.symm
  let j := (k : ZMod q)
  refine ⟨⟨j.val, j.val_lt⟩, ?_⟩
  change (s : UnitAddCircle) = _
  rw [hs, ← ZMod.toAddCircle_intCast, ZMod.toAddCircle_apply]
  rfl

lemma Z_invariant (r : Row d) (hdiv : r.q ∣ M) (x y : Torus d)
    (hy : M • y = 0) : Z N M r (x + y) = Z N M r x := by
  obtain ⟨j, hj⟩ := torsion_residue r.pos _ (phase_torsion r hdiv y hy)
  rw [Z, Z, Work2.phase_add, hj, density_add_residue r.pos]

lemma integral_block_shift (r : Row d) (hN : 4 ≤ N) (hM : 0 < M) (hdiv : r.q ∣ M)
    (z : UnitAddCircle) :
    (∫ x : Torus d, blockIndicator N (phase M r x + z)) = 2 / (N : ℝ) := by
  have hb : MeasurableSet ((fun t : UnitAddCircle => t + z) ⁻¹' Model.block N) :=
    (block_measurable N).preimage (measurable_id.add_const z)
  let s := (fun t : UnitAddCircle => t + z) ⁻¹' Model.block N
  have hu := phase_uniform r hM hdiv
  change (∫ x : Torus d, ((phase M r) ⁻¹' s).indicator (fun _ => (1 : ℝ)) x) = _
  rw [integral_indicator (hb.preimage hu.measurable), setIntegral_const,
    smul_eq_mul, mul_one, hu.measureReal_preimage hb.nullMeasurableSet]
  rw [(measurePreserving_add_right (volume : Measure UnitAddCircle) z).measureReal_preimage
    (block_measurable N).nullMeasurableSet, block_width hN]

lemma Z_mean (r : Row d) (hN : 4 ≤ N) (hM : 0 < M) (hdiv : r.q ∣ M) :
    (∫ x, Z N M r x) = 2 / (N : ℝ) := by
  have hi (j : Fin r.q) :
      Integrable (fun x => blockIndicator N (phase M r x + residue r.q j)) := by
    let A := (fun x => phase M r x + residue r.q j) ⁻¹' Model.block N
    have ha : MeasurableSet A :=
      (block_measurable N).preimage ((Work2.phase_cont M r).measurable.add_const _)
    exact (integrable_const (1 : ℝ)).indicator ha
  simp_rw [Z_eq_sum]
  rw [integral_div, integral_finsetSum _ (fun j _ => hi j)]
  simp_rw [integral_block_shift r hN hM hdiv]
  simp [Finset.sum_const, nsmul_eq_mul, Nat.ne_of_gt r.pos, mul_comm (r.q : ℝ)]

theorem mean : MeanGoal := by
  intro N M d r hN hM hdiv
  exact ⟨Z_measurable r, Z_range r, Z_invariant r hdiv,
    Z_mean r hN (by omega) hdiv⟩

end
end Height.Work8
