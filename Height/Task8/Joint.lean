module

public import Height.Task8.Mean
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section
namespace Height.Work8

open Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d M N : ℕ}

def phaseCoeff (M : ℕ) (r : Row d) : Vec d := fun i => (M / r.q : ℕ) * r.a i

lemma direction_phaseCoeff (r : Row d) (x : Torus d) :
    direction (phaseCoeff M r) x = phase M r x := by
  simp only [direction, phaseCoeff, mul_smul, natCast_zsmul, phase, smul_sum]

lemma direction_add (a : Vec d) (x y : Torus d) :
    direction a (x + y) = direction a x + direction a y := by
  simp only [direction, Pi.add_apply, smul_add, sum_add_distrib]

lemma direction_single (a : Vec d) (i : Fin d) (t : UnitAddCircle) :
    direction a (Pi.single i t) = a i • t := by
  rw [direction, sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    simp [hj]
  · simp

lemma transverse_scaled (r s : Row d) (hM : 0 < M) (hr : r.q ∣ M) (hs : s.q ∣ M)
    (h : transverse r.a s.a) : transverse (phaseCoeff M r) (phaseCoeff M s) := by
  obtain ⟨i, j, hij⟩ := h
  have hqr : (0 : ℤ) < (M / r.q : ℕ) := by
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd hM hr) r.pos
  have hqs : (0 : ℤ) < (M / s.q : ℕ) := by
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd hM hs) s.pos
  refine ⟨i, j, ?_⟩
  intro he
  simp only [phaseCoeff] at he
  apply hij
  let c : ℤ := ((M / r.q : ℕ) : ℤ) * ((M / s.q : ℕ) : ℤ)
  have hcancel : c * (r.a i * s.a j) = c * (r.a j * s.a i) := by
    calc
      _ = ((M / r.q : ℕ) : ℤ) * r.a i * (((M / s.q : ℕ) : ℤ) * s.a j) := by
        dsimp [c]
        ac_rfl
      _ = ((M / r.q : ℕ) : ℤ) * r.a j * (((M / s.q : ℕ) : ℤ) * s.a i) := he
      _ = _ := by dsimp [c]; ac_rfl
  exact mul_left_cancel₀ (show c ≠ 0 from (mul_pos hqr hqs).ne') hcancel

lemma directions_surjective {a b : Vec d} (hab : transverse a b) :
    Function.Surjective (fun x : Torus d => (direction a x, direction b x)) := by
  obtain ⟨i, j, hij⟩ := hab
  let Δ := a i * b j - a j * b i
  have hn : Δ ≠ 0 := sub_ne_zero.mpr hij
  rintro ⟨t, w⟩
  obtain ⟨u, hu⟩ := DivisibleBy.surjective_smul UnitAddCircle ℤ hn t
  obtain ⟨v, hv⟩ := DivisibleBy.surjective_smul UnitAddCircle ℤ hn w
  change Δ • u = t at hu
  change Δ • v = w at hv
  refine ⟨Pi.single i (b j • u - a j • v) + Pi.single j (a i • v - b i • u), ?_⟩
  rw [Prod.mk.injEq]
  constructor
  · rw [← hu, direction_add, direction_single, direction_single, show Δ = _ from rfl,
      sub_smul]
    simp only [smul_sub, ← mul_smul]
    rw [mul_comm (a j) (a i)]
    abel
  · rw [← hv, direction_add, direction_single, direction_single, show Δ = _ from rfl,
      sub_smul]
    simp only [smul_sub, ← mul_smul]
    rw [mul_comm (b j) (a i), mul_comm (b i) (a j), mul_comm (b j) (b i)]
    abel

/-- Two row phases with a nonzero minor have product Haar distribution. -/
lemma joint_uniform (r s : Row d) (hM : 0 < M) (hr : r.q ∣ M) (hs : s.q ∣ M)
    (hab : transverse r.a s.a) :
    MeasurePreserving (fun x => (phase M r x, phase M s x)) volume
      ((volume : Measure UnitAddCircle).prod volume) := by
  let f := (phaseHom M r).prod (phaseHom M s)
  refine AddMonoidHom.measurePreserving (f := f)
    ((Work2.phase_cont M r).prodMk (Work2.phase_cont M s)) ?_ ?_
  · change Function.Surjective (fun x => (phase M r x, phase M s x))
    simp only [← direction_phaseCoeff]
    exact directions_surjective (transverse_scaled r s hM hr hs hab)
  · change volume Set.univ = (volume.prod volume : Measure (UnitAddCircle × UnitAddCircle)) Set.univ
    conv_rhs => rw [← Set.univ_prod_univ, Measure.prod_prod]
    rw [volume_pi, Measure.pi_univ]
    simp [AddCircle.measure_univ]

lemma joint_block_width (r s : Row d) (hN : 4 ≤ N) (hM : 0 < M) (hr : r.q ∣ M)
    (hs : s.q ∣ M) (hab : transverse r.a s.a) (u v : UnitAddCircle) :
    volume.real {x : Torus d | phase M r x + u ∈ Model.block N ∧
      phase M s x + v ∈ Model.block N} = (2 / (N : ℝ)) ^ 2 := by
  let A := (fun t : UnitAddCircle => t + u) ⁻¹' Model.block N
  let B := (fun t : UnitAddCircle => t + v) ⁻¹' Model.block N
  have hA : MeasurableSet A := (block_measurable N).preimage (measurable_id.add_const u)
  have hB : MeasurableSet B := (block_measurable N).preimage (measurable_id.add_const v)
  change volume.real ((fun x => (phase M r x, phase M s x)) ⁻¹' (A ×ˢ B)) = _
  rw [(joint_uniform r s hM hr hs hab).measureReal_preimage (hA.prod hB).nullMeasurableSet,
    measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  change volume.real A * volume.real B = _
  rw [(measurePreserving_add_right (volume : Measure UnitAddCircle) u).measureReal_preimage
      (block_measurable N).nullMeasurableSet,
    (measurePreserving_add_right (volume : Measure UnitAddCircle) v).measureReal_preimage
      (block_measurable N).nullMeasurableSet, block_width hN, pow_two]

end
end Height.Work8
