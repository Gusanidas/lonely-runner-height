module

public import LonelyRunner.Periodization

@[expose] public section

open MeasureTheory Set

namespace LonelyRunner

private theorem cell_norm (v j : ℕ) (hv : 0 < v) {z : ℝ} (hz : |z| ≤ 1 / 2) :
    ‖v • ((((j : ℝ) + z) / v : ℝ) : UnitAddCircle)‖ = |z| := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, show (v:ℝ) * ((j + z) / v) = j + z by field_simp, QuotientAddGroup.mk_add]
  have hj : (((j : ℝ) : ℝ) : UnitAddCircle) = 0 := by
    exact (AddCircle.coe_eq_zero_iff 1).mpr ⟨(j : ℤ), by simp⟩
  rw [hj, zero_add, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by simpa using hz)]

/-- Integrate over each of the `v` disjoint arcs in coordinates centered at its midpoint. -/
theorem integral_badArc_cells {v : ℕ} (hv : 0 < v) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1/2)
    (B : Set UnitAddCircle) (hB : MeasurableSet B) :
    volume.real (badArc v d ∩ B) = (v : ℝ)⁻¹ * ∑ j ∈ Finset.range v,
      ∫ z in -d..d, B.indicator (fun _ => (1 : ℝ)) ((((j : ℝ) + z) / v : ℝ) : UnitAddCircle) := by
  classical
  let C := badArc v d ∩ B
  let f : ℝ → ℝ := fun t => C.indicator (fun _ => 1) (t : UnitAddCircle)
  let a : ℕ → ℝ := fun j => ((j : ℝ) - 1/2) / v
  have hC : MeasurableSet C := (measurableSet_badArc _ _).inter hB
  have hf (l r : ℝ) : IntervalIntegrable f volume l r := by
    rw [intervalIntegrable_iff]
    have he : f = ((fun t : ℝ => (t : UnitAddCircle)) ⁻¹' C).indicator (fun _ => 1) := by
      ext t; by_cases h : (t : UnitAddCircle) ∈ C <;> simp [f, h]
    rw [he]
    apply (integrableOn_const (measure_Ioc_lt_top (μ := volume)).ne).indicator
    exact hC.preimage AddCircle.measurable_mk'
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  have hcell (j : ℕ) : (∫ t in a j..a (j+1), f t) = (v : ℝ)⁻¹ *
      ∫ z in -d..d, B.indicator (fun _ => (1 : ℝ)) ((((j : ℝ)+z)/v : ℝ) : UnitAddCircle) := by
    let b : ℝ → ℝ := fun z => B.indicator (fun _ => 1) ((((j : ℝ)+z)/v : ℝ) : UnitAddCircle)
    have he : (∫ z in -(1/2:ℝ)..1/2, f (((j:ℝ)+z)/v)) = ∫ z in -d..d, b z := by
      calc
        _ = ∫ z in -(1/2:ℝ)..1/2, (Icc (-d) d).indicator b z := by
          apply intervalIntegral.integral_congr
          intro z hz
          rw [uIcc_of_le (by norm_num)] at hz
          have hn := cell_norm v j hv (abs_le.mpr hz)
          have hmem : ((((j:ℝ)+z)/v : ℝ) : UnitAddCircle) ∈ badArc v d ↔ z ∈ Icc (-d) d := by
            change ‖_‖ ≤ d ↔ _; rw [hn, abs_le]; rfl
          by_cases h : z ∈ Icc (-d) d <;> by_cases k : ((((j:ℝ)+z)/v : ℝ) : UnitAddCircle) ∈ B <;>
            simp [f, C, b, hmem, h, k]
        _ = _ := by
          rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc, setIntegral_indicator measurableSet_Icc]
          rw [inter_eq_right.mpr (Icc_subset_Icc (by linarith) hd'), intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
    rw [intervalIntegral.integral_comp_add_left (fun x => f (x/v)), intervalIntegral.integral_comp_div f hv'] at he
    rw [show ((j:ℝ)+ -(1/2))/v = a j by dsimp [a]; ring,
      show ((j:ℝ)+1/2)/v = a (j+1) by dsimp [a]; push_cast; ring, smul_eq_mul] at he
    rw [← he]; field_simp
  have he := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := v) (fun j _ => hf (a j) (a (j+1)))
  simp_rw [hcell, ← Finset.mul_sum] at he
  have ha : a v = a 0 + 1 := by dsimp [a]; push_cast; field_simp; ring
  rw [ha, UnitAddCircle.intervalIntegral_preimage (a 0) (C.indicator (fun _ => (1:ℝ))),
    integral_indicator hC, setIntegral_const, smul_eq_mul, mul_one] at he
  exact he.symm

private theorem cell_indicator_integrable (B : Set UnitAddCircle) (hB : MeasurableSet B)
    (f : ℝ → ℝ) (hf : Continuous f) (l r : ℝ) :
    IntervalIntegrable (fun z => B.indicator (fun _ => (1:ℝ)) (f z : UnitAddCircle)) volume l r := by
  have he : (fun z => B.indicator (fun _ => (1:ℝ)) (f z : UnitAddCircle)) =
      ((fun z => (f z : UnitAddCircle)) ⁻¹' B).indicator (fun _ => (1:ℝ)) := by
    ext z; by_cases h : (f z : UnitAddCircle) ∈ B <;> simp [h]
  rw [he, intervalIntegrable_iff]
  exact (integrableOn_const (measure_Ioc_lt_top (μ := volume)).ne).indicator
    (hB.preimage (AddCircle.measurable_mk'.comp hf.measurable))

private theorem cell_dilation {v : ℕ} (hv : 0 < v) {d s : ℝ} (hd : 0 ≤ d)
    (hs : 1 ≤ s) (hsd : s*d ≤ 1/2) {B C : Set UnitAddCircle}
    (hB : MeasurableSet B) (hC : MeasurableSet C)
    (h : ∀ j ∈ Finset.range v, ∀ z ∈ Icc (-d) d,
      ((((j:ℝ)+z)/v : ℝ) : UnitAddCircle) ∈ B → ((((j:ℝ)+s*z)/v : ℝ) : UnitAddCircle) ∈ C) :
    s * volume.real (badArc v d ∩ B) ≤ volume.real (badArc v (s*d) ∩ C) := by
  have hs0 : 0 ≤ s := by linarith
  have hd' : d ≤ 1/2 := (le_mul_of_one_le_left hd hs).trans hsd
  rw [integral_badArc_cells hv hd hd' B hB, integral_badArc_cells hv (mul_nonneg hs0 hd) hsd C hC,
    mul_left_comm, Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro j hj
  let f (z : ℝ) := C.indicator (fun _ => (1:ℝ)) ((((j:ℝ)+z)/v : ℝ) : UnitAddCircle)
  have he := intervalIntegral.smul_integral_comp_mul_left (a := -d) (b := d) f s
  rw [smul_eq_mul, mul_neg] at he
  rw [← he]
  apply mul_le_mul_of_nonneg_left _ hs0
  apply intervalIntegral.integral_mono_on (by linarith)
    (cell_indicator_integrable B hB _ (by fun_prop) _ _)
    (cell_indicator_integrable C hC _ (by fun_prop) _ _)
  intro z hz
  classical
  by_cases hb : ((((j:ℝ)+z)/v : ℝ) : UnitAddCircle) ∈ B
  · simp [hb, h j hj z hz hb]
  · simp only [indicator_of_notMem hb]; exact indicator_nonneg (fun _ _ => zero_le_one) _

/-- Stretching about a center of the faster speed preserves each simultaneous hit
of a slower speed. The displacement of the slower runner is at most `(s-1)*d`. -/
theorem slower_hit_dilation {u v : ℕ} (hv : 0 < v) (hu : u ≤ v) (j : ℕ) {z d s : ℝ}
    (hz : z ∈ Icc (-d) d) (hs : 1 ≤ s)
    (h : ((((j:ℝ)+z)/v : ℝ) : UnitAddCircle) ∈ badArc u d) :
    ((((j:ℝ)+s*z)/v : ℝ) : UnitAddCircle) ∈ badArc u (s*d) := by
  let t := (u : ℝ)*((j+z)/v)
  let e := (u : ℝ)/v * (s-1)*z
  have H : distZ t ≤ d := by
    simpa only [badArc, mem_ofPred_eq, ← AddCircle.coe_nsmul, nsmul_eq_mul, ← distZ_eq_norm, t] using h
  have hu' : 0 ≤ (u : ℝ)/v := by positivity
  have hratio : (u : ℝ)/v ≤ 1 := (div_le_one (by exact_mod_cast hv)).mpr (by exact_mod_cast hu)
  have he : |e| ≤ (s-1)*d := by
    rw [abs_mul, abs_mul, abs_of_nonneg hu', abs_of_nonneg (sub_nonneg.mpr hs)]
    calc
      _ = ((u:ℝ)/v) * ((s-1)*|z|) := by ring
      _ ≤ 1 * ((s-1)*|z|) := by gcongr
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left (abs_le.mpr hz) (sub_nonneg.mpr hs)
  have heq : (u:ℝ)*((j+s*z)/v) = t + e := by dsimp [t,e]; ring
  change ‖u • _‖ ≤ _
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, ← distZ_eq_norm, heq]
  calc
    distZ (t+e) ≤ |(t+e) - (round t : ℝ)| := round_le _ _
    _ = |(t-(round t : ℝ))+e| := by ring_nf
    _ ≤ distZ t + |e| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- Number of speeds whose bad arc contains this time. -/
noncomputable def hitCount (V : Finset ℕ) (d : ℝ) (t : UnitAddCircle) : ℕ :=
  ∑ v ∈ V, (badArc v d).indicator (fun _ => 1) t

theorem measurable_hitCount (V : Finset ℕ) (d : ℝ) : Measurable (hitCount V d) := by
  apply Finset.measurable_fun_sum
  exact fun v _ => measurable_const.indicator (measurableSet_badArc v d)

theorem hitCount_le_card (V : Finset ℕ) (d : ℝ) (t : UnitAddCircle) : hitCount V d t ≤ V.card := by
  unfold hitCount
  calc
    _ ≤ ∑ _v ∈ V, 1 := Finset.sum_le_sum (fun v _ => by by_cases h : t ∈ badArc v d <;> simp [h])
    _ = _ := by simp

noncomputable def excessMass (V : Finset ℕ) (d : ℝ) (k : ℕ) : ℝ :=
  ∫ t : UnitAddCircle, ((hitCount V d t - k : ℕ) : ℝ)

theorem integrable_excess (V : Finset ℕ) (d : ℝ) (k : ℕ) :
    Integrable (fun t => ((hitCount V d t - k : ℕ) : ℝ)) := by
  apply (integrable_const (V.card : ℝ)).mono'
  · exact ((Measurable.of_discrete (f := fun m : ℕ => ((m-k : ℕ) : ℝ))).comp (measurable_hitCount V d)).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro t; rw [Real.norm_natCast]; exact_mod_cast (Nat.sub_le _ _).trans (hitCount_le_card V d t)

theorem excess_integrable_zero (V : Finset ℕ) (d : ℝ) :
    Integrable (fun t => (hitCount V d t : ℝ)) := by simpa using integrable_excess V d 0

private def layer (V : Finset ℕ) (d : ℝ) (k : ℕ) : Set UnitAddCircle := {t | k ≤ hitCount V d t}
private theorem measurable_layer (V : Finset ℕ) (d : ℝ) (k : ℕ) : MeasurableSet (layer V d k) :=
  measurableSet_le measurable_const (measurable_hitCount V d)

private theorem excessMass_insert (V : Finset ℕ) {v : ℕ} (hv : v ∉ V) (d : ℝ) (k : ℕ) :
    excessMass (insert v V) d k = excessMass V d k + volume.real (badArc v d ∩ layer V d k) := by
  let C := badArc v d ∩ layer V d k
  have hC : MeasurableSet C := (measurableSet_badArc _ _).inter (measurable_layer _ _ _)
  have he (t : UnitAddCircle) : ((hitCount (insert v V) d t - k : ℕ) : ℝ) =
      ((hitCount V d t - k : ℕ) : ℝ) + C.indicator (fun _ => (1:ℝ)) t := by
    rw [hitCount, Finset.sum_insert hv]
    change (((badArc v d).indicator (fun _ => 1) t + hitCount V d t - k : ℕ) : ℝ) = _
    by_cases h : t ∈ badArc v d
    · by_cases h' : k ≤ hitCount V d t
      · have hc : t ∈ C := ⟨h,h'⟩
        simp only [indicator_of_mem h, indicator_of_mem hc]
        exact_mod_cast (show 1 + hitCount V d t - k = hitCount V d t - k + 1 by omega)
      · have hc : t ∉ C := fun hmem => h' hmem.2
        simp only [indicator_of_mem h, indicator_of_notMem hc, add_zero]
        congr 1; omega
    · have hc : t ∉ C := fun hmem => h hmem.1
      simp [h,hc]
  simp only [excessMass, he, integral_add (integrable_excess _ _ _) ((integrable_const _).indicator hC),
    integral_indicator hC, setIntegral_const, smul_eq_mul, mul_one, C]

/-- The expected excess above any multiplicity threshold grows at least linearly
when every radius is dilated. -/
theorem excessMass_dilation (V : Finset ℕ) (hpos : ∀ v ∈ V, 0 < v) (k : ℕ)
    {d s : ℝ} (hd : 0 ≤ d) (hs : 1 ≤ s) (hsd : s*d ≤ 1/2) :
    s * excessMass V d k ≤ excessMass V (s*d) k := by
  induction V using Finset.induction_on_max with
  | empty => simp [excessMass, hitCount]
  | insert v V hmax ih =>
    have hv : v ∉ V := fun hv => (hmax v hv).false
    have hv' := hpos v (Finset.mem_insert_self _ _)
    rw [excessMass_insert V hv, excessMass_insert V hv, mul_add]
    apply add_le_add (ih (fun u hu => hpos u (Finset.mem_insert_of_mem hu)))
    apply cell_dilation hv' hd hs hsd (measurable_layer _ _ _) (measurable_layer _ _ _)
    intro j _ z hz hk
    change k ≤ hitCount V d _ at hk
    change k ≤ hitCount V (s*d) _
    apply le_trans hk
    apply Finset.sum_le_sum
    intro u hu
    by_cases hh : ((((j:ℝ)+z)/v : ℝ) : UnitAddCircle) ∈ badArc u d
    · simp only [indicator_of_mem hh, indicator_of_mem (slower_hit_dilation hv' (hmax u hu).le j hz hs hh), le_refl]
    · simp [hh]

end LonelyRunner
