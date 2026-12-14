module

public import Height.Task8.Grid

@[expose] public section
namespace Height.Work8

open Finset MeasureTheory
open Translation
open scoped Classical
noncomputable section

variable {d m N M : ℕ}

def safeGrid [NeZero M] (R : Fin m → Row d) (x : Torus d) : ℝ :=
  ((univ.filter fun z : Grid M d => x + gridPoint z ∈ formalSet M R).card : ℝ) /
    Fintype.card (Grid M d)

lemma safeGrid_eq_sum [NeZero M] (R : Fin m → Row d) (x : Torus d) :
    safeGrid (M := M) R x =
      (∑ z : Grid M d,
        (formalSet M R).indicator (fun _ => (1 : ℝ)) (x + gridPoint z)) /
          Fintype.card (Grid M d) := by
  rw [safeGrid]
  congr 1
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  simp only [Nat.cast_one]
  rfl

lemma integral_safeGrid [NeZero M] (R : Fin m → Row d) {E : Set (Torus d)}
    (hE : MeasurableSet E) (hinv : Invariant M E) :
    (∫ x in E, safeGrid (M := M) R x) = volume.real (E ∩ formalSet M R) := by
  have hF := Work2.formal_meas M R
  let f (z : Grid M d) (x : Torus d) :=
    (formalSet M R).indicator (fun _ => (1 : ℝ)) (x + gridPoint z)
  have hmeas (z : Grid M d) : MeasurableSet ((fun x : Torus d => x + gridPoint z) ⁻¹' formalSet M R) :=
    hF.preimage (measurable_id.add_const _)
  have hf (z : Grid M d) : IntegrableOn (f z) E := (integrable_const (1 : ℝ)).indicator (hmeas z)
  have hi (z : Grid M d) : (∫ x in E, f z x) = volume.real (E ∩ formalSet M R) := by
    let v := gridPoint z
    have hSet : E ∩ (fun x : Torus d => x + v) ⁻¹' formalSet M R =
        (fun x : Torus d => x + v) ⁻¹' (E ∩ formalSet M R) := by
      ext x
      exact and_congr (hinv x v (gridPoint_torsion z)).symm Iff.rfl
    change (∫ x in E, ((fun x : Torus d => x + v) ⁻¹' formalSet M R).indicator
      (fun _ => (1 : ℝ)) x) = _
    rw [integral_indicator (hmeas z), Measure.restrict_restrict (hmeas z), Set.inter_comm,
      setIntegral_const, smul_eq_mul, mul_one, hSet,
      (measurePreserving_add_right (volume : Measure (Torus d)) v).measureReal_preimage
        (hE.inter hF).nullMeasurableSet]
  rw [show safeGrid (M := M) R = fun x => _ from funext (safeGrid_eq_sum R)]
  rw [integral_div, integral_finsetSum _ (fun z _ => hf z)]
  change (∑ z : Grid M d, ∫ x in E, f z x) / _ = _
  simp_rw [hi]
  rw [sum_const, nsmul_eq_mul, card_univ, mul_comm, mul_div_cancel_right₀]
  exact_mod_cast (Fintype.card_pos (α := Grid M d)).ne'

lemma shift_of_pointwise [NeZero M] (R : Fin m → Row d) {E : Set (Torus d)}
    (hE : MeasurableSet E) (hinv : Invariant M E)
    (C : Torus d → ℝ) (hCi : Integrable C) (hCn : ∀ x, 0 ≤ C x) (B : ℝ)
    (hB : (∫ x, C x) ≤ B)
    (hpoint : ∀ x, Real.exp (-3 * ∑ i, Z N M (R i) x) - 9 / 2 * C x ≤
      safeGrid (M := M) R x) :
    (∫ x in E, Real.exp (-3 * ∑ i, Z N M (R i) x)) - 9 / 2 * B ≤
      volume.real (E ∩ formalSet M R) := by
  let f (x : Torus d) := Real.exp (-3 * ∑ i, Z N M (R i) x)
  have hf : IntegrableOn f E := by
    have hm : Measurable f := Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_sum _ fun i _ => Z_measurable (R i)))
    refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (sum_nonneg fun i _ => (Z_range (R i) x).1))
  have hs : IntegrableOn (safeGrid (M := M) R) E := by
    rw [show safeGrid (M := M) R = fun x => _ from funext (safeGrid_eq_sum R)]
    refine (integrable_finsetSum _ fun z _ => ?_).div_const _
    exact (integrable_const (1 : ℝ)).indicator
      ((Work2.formal_meas M R).preimage (measurable_id.add_const _))
  have h := integral_mono (hf.sub (hCi.integrableOn.const_mul (9 / 2))) hs hpoint
  simp only [Pi.sub_apply] at h
  rw [integral_sub hf (hCi.integrableOn.const_mul _), integral_const_mul,
    integral_safeGrid R hE hinv] at h
  have hCE := (setIntegral_le_integral (s := E) hCi (Filter.Eventually.of_forall hCn)).trans hB
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hCE (by norm_num)) _).trans h

/-- For the empty family the bound is an equality, even at period one. -/
lemma shift_empty (R : Fin 0 → Row d) {E : Set (Torus d)} :
    (∫ x in E, Real.exp (-3 * ∑ i, Z N M (R i) x)) -
      9 / 2 * (2 / (N : ℝ))^2 * pairs (fun i => (R i).q) ≤
        volume.real (E ∩ formalSet M R) := by
  have hF : formalSet M R = Set.univ := by ext x; simp [formalSet]
  simp [hF, pairs, smul_eq_mul]

lemma shift_period_one (R : Fin m → Row d) (E : Set (Torus d))
    (hmoving : ∀ i, 1 < (R i).q) (hdiv : ∀ i, (R i).q ∣ 1) :
    (∫ x in E, Real.exp (-3 * ∑ i, Z N 1 (R i) x)) -
      9 / 2 * (2 / (N : ℝ))^2 * pairs (fun i => (R i).q) ≤
        volume.real (E ∩ formalSet 1 R) := by
  have hm : m = 0 := by
    by_contra hn
    let i : Fin m := ⟨0, Nat.pos_of_ne_zero hn⟩
    exact (Nat.ne_of_gt (hmoving i)) (Nat.dvd_one.mp (hdiv i))
  subst m
  exact shift_empty R

end
end Height.Work8
