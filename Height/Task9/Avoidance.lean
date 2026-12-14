module

public import Height.Round3
public import Height.Round2Results
public import Height.Removal.Iteration

@[expose] public section

namespace Height.Work9

open Finset MeasureTheory Removal Schedule Translation
open scoped Classical

noncomputable section

variable {d m n M : ℕ}

lemma ordinary_measurable {F : Speeds} (a : ↥F → Vec d) :
    MeasurableSet (ordinary n a) := by
  unfold ordinary
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => ((Work8.block_measurable (n+1)).preimage
    (show Continuous (direction (a i)) by unfold direction; fun_prop).measurable).compl

lemma ordinary_preimage_invariant {F : Speeds} (a : ↥F → Vec d) :
    Invariant M ((fun x : Torus d => M • x) ⁻¹' ordinary n a) := by
  intro x y hy
  simp only [Set.mem_preimage, smul_add, hy, add_zero]

lemma torus_dilation (hM : 0 < M) :
    MeasurePreserving (fun x : Torus d => M • x) volume volume := by
  have h (i : Fin d) : MeasurePreserving (fun t : UnitAddCircle => M • t) volume volume := by
    simpa only [natCast_zsmul] using
      Measure.measurePreserving_zsmul (volume : Measure UnitAddCircle)
        (show (M : ℤ) ≠ 0 by exact_mod_cast hM.ne')
  exact volume_preserving_pi (α' := fun _ : Fin d => UnitAddCircle)
    (β' := fun _ : Fin d => UnitAddCircle) h

lemma torus_mass : (volume : Measure (Torus d)).real Set.univ = 1 := by
  rw [measureReal_def, volume_pi, Measure.pi_univ]
  simp [AddCircle.measure_univ]

private lemma bounded_integrable {f : Torus d → ℝ} (hm : Measurable f)
    {C : ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ C) : Integrable f := by
  refine (integrable_const C).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (hf x).1]
  exact (hf x).2

/-- Integrate the tangent of the exponential at the upper bound for the conditional mean. -/
private lemma tangent_lower {E : Set (Torus d)} {z : Torus d → ℝ}
    (hz : Integrable z) (hz0 : ∀ x, 0 ≤ z x) (hmean : (∫ x, z x) ≤ 2)
    {t : ℝ} (ht : 0 < t) (hmass : 1/t ≤ volume.real E) :
    (1/t) * Real.exp (-6*t) ≤ ∫ x in E, Real.exp (-3*z x) := by
  let e := Real.exp (-6*t)
  have he : 0 ≤ e := Real.exp_nonneg _
  have hf : Integrable (fun x => Real.exp (-3*z x)) := by
    refine (integrable_const (1 : ℝ)).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable
        (aestronglyMeasurable_const.mul hz.aestronglyMeasurable))
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    linarith [hz0 x]
  have htangent (x : Torus d) : e * ((1+6*t) - 3*z x) ≤ Real.exp (-3*z x) := by
    rw [show -3*z x = -6*t + (6*t - 3*z x) by ring, Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ he
    linarith [Real.add_one_le_exp (6*t - 3*z x)]
  have hg : IntegrableOn (fun x => (1+6*t) - 3*z x) E :=
    (integrable_const _).sub (hz.integrableOn.const_mul _)
  have hint := integral_mono (hg.const_mul e) hf.integrableOn htangent
  rw [integral_const_mul, integral_sub (integrable_const _) (hz.integrableOn.const_mul _),
    setIntegral_const, smul_eq_mul, integral_const_mul] at hint
  have hzE : (∫ x in E, z x) ≤ 2 :=
    (setIntegral_le_integral hz (Filter.Eventually.of_forall hz0)).trans hmean
  have htmass : 1 ≤ volume.real E * t := by
    rwa [div_le_iff₀ ht] at hmass
  have hg' : 1/t ≤ volume.real E * (1+6*t) - 3 * (∫ x in E, z x) := by
    linarith [htmass]
  rw [mul_comm (1/t)]
  exact (mul_le_mul_of_nonneg_left hg' he).trans hint

lemma xi_pos {u : ℕ} (hu : 0 < u) : 0 < invXi u := by
  unfold invXi
  positivity

lemma rho_pos {u : ℕ} (hu : 0 < u) : 0 < invRho u := by
  unfold invRho
  have := xi_pos hu
  positivity

lemma xi_eq (u : ℕ) : 1 / (invXi u : ℝ) = (1 / (u : ℝ))^2 / 8 := by
  simp [invXi, mul_comm, div_eq_mul_inv]

lemma rho_eq {u : ℕ} (hu : 0 < u) :
    2 * Model.eta (beta (rounds u)) = 1 / (invRho u : ℝ) := by
  have hr : (invRho u : ℝ) ≠ 0 := by exact_mod_cast (rho_pos hu).ne'
  simp only [Model.eta, beta, rounds, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

private lemma rho_small {u : ℕ} (hu : 0 < u) :
    19 / (invRho u : ℝ) < (1 / (invXi u : ℝ)) * Real.exp (-6 * (invXi u : ℝ)) := by
  let t : ℝ := invXi u
  let p : ℝ := (2 : ℝ)^(12 * invXi u)
  have ht : 0 < t := Nat.cast_pos.mpr (xi_pos hu)
  have hp : 0 < p := by unfold p; positivity
  have hpow : Real.exp (6*t) ≤ p := by
    rw [← Real.log_le_log_iff (Real.exp_pos _) hp, Real.log_exp]
    simp only [p, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
    change 6*t ≤ (12*t)*Real.log 2
    nlinarith [mul_le_mul_of_nonneg_right
      (show (1:ℝ)/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) ht.le]
  have hinv : (invRho u : ℝ) = 100 * t * p := by
    simp [invRho, t, p]
  change 19 / (invRho u : ℝ) < (1/t) * Real.exp (-6*t)
  rw [hinv, show -6*t = -(6*t) by ring, Real.exp_neg, one_div, ← mul_inv]
  calc
    _ < 1 / (t*p) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_pos ht hp]
    _ ≤ _ := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hpow ht.le)

/-- The moving rows force the invariant fixed-row avoidance event to have small mass. -/
lemma fixed_avoidance {u : ℕ} (hu : 0 < u) (hn : 3 ≤ n) (hM : 0 < M) (hm : m ≤ n)
    (R : Fin m → Row d) (E : Set (Torus d)) (hE : MeasurableSet E) (hi : Invariant M E)
    (hr : ∀ i, 1 < (R i).q ∧ (R i).q ∣ M ∧ reduced (R i) ∧
      (R i).forbid = Model.block (n+1))
    (hp : (pairs fun i => (R i).q : ℝ) ≤ (1 / (invRho u : ℝ)) * (n : ℝ)^2)
    (hcover : volume.real (E ∩ formalSet M R) ≤ 1 / (invRho u : ℝ)) :
    volume.real E < 1 / (invXi u : ℝ) := by
  let ρ : ℝ := 1 / (invRho u : ℝ)
  let w : ℝ := 2 / ((n+1 : ℕ) : ℝ)
  let z (x : Torus d) := ∑ i, Z (n+1) M (R i) x
  have hrow i := translation_mean (R i) (N := n+1) (M := M) (by omega) (by omega) (hr i).2.1
  have hz0 x : 0 ≤ z x := sum_nonneg fun i _ => ((hrow i).2.1 x).1
  have hInt (i : Fin m) : Integrable (Z (n+1) M (R i)) :=
    bounded_integrable (hrow i).1 (hrow i).2.1
  have hz : Integrable z := integrable_finsetSum _ (fun i _ => hInt i)
  have hN : (0 : ℝ) < ((n+1 : ℕ) : ℝ) := by positivity
  have hwidth : w * (n : ℝ) ≤ 2 := by
    dsimp [w]
    rw [div_mul_eq_mul_div, div_le_iff₀ hN]
    push_cast
    linarith
  have hzmean : (∫ x, z x) ≤ 2 := by
    unfold z
    rw [integral_finsetSum _ (fun i _ => hInt i)]
    simp_rw [show ∀ i, (∫ x, Z (n+1) M (R i) x) = w from fun i => (hrow i).2.2.2]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (by unfold w; positivity)).trans hwidth
  have hshift := translation_bound R E (N := n+1) (M := M)
    (by omega) (by omega) hr hE hi
  have herr : 9/2 * w^2 * (pairs fun i => (R i).q : ℝ) ≤ 18 * ρ := by
    calc
      _ ≤ 9/2 * w^2 * (ρ * (n:ℝ)^2) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = 9/2 * ρ * (w * (n:ℝ))^2 := by ring
      _ ≤ _ := by
        have hw2 := pow_le_pow_left₀ (show 0 ≤ w * (n:ℝ) by unfold w; positivity) hwidth 2
        calc
          _ ≤ 9/2 * ρ * (2:ℝ)^2 := mul_le_mul_of_nonneg_left hw2 (by unfold ρ; positivity)
          _ = _ := by ring
  have hupper : (∫ x in E, Real.exp (-3*z x)) ≤ 19*ρ := by
    change (∫ x in E, Real.exp (-3*z x)) -
      9/2 * w^2 * (pairs fun i => (R i).q : ℝ) ≤ volume.real (E ∩ formalSet M R) at hshift
    change volume.real (E ∩ formalSet M R) ≤ ρ at hcover
    linarith
  by_contra! hmass
  have hlower := tangent_lower hz hz0 hzmean (by exact_mod_cast xi_pos hu) hmass
  have hstrict : 19 * ρ < (1 / (invXi u : ℝ)) * Real.exp (-6 * (invXi u : ℝ)) := by
    simpa only [ρ, mul_one_div] using rho_small hu
  exact hstrict.not_ge (hlower.trans hupper)

end

end Height.Work9
