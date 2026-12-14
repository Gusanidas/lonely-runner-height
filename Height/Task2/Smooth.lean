module

public import Height.Task2.Boundary

/-!
Couple the orbit to the orbit plus independent noise from the product window.
Averaging the fixed-shift crossing bound controls the error even with a
restriction on time. In particular this applies to the extra blocker.
-/

@[expose] public section
noncomputable section
namespace Height.Work2
open MeasureTheory Finset Real
open scoped ComplexConjugate
local notation "𝕋" => UnitAddCircle

variable {d m M D : ℕ} {b : Vec d} {R : Fin m → Row d} {μ : ℝ}

lemma limited_integrable (b : Vec d) (D : ℕ) (B : Set 𝕋) :
    Integrable (fun x => ∫ t in B, box d D (x - orbit b t)) :=
  (show Integrable (fun p : Torus d × 𝕋 => box d D (p.1 - orbit b p.2))
      (volume.prod (volume.restrict B)) from
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)).integral_prod_left

lemma smooth_swap (b : Vec d) (D : ℕ) {S : Set (Torus d)} (hS : MeasurableSet S)
    {B : Set 𝕋} :
    (∫ x in S, ∫ t in B, box d D (x - orbit b t)) =
      ∫ z, volume.real (moved b S z ∩ B) * box d D z := by
  rw [integral_integral_swap_of_hasCompactSupport (by unfold Function.uncurry; fun_prop)
    (HasCompactSupport.of_compactSpace _)]
  let g (t : 𝕋) (z : Torus d) := S.indicator (fun _ => box d D z) (orbit b t + z)
  have h (t : 𝕋) : (∫ x in S, box d D (x - orbit b t)) = ∫ z, g t z := by
    rw [← integral_indicator hS, ← integral_add_left_eq_self _ (orbit b t)]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : orbit b t + z ∈ S <;> simp [g, hz]
  have hg : Integrable (Function.uncurry g) ((volume.restrict B).prod volume) := by
    let U := (fun p : 𝕋 × Torus d => orbit b p.1 + p.2) ⁻¹' S
    have hu : MeasurableSet U := hS.preimage (by fun_prop)
    have he : Function.uncurry g = U.indicator (fun p => box d D p.2) := by
      ext1 p
      by_cases h : orbit b p.1 + p.2 ∈ S <;> simp [Function.uncurry, g, U, Set.mem_preimage, h]
    rw [he]
    exact (Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_compactSpace _)).indicator hu
  simp_rw [h]
  rw [integral_integral_swap hg]
  apply integral_congr_ae
  filter_upwards with z
  have hm : MeasurableSet (moved b S z) := hS.preimage ((orbit_cont b).add continuous_const).measurable
  have e : (fun t => g t z) = (moved b S z).indicator (fun _ => box d D z) := by
    ext1 t
    by_cases h : orbit b t + z ∈ S <;> simp [moved, g, h]
  rw [e, integral_indicator_const _ hm, measureReal_def, Measure.restrict_apply hm, smul_eq_mul]
  rfl

lemma cutoff_spec (R : Fin m → Row d) (hd : 1 ≤ d) (hp : 0 < μ) (hu : μ ≤ 1) :
    cost R ≤ cutoff R μ ∧ 4 * d * (cost R : ℝ) ≤ μ * cutoff R μ := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hc : (0:ℝ) ≤ cost R := by positivity
  have hl : 1000 * (d:ℝ)^2 * cost R ≤ cutoff R μ * μ^2 :=
    (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have hs : 4 * (d:ℝ) * cost R ≤ 1000 * (d:ℝ)^2 * cost R :=
    mul_le_mul_of_nonneg_right (by nlinarith) hc
  have ht : 4 * (d:ℝ) * cost R ≤ μ * cutoff R μ := by
    nlinarith only [hs, hl, mul_le_mul_of_nonneg_left
      (show μ ^ 2 ≤ μ by nlinarith) (Nat.cast_nonneg (α := ℝ) (cutoff R μ))]
  refine ⟨?_, ht⟩
  have h : (cost R : ℝ) ≤ cutoff R μ := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (cutoff R μ)]
  exact_mod_cast h

lemma box_total (d D : ℕ) :
    (D + 2 : ℝ) * (∫ z : Torus d, (∑ i, ‖z i‖) * box d D z) ≤ d := by
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun _ _ => cint (by fun_prop)), Finset.mul_sum]
  simpa using sum_le_sum (s := univ) (fun i (_ : i ∈ (univ : Finset (Fin d))) => box_mean D i)

/-- A coupling estimate, valid after intersecting with *any* measurable set of times. -/
lemma smooth_error (hd : 1 ≤ d) (hM : 0 < M) (hq : ∀ j, (R j).q ∣ M)
    (hp : 0 < μ) (hu : μ ≤ 1) (hD : cutoff R μ * M ≤ D)
    (hf : FreeTo b (cutoff R μ)) {B : Set 𝕋} (hB : MeasurableSet B) :
    |volume.real (actualSet b M R ∩ B) -
      ∫ x in formalSet M R, ∫ t in B, box d D (x - orbit b t)| ≤ μ / 2 := by
  obtain ⟨hc, hs⟩ := cutoff_spec R hd hp hu
  let A := volume.real (actualSet b M R ∩ B)
  let g (z : Torus d) := volume.real (moved b (formalSet M R) z ∩ B)
  have hg : Integrable (fun z => g z * box d D z) := by
    have hm : Measurable (fun z => g z) := by
      let U := {p : Torus d × 𝕋 | orbit b p.2 + p.1 ∈ formalSet M R ∧ p.2 ∈ B}
      have hU : MeasurableSet U :=
        ((formal_meas M R).preimage (show Measurable (fun p : Torus d × 𝕋 => orbit b p.2 + p.1)
          by fun_prop)).inter (hB.preimage measurable_snd)
      exact (measurable_measure_prodMk_left (ν := volume) hU).ennreal_toReal
    refine (cint (box_cont d D)).mono' (hm.mul (box_cont _ _).measurable).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg measureReal_nonneg (box_pos D z))]
    exact mul_le_of_le_one_left (box_pos _ _) measureReal_le_one
  rw [smooth_swap _ _ (formal_meas _ _)]
  change |A - ∫ z, g z * box d D z| ≤ _
  have he : A = ∫ z, A * box d D z := by rw [integral_const_mul, box_mass, mul_one]
  rw [he, ← integral_sub ((cint (box_cont d D)).const_mul _) hg, ← Real.norm_eq_abs]
  let C := 2 * (M:ℝ) * cost R
  refine le_trans (norm_integral_le_of_norm_le
    (g := fun z : Torus d => C * ((∑ i, ‖z i‖) * box d D z)) (cint (by fun_prop)) ?_) ?_
  · filter_upwards with z
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (box_pos _ _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (change_bound hM hq (fun a ha => hf a (ha.trans hc)) B z) (box_pos _ _)
  rw [integral_const_mul]
  have hn : 0 ≤ C := by unfold C; positivity
  have ht : (cutoff R μ : ℝ) * M ≤ D := by exact_mod_cast hD
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < D + 2 by positivity)
  calc
    _ = C * ((D + 2 : ℝ) * (∫ z : Torus d, (∑ i, ‖z i‖) * box d D z)) := by ring
    _ ≤ C * d := mul_le_mul_of_nonneg_left (box_total d D) hn
    _ ≤ _ := by
      unfold C
      linarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) M),
        mul_le_mul_of_nonneg_left ht hp.le, hp]

lemma basic_error (hd : 1 ≤ d) (hM : 0 < M) (hq : ∀ j, (R j).q ∣ M)
    (hp : 0 < μ) (hu : μ ≤ 1) (hD : cutoff R μ * M ≤ D) (hf : FreeTo b (cutoff R μ)) :
    |volume.real (actualSet b M R) - ∫ x in formalSet M R, density b D x| ≤ μ / 2 := by
  simpa [density] using smooth_error hd hM hq hp hu hD hf MeasurableSet.univ

theorem mask : MaskGoal := by
  intro d m b R μ hd hp hu hq hf
  have h := basic_error hd (M := 1) one_pos (fun j => (hq j).symm ▸ dvd_refl 1) hp hu
    (D := cutoff R μ) (by simp) hf
  simp only [density_one hf, setIntegral_const, smul_eq_mul, mul_one] at h
  exact h.trans (by linarith)

end Height.Work2
