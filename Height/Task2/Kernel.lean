module

public import Height.Rows
public import Height.Digits
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Dynamics.Ergodic.AddCircle
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp

/-!
The sine window on the unit circle. Projecting onto the neighbouring frequencies
computes the first cosine moment with zero boundary terms. Integrating the
inequality from the square of ((D+2)‖t‖ - 1) gives the first distance moment.
-/

@[expose] public section
noncomputable section
namespace Height.Work2
open MeasureTheory Finset Real
open scoped ComplexConjugate
local notation "𝕋" => UnitAddCircle

scoped instance : IsProbabilityMeasure (volume : Measure 𝕋) :=
  ⟨by simp [AddCircle.measure_univ]⟩

theorem cint {X E : Type} [TopologicalSpace X] [CompactSpace X] [MeasureSpace X]
    [OpensMeasurableSpace X] [NormedAddCommGroup E]
    [IsFiniteMeasure (volume : Measure X)] {f : X → E}
    (h : Continuous f) : Integrable f := h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma orth (k : ℤ) : (∫ t : 𝕋, fourier k t) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · simp [hk]
  · exact integral_eq_zero_of_add_right_eq_neg (fourier_add_half_inv_index hk one_pos)

def angle (D : ℕ) := π / (D + 2 : ℝ)
def c (D : ℕ) (i : ℤ) := sin ((i + 1 : ℝ) * angle D)
abbrev Idx (D : ℕ) := Fin (D + 1)
def energy (D : ℕ) := ∑ i : Idx D, c D i ^ 2
def wave (D : ℕ) (t : 𝕋) := ∑ i : Idx D, (c D i : ℂ) * fourier i t
def ker (D : ℕ) (t : 𝕋) := ‖wave D t‖ ^ 2 / energy D

lemma energy_pos (D : ℕ) : 0 < energy D := by
  refine sum_pos' (fun i _ => sq_nonneg _) ⟨0, mem_univ _, sq_pos_of_pos ?_⟩
  simp only [c, Fin.val_zero, Nat.cast_zero, Int.cast_zero, zero_add, one_mul]
  apply Real.sin_pos_of_pos_of_lt_pi (by unfold angle; positivity)
  exact div_lt_self Real.pi_pos (by linarith [Nat.cast_nonneg (α := ℝ) D])

@[fun_prop] lemma wave_cont (D : ℕ) : Continuous (wave D) := by unfold wave; fun_prop
@[fun_prop] lemma ker_cont (D : ℕ) : Continuous (ker D) := by unfold ker; fun_prop
lemma ker_pos (D : ℕ) (t : 𝕋) : 0 ≤ ker D t := div_nonneg (sq_nonneg _) (energy_pos D).le

lemma projection (D : ℕ) (k : ℤ) (h₁ : -1 ≤ k) (h₂ : k ≤ (D : ℤ) + 1) :
    (∫ t : 𝕋, fourier k t * conj (wave D t)) = (c D k : ℂ) := by
  simp only [wave, map_sum, map_mul, Complex.conj_ofReal, ← fourier_neg, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => cint (by fun_prop))]
  simp_rw [mul_left_comm (fourier k _) (Complex.ofReal _), ← fourier_add, integral_const_mul, orth]
  by_cases h : 0 ≤ k ∧ k ≤ D
  · let j : Idx D := ⟨k.toNat, by omega⟩
    rw [sum_eq_single j]
    · have hj : (j.val : ℤ) = k := by dsimp [j]; omega
      simp [hj]
    · intro i _ hne
      have hi : k + -(i.val : ℤ) ≠ 0 := by intro he; apply hne; ext; dsimp [j]; omega
      simp [hi]
    · simp
  · rw [sum_eq_zero]
    · rcases (show k = -1 ∨ k = D + 1 by omega) with rfl | rfl
      · simp [c]
      · have ha : ((D : ℝ) + 1 + 1) * angle D = π := by unfold angle; field_simp; ring
        simp [c, ha]
    · intro i _
      have hi : k + -(i.val : ℤ) ≠ 0 := by omega
      simp [hi]

lemma moment (D : ℕ) (k : ℤ) (hk : -1 ≤ k) (hk' : k ≤ 1) :
    (∫ t : 𝕋, fourier k t * (‖wave D t‖ ^ 2 : ℝ)) =
    ∑ i : Idx D, (c D i : ℂ) * c D (k + i) := by
  have he (t : 𝕋) : fourier k t * (‖wave D t‖ ^ 2 : ℝ) =
      ∑ i : Idx D, (c D i : ℂ) * (fourier (k + i) t * conj (wave D t)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← mul_assoc]
    conv_lhs => arg 1; arg 2; unfold wave
    rw [Finset.mul_sum, Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    rw [fourier_add]
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => cint (by fun_prop))]
  apply sum_congr rfl
  intro i _
  rw [integral_const_mul, projection D _ (by omega) (by omega)]

lemma mass (D : ℕ) : (∫ t, ‖wave D t‖ ^ 2) = energy D := by
  apply Complex.ofReal_injective
  have h := moment D 0 (by decide) (by decide)
  simp only [fourier_zero, one_mul, zero_add, integral_complex_ofReal] at h
  simpa only [energy, Complex.ofReal_sum, Complex.ofReal_mul, sq] using h

lemma ker_mass (D : ℕ) : (∫ t, ker D t) = 1 := by
  unfold ker
  rw [integral_div, mass, div_self (energy_pos _).ne']

def cosine (t : 𝕋) := (fourier 1 t).re

lemma ker_cos (D : ℕ) : (∫ t, cosine t * ker D t) = cos (angle D) := by
  have h (t : 𝕋) : fourier 1 t * (‖wave D t‖ ^ 2 : ℝ) +
      fourier (-1) t * (‖wave D t‖ ^ 2 : ℝ) =
      2 * ((cosine t * ‖wave D t‖ ^ 2 : ℝ) : ℂ) := by
    rw [← add_mul, fourier_neg, Complex.add_conj]
    simp [cosine, mul_assoc]
  have e := congrArg₂ (· + ·) (moment D 1 (by decide) (by decide))
    (moment D (-1) (by decide) (by decide))
  rw [← integral_add (cint (by fun_prop)) (cint (by fun_prop)), ← sum_add_distrib] at e
  simp_rw [h, integral_const_mul, integral_complex_ofReal] at e
  have hr (i : ℤ) : c D (1 + i) + c D (-1 + i) = 2 * cos (angle D) * c D i := by
    unfold c
    push_cast
    rw [sin_add_sin, show ((1 + (i : ℝ) + 1) * angle D + (-1 + i + 1) * angle D) / 2 =
      (i + 1) * angle D by ring, show ((1 + (i : ℝ) + 1) * angle D -
      (-1 + i + 1) * angle D) / 2 = angle D by ring]
    ring
  have eq : (∫ t, cosine t * ‖wave D t‖ ^ 2) = cos (angle D) * energy D := by
    apply Complex.ofReal_injective
    apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
    rw [e, energy, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← mul_add, ← Complex.ofReal_add, hr]
    push_cast
    ring
  unfold ker
  simp_rw [← mul_div_assoc]
  rw [integral_div, eq, mul_div_cancel_right₀ _ (energy_pos _).ne']

lemma cos_dist (t : 𝕋) : 8 * ‖t‖ ^ 2 ≤ 1 - cosine t := by
  obtain ⟨x, hx, hx'⟩ : ∃ x : ℝ, (x : 𝕋) = t ∧ |x| = ‖t‖ := by
    induction t using QuotientAddGroup.induction_on with
    | _ r =>
      refine ⟨r - round r, ?_, UnitAddCircle.norm_eq.symm⟩
      have hz : ((round r : ℝ) : 𝕋) = 0 :=
        (AddCircle.coe_eq_zero_iff 1).mpr ⟨round r, by simp⟩
      rw [AddCircle.coe_sub, hz, sub_zero]
  have ht : ‖t‖ ≤ 1/2 := by simpa using AddCircle.norm_le_half_period 1 (x := t) one_ne_zero
  have hs := Real.le_sin_mul (x := 2 * ‖t‖) (by positivity) (by linarith)
  rw [show π / 2 * (2 * ‖t‖) = π * ‖t‖ by ring] at hs
  have hc : cosine t = cos (2 * (π * ‖t‖)) := by
    unfold cosine
    rw [← hx', ← hx, fourier_coe_apply]
    rw [show 2 * (π : ℂ) * Complex.I * (↑(1:ℤ)) * x / ((1 : ℝ) : ℂ) =
      ((2 * (π * x) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, mul_neg, Real.cos_neg]
  rw [hc, Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq (π * ‖t‖), norm_nonneg t]

lemma ker_mean (D : ℕ) : ((D : ℝ) + 2) * (∫ t, ‖t‖ * ker D t) ≤ 1 := by
  let u : ℝ := D + 2
  have hu : 0 < u := by unfold u; positivity
  have ha : u ^ 2 * (1 - cos (angle D)) ≤ 8 := by
    have hp : 0 ≤ angle D / 2 := by unfold angle; positivity
    have hq : angle D / 2 ≤ π := by
      have : angle D ≤ π := div_le_self Real.pi_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) D])
      linarith [Real.pi_pos]
    have hs := mul_le_mul_of_nonneg_left (Real.sin_le hp) hu.le
    have he : u * (angle D / 2) = π / 2 := by
      change u * (π / u / 2) = _
      field_simp
    rw [he] at hs
    have hs' : (u * sin (angle D / 2)) ^ 2 ≤ 2 ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hu.le (Real.sin_nonneg_of_nonneg_of_le_pi hp hq))
        (by linarith [Real.pi_lt_four]) _
    have hc := Real.cos_two_mul (angle D / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at hc
    rw [show 1 - cos (angle D) = 2 * sin (angle D / 2) ^ 2 by
      linarith [Real.sin_sq_add_cos_sq (angle D / 2)]]
    nlinarith
  have h : (∫ t, (16 * u) * (‖t‖ * ker D t)) ≤
      ∫ t, ((8 + u^2) * ker D t - u^2 * (cosine t * ker D t)) := by
    unfold cosine
    refine integral_mono (cint (by fun_prop)) (cint (by fun_prop)) (fun t => ?_)
    have he := mul_le_mul_of_nonneg_left (cos_dist t) (sq_nonneg u)
    have hi : 16 * u * ‖t‖ ≤ 8 + u^2 - u^2 * cosine t := by
      nlinarith [sq_nonneg (u * ‖t‖ - 1)]
    unfold cosine at hi
    linarith only [mul_le_mul_of_nonneg_right hi (ker_pos D t)]
  rw [integral_sub (cint (by fun_prop)) (cint (by unfold cosine; fun_prop)),
    integral_const_mul, integral_const_mul, integral_const_mul, ker_mass, ker_cos] at h
  change u * _ ≤ _
  linarith

end Height.Work2
