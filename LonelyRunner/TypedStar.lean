module

public import LonelyRunner.StarRows
public import LonelyRunner.EnvelopeNorm

@[expose] public section

namespace LonelyRunner
open Finset

noncomputable def typedWeight (x y : ℝ) (p : ℕ × ℕ) := (if isAxis p then x else y)*vertexWeight p

private theorem interior_star {ι : Type*} (T : Finset ι) (F : ι → ℕ × ℕ) {e : ℕ} (he : e=53 ∨ e=87)
    (hr : ∀ i ∈ T, ((F i).1=1 ∨ 1270 < (F i).1) ∧ ((F i).2=1 ∨ 1270 < (F i).2))
    (hs : ∀ i ∈ T,∀ j ∈ T,i ≠ j → 2^e < quotientHeight (F i) (F j))
    {c d U V S : ℝ} (hc : 0 < c) (hd : 0 < d) (hU : 0 < U) (hV : 0 < V) (hS : 0 < S)
    (hedge : ∀ i ∈ T,c*(F i).2 ≤ U ∧ d*(F i).1 ≤ V ∧ c*d*(((F i).1:ℝ)*(F i).2) ≤ S) :
    (∑ i ∈ interiorsOf T F,vertexWeight (F i)) ≤ interiorDensity e*Real.sqrt (S/(c*d))*boxKernel (U*V/S) := by
  let I := interiorsOf T F
  have H (i : ι) (hi : i ∈ I) := Finset.mem_filter.mp hi
  exact separated_interior_row I (fun i => (F i).1) (fun i => (F i).2) he
    (fun i hi => ⟨((hr i (H i hi).1).1).resolve_left (fun h => (H i hi).2 (.inl h)),
      ((hr i (H i hi).1).2).resolve_left (fun h => (H i hi).2 (.inr h))⟩)
    (fun i hi j hj hn => hs i (H i hi).1 j (H j hj).1 hn) hU hV hS hc hd (fun i hi => hedge i (H i hi).1)

private theorem scale_center (p : ℕ × ℕ) {S : ℝ} (hS : 0 ≤ S) :
    Real.sqrt (S/((p.1:ℝ)*p.2))=Real.sqrt S*vertexWeight p := by
  rw [Real.sqrt_div hS]; unfold vertexWeight; ring

/-- An unscaled row with all its units, using outward-rounded packing coefficients. -/
theorem inclusive_star_row {ι : Type*} (T : Finset ι) (F : ι → ℕ × ℕ) (p : ℕ × ℕ) {e : ℕ} (he : e=53 ∨ e=87)
    (hr : ∀ i ∈ T, ((F i).1=1 ∨ 1270 < (F i).1) ∧ ((F i).2=1 ∨ 1270 < (F i).2))
    (hs : ∀ i ∈ T,∀ j ∈ T,i ≠ j → 2^e < quotientHeight (F i) (F j))
    {U V S a b : ℝ} (hp : 0 < p.1 ∧ 0 < p.2) (hU : 0 < U) (hV : 0 < V) (hS : 0 < S)
    (ha : axisDensity e ≤ a) (hb : interiorDensity e ≤ b)
    (hedge : ∀ i ∈ T,(p.1:ℝ)*(F i).2 ≤ U ∧ (p.2:ℝ)*(F i).1 ≤ V ∧
      ((p.1:ℝ)*p.2)*(((F i).1:ℝ)*(F i).2) ≤ S) :
    (∑ i ∈ T,vertexWeight (F i)) ≤ (1+4*a+b*boxKernel (U*V/S))*Real.sqrt S*vertexWeight p := by
  have hc : (0:ℝ) < p.1 := by exact_mod_cast hp.1
  have hd : (0:ℝ) < p.2 := by exact_mod_cast hp.2
  have HA := (star_axes T F he hr hs hc hd hU hV hS hedge).1
  have HI := interior_star T F he hr hs hc hd hU hV hS hedge
  have HO := star_units T F hs (fun i hi => (le_div_iff₀ (mul_pos hc hd)).mpr ((mul_comm _ _).le.trans (hedge i hi).2.2))
  rw [sum_by_vertex_type T F]
  have H := add_le_add (add_le_add HA HI) HO
  rw [scale_center p hS.le] at H
  have H₀ : 0 ≤ Real.sqrt S*vertexWeight p := by unfold vertexWeight; positivity
  have H₁ := mul_le_mul_of_nonneg_right ha H₀
  have H₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb H₀) (boxKernel_nonneg (U*V/S))
  nlinarith only [H,H₁,H₂]

/-- A nonunit star with the two vertex weights of the Schur test. -/
theorem typed_star_row {ι : Type*} (T : Finset ι) (F : ι → ℕ × ℕ) (p : ℕ × ℕ) {e : ℕ} (he : e=53 ∨ e=87)
    (hr : ∀ i ∈ T, ((F i).1=1 ∨ 1270 < (F i).1) ∧ ((F i).2=1 ∨ 1270 < (F i).2))
    (hs : ∀ i ∈ T,∀ j ∈ T,i ≠ j → 2^e < quotientHeight (F i) (F j))
    (hn : ∀ i ∈ T,F i≠(1,1))
    {U V S a b A I D : ℝ} (hp : 0 < p.1 ∧ 0 < p.2) (hU : 0 < U) (hV : 0 < V) (hS : 0 < S)
    (ha : axisDensity e ≤ a) (hb : interiorDensity e ≤ b) (hA : 0 ≤ A) (hI : 0 ≤ I)
    (heqA : 2*a*(1+min 1 (Real.sqrt (U*V/S/1270)))*A+b*boxKernel (U*V/S)*I ≤ D*A)
    (heqI : 4*a*A+b*boxKernel (U*V/S)*I ≤ D*I)
    (hedge : ∀ i ∈ T,(p.1:ℝ)*(F i).2 ≤ U ∧ (p.2:ℝ)*(F i).1 ≤ V ∧
      ((p.1:ℝ)*p.2)*(((F i).1:ℝ)*(F i).2) ≤ S) :
    (∑ i ∈ T,typedWeight A I (F i)) ≤ D*Real.sqrt S*typedWeight A I p := by
  have hc : (0:ℝ) < p.1 := by exact_mod_cast hp.1
  have hd : (0:ℝ) < p.2 := by exact_mod_cast hp.2
  let Q := Real.sqrt (S/((p.1:ℝ)*p.2))
  let K := boxKernel (U*V/S)
  let Z := min 1 (Real.sqrt (U*V/S/1270))
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  have hK : 0 ≤ K := boxKernel_nonneg _
  have hZ : 0 ≤ Z := le_min (by norm_num) (Real.sqrt_nonneg _)
  have H := star_axes T F he hr hs hc hd hU hV hS hedge
  have H₂ := interior_star T F he hr hs hc hd hU hV hS hedge
  have HI : I*(∑ i ∈ interiorsOf T F,vertexWeight (F i)) ≤ I*(b*Q*K) :=
    mul_le_mul_of_nonneg_left (H₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hQ) hK)) hI
  have hmass : (∑ i ∈ T,typedWeight A I (F i)) =
      A*(∑ i ∈ axesOf T F,vertexWeight (F i))+I*(∑ i ∈ interiorsOf T F,vertexWeight (F i)) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    simp only [axesOf,interiorsOf,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i hi
    by_cases h : isAxis (F i) <;> simp [h,hn i hi,typedWeight]
  rw [hmass]
  by_cases hpA : isAxis p
  · have hpA' : (p.1:ℝ)=1 ∨ (p.2:ℝ)=1 := hpA.elim (fun h => .inl (by exact_mod_cast h)) (fun h => .inr (by exact_mod_cast h))
    have HA := H.2 hpA'
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2))
      (by linarith : 0 ≤ 1+Z)) hQ
    have H₁ := add_le_add (mul_le_mul_of_nonneg_left (HA.trans hmul) hA) HI
    have H₃ := mul_le_mul_of_nonneg_right heqA hQ
    change _ ≤ (D*A)*Q at H₃
    rw [typedWeight,ite_eq_left hpA]
    have h := scale_center p hS.le
    change Q=_ at h
    dsimp only [Z,K] at H₁
    rw [h] at H₁ H₃
    linarith only [H₁,H₃]
  · have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 4)) hQ
    have H₁ := add_le_add (mul_le_mul_of_nonneg_left (H.1.trans hmul) hA) HI
    have H₃ := mul_le_mul_of_nonneg_right heqI hQ
    change _ ≤ (D*I)*Q at H₃
    rw [typedWeight,ite_eq_right hpA]
    have h := scale_center p hS.le
    change Q=_ at h
    dsimp only [K] at H₁
    rw [h] at H₁ H₃
    linarith only [H₁,H₃]

end LonelyRunner
