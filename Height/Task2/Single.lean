module

public import Height.Task2.Smooth

/-!
The two windows may use different degrees. The separation hypothesis makes
their joint smoothed density one. An enlarged arc then bounds the mass of the
extra blocker against the first window.
-/

@[expose] public section
noncomputable section
namespace Height.Work2
open MeasureTheory Finset Real
open scoped ComplexConjugate
local notation "𝕋" => UnitAddCircle

variable {d m n v H D : ℕ} {b : Vec d} {R : Fin m → Row d}

def Separated (b : Vec d) (v D L : ℕ) :=
  ∀ (a : ℕ) (c : Vec d), 1 ≤ a → a ≤ L → size c ≤ D → (a:ℤ) * v ≠ dot c b

lemma signed_sep {L : ℕ} (hs : Separated b v D L) {a : Vec d} (ha : size a ≤ D)
    {k : ℤ} (hk : k ≠ 0) (hl : k.natAbs ≤ L) : dot a b ≠ -k * v := by
  intro h
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · apply hs k.natAbs a (by omega) hl ha
    rw [Int.natCast_natAbs, abs_of_neg hneg, h]
  · have he : size (-a) = size a := by simp [size]
    apply hs k.natAbs (-a) (by omega) hl (he.le.trans ha)
    have hh : dot (-a) b = -dot a b := by simp [dot, Finset.sum_neg_distrib]
    rw [Int.natCast_natAbs, abs_of_pos hpos, hh, h]
    ring

lemma mixed {L : ℕ} (hf : FreeTo b D) (hs : Separated b v D L) (x : Torus d) (y : 𝕋) :
    (∫ t, box d D (x - orbit b t) * ker L (y - v • t)) = 1 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have h {v : ℕ} (t : 𝕋) (k : ℤ) : fourier k (y - v • t) =
      fourier k y * fourier (-k * v) t := by
    simp only [fourier_apply, sub_eq_add_neg, smul_add, AddCircle.toCircle_add, Circle.coe_mul,
      smul_neg, mul_smul, neg_smul, natCast_zsmul]
  simp_rw [Complex.ofReal_mul, ker_expand, h, Finset.mul_sum]
  rw [integral_finsetSum _ (fun _ _ => cint (by fun_prop))]
  have he : (∑ p : Pair L, coeff p * fourier (freq p) y * if freq p = 0 then (1:ℂ) else 0) = 1 := by
    have hm : (∫ z : 𝕋, (ker L (y - z) : ℂ)) = 1 := by
      rw [integral_complex_ofReal, integral_sub_left_eq_self (ker L), ker_mass, Complex.ofReal_one]
    have h' (z : 𝕋) (k : ℤ) : fourier k (y - z) = fourier k y * fourier (-k) z := by
      simpa only [one_smul, Nat.cast_one, mul_one] using h z k (v := 1)
    simp_rw [ker_expand, h', ← mul_assoc] at hm
    rw [integral_finsetSum _ (fun _ _ => cint (by fun_prop))] at hm
    simpa only [integral_const_mul, orth, neg_eq_zero] using hm
  rw [Complex.ofReal_one]
  refine Eq.trans ?_ he
  apply sum_congr rfl
  intro p _
  simp_rw [← mul_assoc (coeff p), mul_left_comm (Complex.ofReal _) (coeff p * _),
    integral_const_mul]
  by_cases hk : freq p = 0
  · simp only [hk, neg_zero, zero_mul, fourier_zero, mul_one, integral_complex_ofReal, ite_true]
    rw [show (∫ t, box d D (x - orbit b t)) = 1 from density_one hf x]
    simp
  · rw [weighted, sum_eq_zero, ite_eq_right hk, mul_zero]
    intro q _
    rw [ite_eq_right (signed_sep hs (vec_le q) hk (freq_le p)), mul_zero]

lemma arc_cover {L : ℕ} {r δ : ℝ} (hp : 0 < δ) (hL : 1 ≤ δ^2 * (L + 2 : ℝ))
    {w : 𝕋} (hw : ‖w‖ ≤ r) :
    1 ≤ (∫ y in Metric.closedBall (0 : 𝕋) (r + δ), ker L (y - w)) + δ := by
  let S := Metric.closedBall (0 : 𝕋) (r + δ)
  let f (y : 𝕋) := ker L (y - w)
  have hm : MeasurableSet S := measurableSet_closedBall
  have hi : Integrable f := cint (by unfold f; fun_prop)
  have hj : Integrable (fun y => δ⁻¹ * (‖y - w‖ * f y)) := cint (by unfold f; fun_prop)
  have hb : (∫ y, f y) ≤ ∫ y, (S.indicator f y + δ⁻¹ * (‖y - w‖ * f y)) := by
    refine integral_mono hi ((hi.indicator hm).add hj) fun y => ?_
    have hy : 0 ≤ f y := ker_pos _ _
    by_cases h : y ∈ S
    · rw [Set.indicator_of_mem h]; exact le_add_of_nonneg_right (by positivity)
    rw [Set.indicator_of_notMem h, zero_add, ← mul_assoc]
    apply le_mul_of_one_le_left hy
    rw [one_le_inv_mul₀ hp]
    simp only [S, Metric.mem_closedBall, dist_zero_right, not_le] at h
    linarith [norm_sub_norm_le y w]
  rw [integral_add (hi.indicator hm) hj, integral_indicator hm, integral_const_mul] at hb
  unfold f at hb
  rw [integral_sub_right_eq_self (ker L), ker_mass,
    integral_sub_right_eq_self (fun y : 𝕋 => ‖y‖ * ker L y)] at hb
  apply hb.trans
  apply add_le_add_right
  rw [inv_mul_le_iff₀ hp]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < L + 2 by positivity)
  linarith [ker_mean L]

def blocker (v : ℕ) (r : ℝ) := {t : 𝕋 | ‖v • t‖ ≤ r}
lemma blocker_meas (v : ℕ) (r : ℝ) : MeasurableSet (blocker v r) :=
  measurableSet_le (by fun_prop) measurable_const

lemma arc_density {L : ℕ} (hf : FreeTo b D) (hs : Separated b v D L) (x : Torus d)
    {r δ : ℝ} (hr : 0 ≤ r) (hp : 0 < δ) (hL : 1 ≤ δ^2 * (L + 2 : ℝ)) :
    (∫ t in blocker v r, box d D (x - orbit b t)) ≤ 2 * r + 3 * δ := by
  let f (t : 𝕋) := box d D (x - orbit b t)
  let S := Metric.closedBall (0 : 𝕋) (r + δ)
  let g (t y : 𝕋) := f t * ker L (y - v • t)
  have hg : Integrable (Function.uncurry g) (volume.prod (volume.restrict S)) :=
    Continuous.integrable_of_hasCompactSupport (by unfold Function.uncurry g f; fun_prop)
      (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun t => ∫ y in S, g t y) := hg.integral_prod_left
  have hi : Integrable f := cint (by unfold f; fun_prop)
  rw [← integral_indicator (blocker_meas v r)]
  calc
    _ ≤ ∫ t, ((∫ y in S, g t y) + f t * δ) := by
      apply integral_mono (hi.indicator (blocker_meas v r)) (hj.add (hi.mul_const δ))
      intro t
      have ht : 0 ≤ f t := box_pos _ _
      by_cases h : t ∈ blocker v r
      · rw [Set.indicator_of_mem h]
        change f t ≤ (∫ y in S, f t * ker L (y - v • t)) + f t * δ
        rw [integral_const_mul, ← mul_add]
        exact le_mul_of_one_le_right ht (arc_cover hp hL h)
      · rw [Set.indicator_of_notMem h]
        exact add_nonneg (integral_nonneg fun _ => mul_nonneg ht (ker_pos _ _)) (by positivity)
    _ ≤ _ := by
      rw [integral_add hj (hi.mul_const _), integral_mul_const,
        integral_integral_swap hg, show (∫ t, f t) = 1 from density_one hf x]
      have hm (y : 𝕋) : (∫ t, g t y) = 1 := mixed hf hs x y
      simp_rw [hm]
      rw [setIntegral_const, smul_eq_mul]
      have he : volume.real S ≤ 2 * (r + δ) := ball_bound _ (by positivity)
      linarith

lemma single_bound {μ r : ℝ} (hd : 1 ≤ d) (hμ : 0 < μ) (hu : μ ≤ 1)
    (hr : 0 ≤ r) (hr' : 2 * r ≤ 1) (hq : ∀ j, (R j).q = 1)
    (hD : cutoff R μ ≤ D) (hf : FreeTo b D) {L : ℕ}
    (hs : Separated b v D L) (hL : 1 ≤ (μ/2)^2 * (L + 2 : ℝ)) :
    volume.real (actualSet b 1 R ∩ blocker v r) ≤
      2 * r * volume.real (actualSet b 1 R) + 3 * μ := by
  have hf' : FreeTo b (cutoff R μ) := fun a ha => hf a (ha.trans hD)
  have hq' : ∀ j, (R j).q ∣ 1 := fun j => by rw [hq j]
  have h₁ := smooth_error hd one_pos hq' hμ hu (D := D) (by simpa) hf' (blocker_meas v r)
  have h₂ := basic_error hd one_pos hq' hμ hu (D := D) (by simpa) hf'
  simp only [density_one hf, setIntegral_const, smul_eq_mul, mul_one] at h₂
  have h₃ : (∫ x in formalSet 1 R, ∫ t in blocker v r, box d D (x - orbit b t)) ≤
      ∫ _x in formalSet 1 R, (2 * r + 3 * (μ/2)) :=
    integral_mono (limited_integrable b D _).restrict (integrable_const _)
      (fun x => arc_density hf hs x hr (half_pos hμ) hL)
  rw [setIntegral_const, smul_eq_mul] at h₃
  have ht : volume.real (formalSet 1 R) ≤ 1 := measureReal_le_one
  linarith only [(abs_le.mp h₁).2, h₃, mul_le_mul_of_nonneg_left (abs_le.mp h₂).1 hr,
    mul_le_mul_of_nonneg_left ht hμ.le, mul_le_mul_of_nonneg_right hr' hμ.le, hμ]

theorem single : SingleGoal := by
  intro d m n H b R v hd hn _hv hq hc hf hs
  have hn' : 4 ≤ n := by nlinarith
  have hn₁ : (4:ℝ) ≤ n := by exact_mod_cast hn'
  have hp : (0:ℝ) < n := by linarith
  have hD : cutoff R (1 / (n:ℝ)^12) ≤ H * n^25 := by
    apply Nat.ceil_le.mpr
    push_cast
    have he : 1000 * (d:ℝ)^2 ≤ n := by exact_mod_cast (show 1000*d^2 ≤ n by omega)
    have hc' : (cost R : ℝ) ≤ H := by exact_mod_cast hc
    field_simp
    calc
      _ ≤ (n:ℝ) * H := mul_le_mul he hc' (by positivity) hp.le
      _ = _ := by ring
  have hL : 1 ≤ (1 / (n:ℝ)^12 / 2)^2 * ((↑(n^25) : ℝ) + 2) := by
    push_cast
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hn₁ (show 0 ≤ (n:ℝ)^24 by positivity)]
  have hu : 1 / (n:ℝ)^12 ≤ 1 :=
    one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) (one_le_pow₀ (by linarith)) |>.trans (by norm_num)
  have hr : 2 * (1 / ((n:ℝ)+1)) ≤ 1 := by field_simp; linarith
  simpa only [blocker, ← mul_div_assoc, mul_one] using
    single_bound hd (by positivity) hu (by positivity) hr hq hD hf (v := v) hs hL

end Height.Work2
