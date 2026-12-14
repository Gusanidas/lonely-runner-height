module

public import LonelyRunner.Multiplicity

@[expose] public section

open MeasureTheory Set

namespace LonelyRunner

/-- Sum of the overlap measures over unordered pairs. -/
noncomputable def pairMass (V : Finset ℕ) (d : ℝ) : ℝ :=
  ∑ v ∈ V, ∑ u ∈ V with u < v, volume.real (badArc v d ∩ badArc u d)

private theorem integral_hitCount_on (V : Finset ℕ) (d : ℝ) (B : Set UnitAddCircle)
    (_hB : MeasurableSet B) :
    ∫ t in B, (hitCount V d t : ℝ) = ∑ u ∈ V, volume.real (B ∩ badArc u d) := by
  classical
  have he (t : UnitAddCircle) : (hitCount V d t : ℝ) =
      ∑ u ∈ V, (badArc u d).indicator (fun _ => (1:ℝ)) t := by
    rw [hitCount, Nat.cast_sum]
    apply Finset.sum_congr rfl; intro u _
    by_cases h : t ∈ badArc u d <;> simp [h]
  simp_rw [he]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro u _; rw [setIntegral_indicator (measurableSet_badArc _ _), setIntegral_const, smul_eq_mul, mul_one]
  · intro u _; exact ((integrable_const _).indicator (measurableSet_badArc u d)).integrableOn

private theorem integral_choose_two (V : Finset ℕ) (d : ℝ) :
    (∫ t, ((hitCount V d t).choose 2 : ℝ)) = pairMass V d := by
  classical
  have hint (W : Finset ℕ) : Integrable fun t => ((hitCount W d t).choose 2 : ℝ) := by
    apply (integrable_const (W.card.choose 2 : ℝ)).mono'
    · exact ((Measurable.of_discrete (f := fun m : ℕ => (m.choose 2 : ℝ))).comp
        (measurable_hitCount W d)).aestronglyMeasurable
    · apply Filter.Eventually.of_forall; intro t; rw [Real.norm_natCast]
      exact_mod_cast Nat.choose_le_choose 2 (hitCount_le_card W d t)
  induction V using Finset.induction_on_max with
  | empty => simp [hitCount, pairMass]
  | insert v V hmax ih =>
    have hv : v ∉ V := fun hv => (hmax v hv).false
    let B := badArc v d
    have hb := measurableSet_badArc v d
    have he (t : UnitAddCircle) : ((hitCount (insert v V) d t).choose 2 : ℝ) =
        ((hitCount V d t).choose 2 : ℝ) + B.indicator (fun t => (hitCount V d t : ℝ)) t := by
      rw [hitCount, Finset.sum_insert hv]
      change (((B.indicator (fun _ => 1) t + hitCount V d t).choose 2 : ℕ) : ℝ) = _
      by_cases h : t ∈ B
      · simp only [indicator_of_mem h]; rw [add_comm 1, Nat.choose_succ_succ]; simp [add_comm]
      · simp [h]
    simp_rw [he]
    have hi : Integrable (fun t => (hitCount V d t : ℝ)) := by simpa using excess_integrable_zero V d
    rw [integral_add (hint V) (hi.indicator hb), integral_indicator hb, ih, integral_hitCount_on V d B hb]
    unfold pairMass
    rw [Finset.sum_insert hv]
    have hfilter : (insert v V).filter (· < v) = V := by ext u; simp; grind
    rw [hfilter, add_comm]
    congr 1
    apply Finset.sum_congr rfl; intro u hu
    simp [Finset.filter_insert, not_lt_of_ge (hmax u hu).le]

private theorem sum_excess (m n : ℕ) (h : m ≤ n) :
    ∑ k ∈ Finset.range n, (m-(k+1)) = m.choose 2 := by
  have he (l : ℕ) : ∑ k ∈ Finset.range l, (l-(k+1)) = l.choose 2 := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Finset.sum_range_succ', Nat.choose_succ_succ]
      simp only [Nat.succ_sub_succ, Nat.sub_zero, Nat.choose_one_right, ih]; exact add_comm _ _
  rw [← he]
  symm
  apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono h)
  · intro k hk; simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hk; omega
  · intro _ _; rfl

private theorem pairMass_excess (V : Finset ℕ) (d : ℝ) :
    pairMass V d = excessMass V d 1 + ∑ k ∈ Finset.range V.card, excessMass V d (k+2) := by
  have he (t : UnitAddCircle) : ((hitCount V d t).choose 2 : ℝ) =
      ((hitCount V d t-1 : ℕ) : ℝ) + ∑ k ∈ Finset.range V.card, ((hitCount V d t-(k+2) : ℕ) : ℝ) := by
    have h := sum_excess (hitCount V d t) (V.card+1) ((hitCount_le_card V d t).trans (Nat.le_succ _))
    rw [Finset.sum_range_succ'] at h
    simp only [zero_add] at h
    rw [add_comm] at h
    exact_mod_cast h.symm
  rw [← integral_choose_two]
  simp_rw [he]
  rw [integral_add (integrable_excess _ _ _) (integrable_finsetSum _ (fun _ _ => integrable_excess _ _ _)),
    integral_finsetSum _ (fun _ _ => integrable_excess _ _ _)]
  rfl

private theorem excessMass_one (V : Finset ℕ) (hpos : ∀ v ∈ V, 0 < v) {d : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ 1/2) :
    excessMass V d 1 = 2*d*V.card - 1 + volume.real (uncovered V d) := by
  classical
  have hzero (t : UnitAddCircle) : hitCount V d t = 0 ↔ t ∈ safeCircle V d := by
    simp only [hitCount, Finset.sum_eq_zero_iff, safeCircle, mem_ofPred_eq]
    apply forall₂_congr; intro v _
    by_cases h : t ∈ badArc v d
    · simp [h, not_lt_of_ge (show ‖v • t‖ ≤ d from h)]
    · simp [h, lt_of_not_ge (show ¬‖v • t‖ ≤ d from h)]
  let U := safeCircle V d
  have hm := measurableSet_safeCircle V d
  have he (t : UnitAddCircle) : ((hitCount V d t-1 : ℕ) : ℝ) =
      (hitCount V d t : ℝ) - 1 + U.indicator (fun _ => (1:ℝ)) t := by
    by_cases h : hitCount V d t = 0
    · rw [indicator_of_mem (show t ∈ U from (hzero t).mp h), h]; norm_num
    · simp only [indicator_of_notMem (mt (hzero t).mpr h : t ∉ U), add_zero]
      rw [Nat.cast_sub (by omega : 1 ≤ hitCount V d t)]; norm_num
  have hi := excess_integrable_zero V d
  have hcount := integral_hitCount_on V d univ MeasurableSet.univ
  simp only [setIntegral_univ, univ_inter] at hcount
  have hsum : (∑ u ∈ V, volume.real (badArc u d)) = V.card * (2*d) := by
    have h (u : ℕ) (hu : u ∈ V) : volume.real (badArc u d) = 2*d := by
      rw [Measure.real, volume_badArc (hpos u hu), min_eq_right (by linarith), ENNReal.toReal_ofReal (by linarith)]
    rw [Finset.sum_congr rfl h]; simp
  unfold excessMass
  simp_rw [he]
  have hiSub : Integrable (fun t => (hitCount V d t : ℝ) - 1) := hi.sub (integrable_const (1:ℝ))
  rw [integral_add hiSub ((integrable_const (1:ℝ)).indicator (show MeasurableSet U from hm)),
    integral_sub hi (integrable_const (1:ℝ)), integral_const, integral_indicator (show MeasurableSet U from hm), setIntegral_const, hcount, hsum]
  simp [U, Measure.real, volume_uncovered, mul_comm]

/-- R3's two-radius inequality, using the full unordered overlap sum. The part
from common centers is linear in the radius, so it cancels in the difference. -/
theorem two_radius_bound (V : Finset ℕ) (hpos : ∀ v ∈ V, 0 < v) {d s : ℝ}
    (hd : 0 ≤ d) (hs : 1 ≤ s) (hsd : s*d ≤ 1/2) :
    1 - 1/s - (pairMass V (s*d)/s - pairMass V d) ≤ volume.real (uncovered V d) := by
  have hs' : 0 < s := by linarith
  have hd' := (le_mul_of_one_le_left hd hs).trans hsd
  have H := Finset.sum_le_sum (s := Finset.range V.card)
    (fun k _ => excessMass_dilation V hpos (k+2) hd hs hsd)
  rw [← Finset.mul_sum, eq_sub_of_add_eq' (pairMass_excess V d).symm,
    eq_sub_of_add_eq' (pairMass_excess V (s*d)).symm,
    excessMass_one V hpos hd hd', excessMass_one V hpos (mul_nonneg hs'.le hd) hsd] at H
  have hz := measureReal_nonneg (μ := (volume : Measure ℝ)) (s := uncovered V (s*d))
  apply (mul_le_mul_iff_right₀ hs').mp
  field_simp
  nlinarith only [H,hz]

end LonelyRunner
