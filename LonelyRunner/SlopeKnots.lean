module

public import LonelyRunner.DiscreteAveraging

@[expose] public section

open Set

namespace LonelyRunner

variable {ι : Type*}

/-- Between successive upper-radius integer crossings the slope can only decrease.
It suffices to check a finite list of knots in any specified interval. -/
theorem monotone_bound_of_knots (I : Finset ι) (w A B : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hA : ∀ i ∈ I, 0 < A i) (hAB : ∀ i ∈ I, A i ≤ B i)
    {lo hi : ℝ} (hlo : 0 ≤ lo) (F : ℝ → ℝ) (hF : Monotone F)
    (hstart : mixtureSlope I w A B lo ≤ F lo)
    (hk : ∀ i ∈ I, ∀ k : ℕ, (k:ℝ)/B i ∈ Icc lo hi →
      mixtureSlope I w A B (k/B i) ≤ F (k/B i))
    {t : ℝ} (ht : t ∈ Icc lo hi) : mixtureSlope I w A B t ≤ F t := by
  classical
  let root (i : ι) : ℝ := (⌊B i*t⌋₊ : ℝ)/B i
  let K := insert lo (I.image root)
  have hK : K.Nonempty := Finset.insert_nonempty _ _
  let y := K.max' hK
  have hy : y ∈ K := K.max'_mem hK
  have hB (i : ι) (hi : i ∈ I) : 0 < B i := (hA i hi).trans_le (hAB i hi)
  have hyt : y ≤ t := by
    rcases Finset.mem_insert.mp hy with h | h
    · simpa [h] using ht.1
    · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
      rw [← he]; exact (div_le_iff₀ (hB i hi)).mpr ((Nat.floor_le (mul_nonneg (hB _ hi).le (hlo.trans ht.1))).trans_eq (mul_comm _ _))
  have hloy : lo ≤ y := K.le_max' _ (Finset.mem_insert_self _ _)
  have hsy : mixtureSlope I w A B y ≤ F y := by
    rcases Finset.mem_insert.mp hy with h | h
    · simpa [h] using hstart
    · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
      rw [← he] at hloy hyt ⊢
      exact hk i hi _ ⟨hloy,hyt.trans ht.2⟩
  refine le_trans ?_ (hsy.trans (hF hyt))
  unfold mixtureSlope
  apply Finset.sum_le_sum
  intro i hi
  have hr : root i ≤ y := K.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem root hi))
  have hlow := (div_le_iff₀ (hB _ hi)).mp hr
  have hnat : ((⌊B i*t⌋₊ : ℕ) : ℤ) = ⌊B i*t⌋ := Int.natCast_floor_eq_floor (mul_nonneg (hB _ hi).le (hlo.trans ht.1))
  have hfloor : ⌊B i*y⌋ = ⌊B i*t⌋ := by
    apply le_antisymm (Int.floor_mono (mul_le_mul_of_nonneg_left hyt (hB _ hi).le))
    rw [← hnat, Int.le_floor, Int.cast_natCast]; exact hlow.trans_eq (mul_comm _ _)
  have hal : (⌊A i*y⌋ : ℝ) ≤ ⌊A i*t⌋ := Int.cast_le.mpr (Int.floor_mono (mul_le_mul_of_nonneg_left hyt (hA i hi).le))
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw i hi) (hA i hi).le)
  simp only [Int.fract, hfloor]
  nlinarith [mul_nonneg (sub_nonneg.mpr (hAB i hi)) (sub_nonneg.mpr hyt)]

/-- The proportional slope bound for the sparse and dense mixtures. -/
theorem slope_bound_of_knots (I : Finset ι) (w A B : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hA : ∀ i ∈ I, 0 < A i) (hAB : ∀ i ∈ I, A i ≤ B i)
    {lo hi c : ℝ} (hlo : 0 ≤ lo) (hc : 0 ≤ c)
    (hstart : mixtureSlope I w A B lo ≤ c*lo)
    (hk : ∀ i ∈ I, ∀ k : ℕ, (k:ℝ)/B i ∈ Icc lo hi →
      mixtureSlope I w A B (k/B i) ≤ c*(k/B i))
    {t : ℝ} (ht : t ∈ Icc lo hi) : mixtureSlope I w A B t ≤ c*t :=
  monotone_bound_of_knots I w A B hw hA hAB hlo (fun t => c*t)
    (fun _ _ h => mul_le_mul_of_nonneg_left h hc) hstart hk ht

/-- Past the finite knot range the bound follows from the unit range of the fractional part. -/
theorem slope_le_total (I : Finset ι) (w A B : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hA : ∀ i ∈ I, 0 ≤ A i) (t : ℝ) :
    mixtureSlope I w A B t ≤ ∑ i ∈ I, w i*A i := by
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_of_le_one_right (mul_nonneg (hw _ hi) (hA _ hi))
  linarith [Int.fract_lt_one (A i*t), Int.fract_nonneg (B i*t)]

end LonelyRunner
