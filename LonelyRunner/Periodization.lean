module

public import LonelyRunner.Dilation
public import LonelyRunner.Bounds

@[expose] public section

open MeasureTheory Set

namespace LonelyRunner

private def badTimes (V : Finset ℕ) (d : ℝ) : Set ℝ :=
  {t | ∃ v ∈ V, distZ (v * t) ≤ d}

private theorem measurable_badTimes (V : Finset ℕ) (d : ℝ) : MeasurableSet (badTimes V d) := by
  have he : badTimes V d = ⋃ v ∈ V, {t : ℝ | distZ (v * t) ≤ d} := by
    ext t; simp [badTimes]
  rw [he]
  exact MeasurableSet.iUnion fun v => MeasurableSet.iUnion fun _ =>
    (isClosed_le (continuous_distZ.comp (continuous_const.mul continuous_id)) continuous_const).measurableSet

private noncomputable def badMass (V : Finset ℕ) (d m : ℝ) : ℝ :=
  volume.real (Ioc 0 m ∩ badTimes V d)

private theorem badMass_nat (V : Finset ℕ) (d : ℝ) (m : ℕ) :
    badMass V d m = m * badMass V d 1 := by
  classical
  let B := badTimes V d
  let f : ℝ → ℝ := B.indicator (fun _ => 1)
  have he (t : ℝ) : t+1 ∈ B ↔ t ∈ B := by
    have H (v : ℕ) : distZ (v*(t+1)) = distZ (v*t) := by simp [distZ, mul_add, round_add_natCast]
    simp only [B, badTimes, mem_ofPred_eq, H]
  have hp : Function.Periodic f 1 := by
    intro t; by_cases h : t ∈ B
    · simp [f, h, (he t).mpr h]
    · simp [f, h, mt (he t).mp h]
  have hi (a b : ℝ) : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff]
    exact (integrableOn_const (measure_Ioc_lt_top (μ := volume)).ne).indicator (measurable_badTimes V d)
  have eq := hp.intervalIntegral_add_zsmul_eq (m : ℤ) 0 hi
  simp only [zsmul_eq_mul, Int.cast_natCast, mul_one, zero_add] at eq
  simpa only [badMass, intervalIntegral.integral_of_le (Nat.cast_nonneg m),
    intervalIntegral.integral_of_le zero_le_one, f, B, setIntegral_indicator (measurable_badTimes V d),
    setIntegral_const, smul_eq_mul, mul_one] using eq

private noncomputable def windows (V : Finset ℕ) (d : ℝ) (m : ℕ) : Finset (ℝ × ℝ) :=
  V.biUnion fun v => (Finset.range (v*m+1)).image fun (k : ℕ) =>
    ((k:ℝ)/v - d/v, (k:ℝ)/v + d/v)

private theorem mem_stretch_window {v : ℕ} (hv : 0 < v) (k : ℕ) (s d t : ℝ) :
    t ∈ stretch s ((k:ℝ)/v-d/v,(k:ℝ)/v+d/v) ↔ |(v:ℝ)*t-k| ≤ s*d := by
  have hp : (0:ℝ) < v := by exact_mod_cast hv
  simp only [stretch, mem_Icc, abs_le]
  rw [show (k:ℝ)/v-d/v-(s-1)*((k/v+d/v)-(k/v-d/v))/2 = (k-s*d)/v by ring,
      show (k:ℝ)/v+d/v+(s-1)*((k/v+d/v)-(k/v-d/v))/2 = (k+s*d)/v by ring,
      div_le_iff₀ hp, le_div_iff₀ hp]
  constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith

private theorem round_mono_real : Monotone (round : ℝ → ℤ) := by
  intro x y h; rw [round_eq, round_eq]; exact Int.floor_mono (by linarith)

private theorem bad_subset_cover (V : Finset ℕ) (hpos : ∀ v ∈ V, 0 < v) (d s : ℝ) (m : ℕ) :
    Ioc 0 (m : ℝ) ∩ badTimes V (s*d) ⊆ intervalCover (windows V d m) s := by
  intro t ht
  obtain ⟨v,hv,hbad⟩ := ht.2
  let k := round ((v:ℝ)*t)
  have h0 : 0 ≤ k := by simpa [k] using round_mono_real (show 0 ≤ (v:ℝ)*t by exact mul_nonneg (Nat.cast_nonneg _) ht.1.1.le)
  have hm : k ≤ (v*m : ℕ) := by
    simpa only [k, round_natCast] using round_mono_real (show (v:ℝ)*t ≤ ((v*m : ℕ):ℝ) by
      rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left ht.1.2 (Nat.cast_nonneg _))
  have hkbound : k.toNat ≤ v*m := (Int.toNat_le.mpr hm)
  apply mem_iUnion₂.mpr ⟨_, Finset.mem_biUnion.mpr ⟨v,hv, Finset.mem_image.mpr
    ⟨k.toNat, Finset.mem_range.mpr (by omega),rfl⟩⟩,?_⟩
  apply (mem_stretch_window (hpos v hv) _ _ _ _).mpr
  have hcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
  rw [hcast]; exact hbad

private theorem cover_subset (V : Finset ℕ) (hpos : ∀ v ∈ V, 0 < v) {d : ℝ}
    (hd : d ≤ 1) (m : ℕ) : intervalCover (windows V d m) 1 ⊆
      (Icc (-1:ℝ) 0 ∪ (Ioc 0 m ∩ badTimes V d)) ∪ Icc (m : ℝ) (m+1) := by
  intro t ht
  obtain ⟨I,hI,hi⟩ := mem_iUnion₂.mp ht
  obtain ⟨v,hv,hI⟩ := Finset.mem_biUnion.mp hI
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hI
  have hkv : k ≤ v*m := by simpa using Finset.mem_range.mp hk
  have hv1 : (1:ℝ) ≤ v := by exact_mod_cast hpos v hv
  have hbad := (mem_stretch_window (hpos v hv) k 1 d t).mp hi
  rw [one_mul, abs_le] at hbad
  have hreal : (k:ℝ) ≤ (v:ℝ)*m := by exact_mod_cast hkv
  rcases le_or_gt t 0 with ht0 | ht0
  · left; left; exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr hv1) (neg_nonneg.mpr ht0), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)], ht0⟩
  · rcases le_or_gt t m with hm | hm
    · left; right; refine ⟨⟨ht0,hm⟩,v,hv,?_⟩
      exact (round_le ((v:ℝ)*t) (k:ℤ)).trans (by simpa using abs_le.mpr hbad)
    · right; exact ⟨hm.le, by nlinarith [mul_nonneg (sub_nonneg.mpr hv1) (sub_nonneg.mpr hm.le)]⟩

private theorem real_cover_bound (V : Finset ℕ) (hpos : ∀ v ∈ V, 0 < v) {d s : ℝ}
    (hd : d ≤ 1) (hs : 1 ≤ s) (m : ℕ) :
    badMass V (s*d) m ≤ s*(badMass V d m + 2) := by
  let F := windows V d m
  have hc (r : ℝ) : IsCompact (intervalCover F r) := F.isCompact_biUnion (fun _ _ => isCompact_Icc)
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((hc 1).measure_lt_top.ne))
    (volume_intervalCover_stretch s hs F)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith : 0 ≤ s)] at he
  let A := Ioc 0 (m : ℝ) ∩ badTimes V d
  let B := Icc (-1:ℝ) 0
  let C := Icc (m : ℝ) (m+1)
  have hA : volume A ≠ ⊤ := measure_ne_top_of_subset inter_subset_left (measure_Ioc_lt_top.ne)
  have hB : volume B ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  have hC : volume C ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  have hsum : volume ((B ∪ A) ∪ C) ≠ ⊤ :=
    (measure_union_lt_top (measure_union_lt_top hB.lt_top hA.lt_top) hC.lt_top).ne
  have hlo := measureReal_mono (μ := (volume : Measure ℝ)) (bad_subset_cover V hpos d s m)
    ((hc s).measure_lt_top.ne)
  have hup := measureReal_mono (μ := (volume : Measure ℝ)) (cover_subset V hpos hd m) hsum
  change volume.real (intervalCover F 1) ≤ volume.real ((B ∪ A) ∪ C) at hup
  have hends : volume.real B = 1 ∧ volume.real C = 1 := by
    simp [B,C,Real.volume_real_Icc]
  have hmid : volume.real (intervalCover F 1) ≤ badMass V d m + 2 := by
    change _ ≤ volume.real A + 2
    linarith [measureReal_union_le (μ := (volume : Measure ℝ)) B A,
      measureReal_union_le (μ := (volume : Measure ℝ)) (B ∪ A) C, hends.1, hends.2]
  exact hlo.trans (he.trans (mul_le_mul_of_nonneg_left hmid (by linarith)))

private theorem badMass_dilation (V : Finset ℕ) (hpos : ∀ v ∈ V, 0 < v) {d s : ℝ}
    (hd : d ≤ 1) (hs : 1 ≤ s) : badMass V (s*d) 1 ≤ s * badMass V d 1 := by
  by_contra! h
  have hdiff := sub_pos.mpr h
  obtain ⟨m,hm⟩ := exists_nat_gt (2*s/(badMass V (s*d) 1 - s*badMass V d 1))
  have hgt := (div_lt_iff₀ hdiff).mp hm
  have hf := real_cover_bound V hpos hd hs m
  rw [badMass_nat, badMass_nat] at hf
  nlinarith only [hgt,hf]

private theorem badMass_eq (V : Finset ℕ) (d : ℝ) :
    badMass V d 1 = 1 - (volume (uncovered V d)).toReal := by
  let I := Icc (0:ℝ) 1
  let B := I ∩ badTimes V d
  have hgood : uncovered V d = I \ B := by ext t; simp [uncovered, I, B, badTimes]
  have heq : volume (Ioc (0:ℝ) 1 ∩ badTimes V d) = volume B :=
    measure_congr (Ioc_ae_eq_Icc.inter (show badTimes V d =ᵐ[volume] badTimes V d by rfl))
  rw [hgood]
  change _ = 1 - volume.real (I \ B)
  rw [measureReal_sdiff (show B ⊆ I from inter_subset_left) (measurableSet_Icc.inter (measurable_badTimes V d))
    isCompact_Icc.measure_lt_top.ne]
  have hi : volume.real I = 1 := by norm_num [I, Real.volume_real_Icc]
  rw [hi]; simp [badMass, Measure.real, heq]

/-- Dilation of the covered part of one period, R3 (1), second inequality. -/
theorem covered_dilation (V : Finset ℕ) (hpos : ∀ v ∈ V, 0 < v) {d s : ℝ}
    (hd : d ≤ 1) (hs : 1 ≤ s) :
    1 - (volume (uncovered V (s*d))).toReal ≤ s*(1 - (volume (uncovered V d)).toReal) := by
  simpa only [badMass_eq] using badMass_dilation V hpos hd hs

/-- R3's exact conversion from a baseline measure bound to the larger loneliness radius. -/
theorem gap_of_uncovered_measure {V : Finset ℕ} (hV : 2 ≤ V.card)
    (hpos : ∀ v ∈ V, 0 < v) {J : ℝ} (hJ : 1 < J)
    (hm : 1 / J < (volume (uncovered V (1/(2*V.card)))).toReal) :
    ∃ t : ℝ, ∀ v ∈ V, (1+1/(J-1))/(2*V.card) < distZ (v*t) := by
  have hn : (2:ℝ) ≤ V.card := by exact_mod_cast hV
  let d : ℝ := 1/(2*V.card)
  let s : ℝ := 1+1/(J-1)
  have hd : d ≤ 1 := by dsimp [d]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  have hs : 1 ≤ s := by dsimp [s]; linarith [one_div_pos.mpr (sub_pos.mpr hJ)]
  have he := covered_dilation V hpos hd hs
  have hlt : s*(1-(volume (uncovered V d)).toReal) < 1 := by
    calc
      _ < s*(1-1/J) := mul_lt_mul_of_pos_left (sub_lt_sub_left hm _) (by linarith)
      _ = 1 := by dsimp [s]; field_simp [show J-1 ≠ 0 by linarith, show J ≠ 0 by linarith]; ring
  have hv := exists_time_of_positive_volume (show 0 < (volume (uncovered V (s*d))).toReal by linarith)
  simpa only [s, d, mul_one_div] using hv

end LonelyRunner
