module

public import LonelyRunner.Multiplicity
public import LonelyRunner.Sawtooth
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.Interval

@[expose] public section

open MeasureTheory Set

namespace LonelyRunner

private theorem cell_lattice_iff (a b j : ℕ) (hb : 0 < b) (z d : ℝ) :
    ((((j:ℝ)+z)/b : ℝ) : UnitAddCircle) ∈ badArc a d ↔
      ∃ k : ℤ, |(k:ℝ)+a*z| ≤ b*d ∧ (k : ZMod b) = (a : ZMod b)*j := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  let t := (a:ℝ)*((j+z)/b)
  change ‖a • _‖ ≤ d ↔ _
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, ← distZ_eq_norm]
  change distZ t ≤ d ↔ _
  have he (m : ℤ) : (b:ℝ)*(t-m) = (a*j-(b:ℝ)*m)+a*z := by dsimp [t]; field_simp; ring
  constructor
  · intro h
    refine ⟨(a:ℤ)*j-(b:ℤ)*round t, ?_, ?_⟩
    · push_cast; rw [← he, abs_mul, abs_of_pos hb']; exact mul_le_mul_of_nonneg_left h hb'.le
    · simp
  · rintro ⟨k,hk,hcon⟩
    have hc : ((k : ℤ) : ZMod b) = (((a:ℤ)*j : ℤ) : ZMod b) := by simpa using hcon
    obtain ⟨m,hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ b).mp hc
    have he' : (a:ℝ)*j-(k:ℝ) = b*m := by exact_mod_cast hm
    apply le_trans (round_le t m)
    apply (mul_le_mul_iff_right₀ hb').mp
    rwa [← abs_of_pos hb', ← abs_mul, he, show (a:ℝ)*j-b*m=k by linarith, abs_of_pos hb']

private theorem cell_hit_sum {a b : ℕ} (hab : a ≤ b) (hb : 0 < b) (hc : a.Coprime b)
    {d z : ℝ} (hd' : d < 1/2) (hz : z ∈ Icc (-d) d) :
    ∑ j ∈ Finset.range b, (badArc a d).indicator (fun _ => (1:ℝ))
      ((((j:ℝ)+z)/b : ℝ) : UnitAddCircle) =
      (⌊(b:ℝ)*d-a*z⌋ : ℝ) + (⌊(b:ℝ)*d+a*z⌋ : ℝ) + 1 := by
  classical
  have : NeZero b := ⟨hb.ne'⟩
  let H := Finset.Icc (-⌊(b:ℝ)*d+a*z⌋) ⌊(b:ℝ)*d-a*z⌋
  let K := (Finset.range b).filter fun (j : ℕ) => ((((j:ℝ)+z)/b : ℝ) : UnitAddCircle) ∈ badArc a d
  have hH (k : ℤ) : k ∈ H ↔ |(k:ℝ)+a*z| ≤ b*d := by
    change k ∈ Finset.Icc _ _ ↔ _
    rw [Finset.mem_Icc, neg_le, Int.le_floor, Int.le_floor, Int.cast_neg, abs_le]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime a b).mpr hc
  let index (k : ℤ) := ((↑u⁻¹ : ZMod b) * (k : ZMod b)).val
  have hindex (k : ℤ) : (a : ZMod b) * (index k : ZMod b) = k := by
    dsimp [index]; rw [← hu, ZMod.natCast_zmod_val, ← mul_assoc, Units.mul_inv, one_mul]
  have hcard : H.card = K.card := by
    apply Finset.card_bij (fun k _ => index k)
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _),
        (cell_lattice_iff _ _ _ hb _ _).mpr ⟨k,(hH k).mp hk,(hindex k).symm⟩⟩
    · intro k hk l hl h
      have he : (k : ZMod b) = (l : ZMod b) := by rw [← hindex k, ← hindex l, h]
      have hdiv := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ b).mp he
      have hkn := abs_le.mp ((hH k).mp hk)
      have hln := abs_le.mp ((hH l).mp hl)
      have hb' : (0:ℝ) < b := by exact_mod_cast hb
      have hw : 2*((b:ℝ)*d) < b := by nlinarith [mul_pos hb' (sub_pos.mpr hd')]
      have H1 : l-k < (b:ℤ) := by exact_mod_cast (show (l:ℝ)-k < b by linarith [hln.2,hkn.1])
      have H2 : k-l < (b:ℤ) := by exact_mod_cast (show (k:ℝ)-l < b by linarith [hkn.2,hln.1])
      by_cases hkl : k ≤ l
      · have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega : 0 ≤ l-k) H1 hdiv; omega
      · have hdiv' : (b:ℤ) ∣ k-l := by simpa only [neg_sub] using dvd_neg.mpr hdiv
        have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega : 0 ≤ k-l) H2 hdiv'; omega
    · intro j hj
      obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
      obtain ⟨k,hk,he⟩ := (cell_lattice_iff _ _ _ hb _ _).mp hj'
      refine ⟨k, (hH k).mpr hk, ?_⟩
      have h : (index k : ZMod b) = (j : ZMod b) := by
        have he' := (hindex k).trans he
        rw [← hu] at he'; exact u.isUnit.mul_left_cancel he'
      simpa only [ZMod.val_natCast_of_lt (show index k < b from ZMod.val_lt _),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)] using congrArg ZMod.val h
  have hk : (∑ j ∈ Finset.range b, (badArc a d).indicator (fun _ => (1:ℝ))
      ((((j:ℝ)+z)/b : ℝ) : UnitAddCircle)) = K.card := by
    simp only [K, Finset.card_filter, Set.indicator, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hk, ← hcard]
  have ha' : (0:ℝ) ≤ a := by positivity
  have hbd : (a:ℝ)*d ≤ b*d := mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (by linarith [hz.1,hz.2])
  have hsmall : |(a:ℝ)*z| ≤ b*d := by rw [abs_mul, abs_of_nonneg ha']; exact (mul_le_mul_of_nonneg_left (abs_le.mpr hz) ha').trans hbd
  have hl := Int.floor_nonneg.mpr (show 0 ≤ (b:ℝ)*d+a*z by linarith [(abs_le.mp hsmall).1])
  have hr := Int.floor_nonneg.mpr (show 0 ≤ (b:ℝ)*d-a*z by linarith [(abs_le.mp hsmall).2])
  have hcard' := Int.card_Icc_of_le (a := -⌊(b:ℝ)*d+a*z⌋) (b := ⌊(b:ℝ)*d-a*z⌋) (by omega)
  exact_mod_cast (by dsimp [H]; omega : (H.card : ℤ) = ⌊(b:ℝ)*d-a*z⌋+⌊(b:ℝ)*d+a*z⌋+1)

/-- The measure of intersection of two coprime speeds. -/
theorem pair_overlap_coprime {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hc : a.Coprime b)
    {d : ℝ} (hd : 0 ≤ d) (hd' : d < 1/2) :
    volume.real (badArc b d ∩ badArc a d) = 4*d^2 +
      (sawtoothVariance (((b:ℝ)+a)*d) - sawtoothVariance (((b:ℝ)-a)*d)) / (a*b) := by
  have hb := ha.trans_le hab
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  let lf : ℝ → ℝ := fun t => (⌊t⌋ : ℝ)
  have mono : Monotone lf := fun _ _ h => Int.cast_le.mpr (Int.floor_mono h)
  let A := ((b:ℝ)-a)*d
  let B := ((b:ℝ)+a)*d
  have hA : 0 ≤ A := mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hab)) hd
  have hB : 0 ≤ B := mul_nonneg (by positivity) hd
  have H := integral_floor_zero hB
  have he := intervalIntegral.integral_add_adjacent_intervals
    (mono.intervalIntegrable (μ := volume) (a := 0) (b := A)) (mono.intervalIntegrable (b := B))
  have harea : (∫ t in A..B, lf t) =
      (B^2-B+sawtoothVariance B - (A^2-A+sawtoothVariance A))/2 := by
    change (∫ t in (0:ℝ)..A, (⌊t⌋ : ℝ)) + _ = (∫ t in (0:ℝ)..B, (⌊t⌋ : ℝ)) at he
    rw [integral_floor_zero hA, H] at he; linarith
  let f (j : ℕ) (z : ℝ) := (badArc a d).indicator (fun _ => (1:ℝ))
    ((((j:ℝ)+z)/b : ℝ) : UnitAddCircle)
  have hint (j : ℕ) : IntervalIntegrable (f j) volume (-d) d := by
    let C := (fun z : ℝ => ((((j:ℝ)+z)/b : ℝ) : UnitAddCircle)) ⁻¹' badArc a d
    have heq : f j = C.indicator (fun _ => (1:ℝ)) := by
      ext z; by_cases h : (((j+z)/b : ℝ) : UnitAddCircle) ∈ badArc a d <;> simp [f,C,h]
    rw [heq, intervalIntegrable_iff]
    exact (integrableOn_const (measure_Ioc_lt_top (μ := volume)).ne).indicator
      ((measurableSet_badArc a d).preimage (AddCircle.measurable_mk'.comp (by fun_prop)))
  rw [integral_badArc_cells hb hd hd'.le _ (measurableSet_badArc _ _)]
  change (b:ℝ)⁻¹ * (∑ j ∈ Finset.range b, ∫ z in -d..d, f j z) = _
  rw [← intervalIntegral.integral_finsetSum (fun j _ => hint j)]
  have hsum : (∫ z in -d..d, ∑ j ∈ Finset.range b, f j z) =
      ∫ z in -d..d, lf (b*d-a*z) + lf (b*d+a*z) + 1 := by
    apply intervalIntegral.integral_congr
    intro z hz; rw [uIcc_of_le (by linarith)] at hz
    exact cell_hit_sum hab hb hc hd' hz
  rw [hsum]
  have hi : IntervalIntegrable (fun z => lf (b*d+a*z)) volume (-d) d :=
    (mono.comp (show Monotone (fun z : ℝ => b*d+a*z) by intro x y h; dsimp; gcongr)).intervalIntegrable
  have hj : IntervalIntegrable (fun z => lf (b*d-a*z)) volume (-d) d :=
    (mono.comp_antitone (show Antitone (fun z : ℝ => b*d-a*z) by intro x y h; dsimp; gcongr)).intervalIntegrable
  have hplus := intervalIntegral.integral_comp_add_mul (a := -d) (b := d) lf ha'.ne' ((b:ℝ)*d)
  have hneg := intervalIntegral.integral_comp_add_mul (a := -d) (b := d) lf (neg_ne_zero.mpr ha'.ne') ((b:ℝ)*d)
  simp only [neg_mul, ← sub_eq_add_neg, smul_eq_mul] at hneg
  rw [show (b:ℝ)*d+a*(-d) = A by dsimp [A]; ring, show (b:ℝ)*d+a*d = B by dsimp [B]; ring, harea, smul_eq_mul] at hplus
  rw [show (b:ℝ)*d-a*(-d) = B by dsimp [B]; ring, show (b:ℝ)*d-a*d = A by dsimp [A]; ring,
    intervalIntegral.integral_symm A B, harea] at hneg
  have hij : IntervalIntegrable (fun z => lf (b*d-a*z) + lf (b*d+a*z)) volume (-d) d := hj.add hi
  rw [intervalIntegral.integral_add hij intervalIntegrable_const, intervalIntegral.integral_add hj hi,
    hplus, hneg, intervalIntegral.integral_const, smul_eq_mul]
  dsimp [A,B]; field_simp; ring

/-- The common factor of the two speeds disappears by the measure-preserving
integer multiplication map on the circle. -/
theorem pair_overlap {u v : ℕ} (hu : 0 < u) (huv : u ≤ v) {d : ℝ}
    (hd : 0 ≤ d) (hd' : d < 1/2) :
    let a : ℝ := (u / u.gcd v : ℕ)
    let b : ℝ := (v / u.gcd v : ℕ)
    volume.real (badArc v d ∩ badArc u d) = 4*d^2 +
      (sawtoothVariance ((b+a)*d) - sawtoothVariance ((b-a)*d)) / (a*b) := by
  let g := u.gcd v
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hu
  have hm (r : ℕ) (hr : g ∣ r) : badArc r d = (fun t : UnitAddCircle => g • t) ⁻¹' badArc (r/g) d := by
    ext t; simp only [badArc, mem_preimage, mem_ofPred_eq, ← mul_smul, Nat.div_mul_cancel hr]
  have hi : volume (badArc v d ∩ badArc u d) = volume (badArc (v/g) d ∩ badArc (u/g) d) := by
    rw [hm v (Nat.gcd_dvd_right _ _), hm u (Nat.gcd_dvd_left _ _), ← preimage_inter]
    exact (preserving_mul hg).measure_preimage ((measurableSet_badArc _ _).inter (measurableSet_badArc _ _)).nullMeasurableSet
  change (volume (badArc v d ∩ badArc u d)).toReal = _
  rw [hi]; exact pair_overlap_coprime (Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_left _ _)) hg)
    (Nat.div_le_div_right huv) (Nat.coprime_div_gcd_div_gcd hg) hd hd'

end LonelyRunner
