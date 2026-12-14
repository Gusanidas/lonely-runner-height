module

public import Height.Task1.Period

@[expose] public section

/-! One-sided logarithmic integration. Work directly in y = log u, so
Lebesgue length in y is the paper's du/u mass. Endpoints are retained
throughout. -/
namespace Height.Work1
open Finset Real MeasureTheory
noncomputable section
open scoped Classical

lemma separated_reciprocals {α : Type*} {A : Finset α} {x : α → ℝ} {l h : ℝ}
    (hl : 0 < l) (lh : l ≤ h) (lo : ∀ i ∈ A, l ≤ x i)
    (hi : ∀ i ∈ A, x i ≤ h) (sep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ |x i-x j|) :
    ∑ i ∈ A, 1 / x i ≤ 1/l + (log h - log l) := by
  induction A using Finset.strongInductionOn generalizing h with
  | _ A ih =>
    have nh := sub_nonneg.mpr (log_le_log hl lh)
    rcases A.eq_empty_or_nonempty with he | ne
    · rw [he,sum_empty]
      exact add_nonneg (by positivity) nh
    obtain ⟨i,hi',maxi⟩ := A.exists_max_image x ne
    rw [← sum_erase_add _ _ hi']
    have ip := hl.trans_le (lo i hi')
    rcases (A.erase i).eq_empty_or_nonempty with he | ne'
    · rw [he,sum_empty,zero_add]
      exact (one_div_le_one_div_of_le hl (lo _ hi')).trans (le_add_of_nonneg_right nh)
    obtain ⟨j,hj,maxj⟩ := (A.erase i).exists_max_image x ne'
    have sub := erase_subset i A
    have jl := lo j (sub hj)
    have jp := hl.trans_le jl
    have recB := ih _ (erase_ssubset hi') jl (fun a ha => lo a (sub ha)) maxj
      (fun a ha b hb => sep a (sub ha) b (sub hb))
    have gap := sep i hi' j (sub hj) (mem_erase.mp hj).1.symm
    rw [abs_of_nonneg (sub_nonneg.mpr (maxi _ (sub hj)))] at gap
    have key := log_le_sub_one_of_pos (div_pos jp ip)
    rw [log_div jp.ne' ip.ne'] at key
    have d : 1 / x i ≤ 1 - x j / x i := by field_simp; linarith
    linarith only [key,d,recB,log_le_log ip (hi i hi')]

private lemma clipped_sum {l h c ε : ℝ} (hl : 0 < l) (lh : l ≤ h) (he : 2*ε < 1)
    (A : Finset ℤ) (bounds : ∀ i ∈ A, l-2*ε ≤ i-c ∧ (i:ℝ)-c ≤ h) :
    ∑ i ∈ A, 1 / max l ((i:ℝ)-c) ≤ 2/l + (log h - log l) := by
  let B := A.filter fun i : ℤ => (i:ℝ)-c < l
  let C := A.filter fun i : ℤ => ¬ (i:ℝ)-c < l
  have sz : B.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,li⟩ := mem_filter.mp hi
    obtain ⟨hj,lj⟩ := mem_filter.mp hj
    have ij : (i:ℝ) < j+1 := by linarith [(bounds j hj).1]
    have ji : (j:ℝ) < i+1 := by linarith [(bounds i hi).1]
    have a : i < j+1 := by exact_mod_cast ij
    have b : j < i+1 := by exact_mod_cast ji
    omega
  have small : ∑ i ∈ B, 1/max l ((i:ℝ)-c) ≤ 1/l := by
    have le (i) (_ : i ∈ B) := one_div_le_one_div_of_le hl (le_max_left l ((i:ℝ)-c))
    have t := sum_le_card_nsmul B _ _ le
    rw [nsmul_eq_mul] at t
    exact t.trans (mul_le_of_le_one_left (by positivity) (by exact_mod_cast sz))
  have big : ∑ i ∈ C, 1/max l ((i:ℝ)-c) ≤ 1/l + (log h-log l) := by
    apply separated_reciprocals hl lh (fun _ _ => le_max_left _ _)
      (fun i hi => max_le lh (bounds i (mem_filter.mp hi).1).2)
    intro i hi j hj ne
    rw [max_eq_right (not_lt.mp (mem_filter.mp hi).2),
      max_eq_right (not_lt.mp (mem_filter.mp hj).2), sub_sub_sub_cancel_right]
    rcases lt_or_gt_of_ne ne with a|a
    · have t : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
      exact le_trans (by linarith : (1:ℝ) ≤ -(i-j:ℝ)) (neg_le_abs _)
    · have t : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i by omega)
      exact le_trans (by linarith : (1:ℝ) ≤ i-j) (le_abs_self _)
  rw [← sum_filter_add_sum_filter_not A (fun i : ℤ => (i:ℝ)-c < l)]
  change (∑ i ∈ B, 1/max l ((i:ℝ)-c)) + (∑ i ∈ C, 1/max l ((i:ℝ)-c)) ≤ _
  rw [show 2/l = 1/l + 1/l by ring]
  linarith

lemma length_cover {α : Type*} (A : Finset α) (F : α → Set ℝ) {E : Set ℝ}
    (cover : ∀ y ∈ E, ∃ i ∈ A, y ∈ F i) (fin : ∀ i ∈ A, volume (F i) ≠ ⊤) :
    volume.real E ≤ ∑ i ∈ A, volume.real (F i) := by
  have sub : E ⊆ ⋃ i ∈ A, F i := by
    intro y hy
    obtain ⟨i,hi,h⟩ := cover y hy
    exact Set.mem_iUnion₂.mpr ⟨i,hi,h⟩
  exact (measureReal_mono sub (measure_biUnion_ne_top A.finite_toSet fin)).trans
    (measureReal_biUnion_finset_le A F)

/-- Compare the lengths of the translated arcs to the harmonic integral.
There is at most one partial arc to the left of the first full period. -/
theorem log_window {E : Set ℝ} {l h v c N : ℝ}
    (hn : 2 < N) (hv : 0 < v) (hl : 0 < l) (lh : l ≤ h)
    (hit : ∀ y ∈ E, l ≤ v * exp y ∧ v * exp y ≤ h ∧ Hit N (c + v * exp y)) :
    volume.real E ≤ 2/N * (2/l + (log h - log l)) := by
  have np : 0 < N := by linarith
  let ε := 1/N
  have ep : 0 < ε := by unfold ε; positivity
  have ee : 2*ε < 1 := by unfold ε; field_simp; linarith
  let A := Icc ⌈l+c-ε⌉ ⌊h+c+ε⌋
  let u (m : ℤ) := max l ((m:ℝ) - (c+ε))
  let F (m : ℤ) := Set.Icc (log (u m)-log v) (log (u m+2*ε)-log v)
  have up (m) : 0 < u m := lt_of_lt_of_le hl (le_max_left ..)
  have cov (y) (hy : y ∈ E) : ∃ i ∈ A, y ∈ F i := by
    obtain ⟨a,b,m,hm⟩ := hit y hy
    change |c + v * exp y - m| ≤ ε at hm
    rw [abs_le] at hm
    have le : u m ≤ v*exp y := max_le a (by linarith)
    have ge : v*exp y ≤ u m + 2*ε := by
      have z : (m:ℝ)-(c+ε) ≤ u m := le_max_right _ _
      linarith
    refine ⟨m,mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith),Int.le_floor.mpr (by linarith)⟩,?_⟩
    have a1 := log_le_log (up m) le
    have a2 := log_le_log (mul_pos hv (exp_pos y)) ge
    rw [log_mul hv.ne' (exp_pos y).ne', log_exp] at a1 a2
    exact ⟨by linarith,by linarith⟩
  have bound (m : ℤ) : volume.real (F m) ≤ 2/N * (1/u m) := by
    have a := up m
    have b : 0 < u m + 2*ε := by positivity
    have e := log_le_sub_one_of_pos (div_pos b a)
    rw [log_div b.ne' a.ne', add_div, div_self a.ne'] at e
    rw [show F m = _ from rfl, Real.volume_real_Icc]
    refine max_le ?_ (by positivity)
    rw [show 2/N*(1/u m) = 2*ε/u m by unfold ε; ring]
    linarith
  have ab (i : ℤ) (hi : i ∈ A) : l-2*ε ≤ (i:ℝ)-(c+ε) ∧ (i:ℝ)-(c+ε) ≤ h := by
    obtain ⟨a,b⟩ := mem_Icc.mp hi
    rw [Int.ceil_le] at a
    rw [Int.le_floor] at b
    constructor <;> linarith
  refine (length_cover A F cov (fun _ _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).trans ?_
  refine (sum_le_sum (fun i _ => bound i)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (clipped_sum hl lh ee A ab) (by positivity)

end
end Height.Work1
