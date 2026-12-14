module

public import LonelyRunner.Circle
public import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace LonelyRunner

/-- Dilate an interval about its midpoint by a common factor. -/
noncomputable def stretch (s : ℝ) (I : ℝ × ℝ) : Set ℝ :=
  Icc (I.1 - (s-1)*(I.2-I.1)/2) (I.2 + (s-1)*(I.2-I.1)/2)

noncomputable def intervalCover (F : Finset (ℝ × ℝ)) (s : ℝ) : Set ℝ := ⋃ I ∈ F, stretch s I

@[simp] theorem stretch_one (I : ℝ × ℝ) : stretch 1 I = Icc I.1 I.2 := by simp [stretch]

private theorem stretch_mono {I J : ℝ × ℝ} {s : ℝ} (hs : 1 ≤ s)
    (hl : J.1 ≤ I.1) (hr : I.2 ≤ J.2) : stretch s I ⊆ stretch s J := by
  apply Icc_subset_Icc
  all_goals nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ (J.2-J.1)-(I.2-I.1) by linarith)]

private theorem volume_stretch {s : ℝ} (hs : 1 ≤ s) (I : ℝ × ℝ) :
    volume (stretch s I) = ENNReal.ofReal s * volume (stretch 1 I) := by
  simp only [stretch, Real.volume_Icc]
  rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ s)]
  congr 1; ring

/-- The union of finitely many intervals grows by at most their common dilation factor. -/
theorem volume_intervalCover_stretch (s : ℝ) (hs : 1 ≤ s) (F : Finset (ℝ × ℝ)) :
    volume (intervalCover F s) ≤ ENNReal.ofReal s * volume (intervalCover F 1) := by
  classical
  by_cases hd : (F : Set (ℝ × ℝ)).PairwiseDisjoint (stretch 1)
  · calc
      _ ≤ ∑ I ∈ F, volume (stretch s I) := measure_biUnion_finset_le _ _
      _ = ENNReal.ofReal s * ∑ I ∈ F, volume (stretch 1 I) := by simp [volume_stretch hs, Finset.mul_sum]
      _ = _ := by rw [intervalCover, measure_biUnion_finset hd (fun _ _ => measurableSet_Icc)]
  · change ¬∀ I ∈ (F : Set _), ∀ J ∈ (F : Set _), I ≠ J → Disjoint (stretch 1 I) (stretch 1 J) at hd
    push Not at hd
    obtain ⟨I,hI,J,hJ,hne,ho⟩ := hd
    obtain ⟨z,hzI,hzJ⟩ := Set.not_disjoint_iff.mp ho
    simp only [stretch_one, mem_Icc] at hzI hzJ
    let H : ℝ × ℝ := (min I.1 J.1, max I.2 J.2)
    let rest := (F.erase I).erase J
    let F' := insert H rest
    have hcard : F'.card < F.card := by
      have hdel := Finset.card_erase_of_mem (show I ∈ F from hI)
      have hdel' := Finset.card_erase_of_mem (show J ∈ F.erase I from Finset.mem_erase.mpr ⟨hne.symm,hJ⟩)
      have hne' := Finset.card_pos.mpr (show (F.erase I).Nonempty from ⟨J, Finset.mem_erase.mpr ⟨hne.symm,hJ⟩⟩)
      have hle := Finset.card_insert_le H rest
      dsimp [F',rest] at *; omega
    have hsub (r : ℝ) (hr : 1 ≤ r) : intervalCover F r ⊆ intervalCover F' r := by
      intro t ht
      obtain ⟨K,hK,ht⟩ := mem_iUnion₂.mp ht
      by_cases h : K = I ∨ K = J
      · apply mem_iUnion₂.mpr ⟨H, Finset.mem_insert_self _ _, ?_⟩
        rcases h with rfl | rfl
        · exact stretch_mono hr (min_le_left _ _) (le_max_left _ _) ht
        · exact stretch_mono hr (min_le_right _ _) (le_max_right _ _) ht
      · have hk : K ∈ rest := Finset.mem_erase.mpr ⟨fun e => h (.inr e),
          Finset.mem_erase.mpr ⟨fun e => h (.inl e),hK⟩⟩
        exact mem_iUnion₂.mpr ⟨K, Finset.mem_insert_of_mem hk, ht⟩
    have hback : intervalCover F' 1 ⊆ intervalCover F 1 := by
      intro t ht
      obtain ⟨K,hK,ht⟩ := mem_iUnion₂.mp ht
      rcases Finset.mem_insert.mp hK with rfl | hrest
      · change t ∈ stretch 1 H at ht
        simp only [stretch_one,H,mem_Icc, min_le_iff, le_max_iff] at ht
        by_cases h : I.1 ≤ t ∧ t ≤ I.2
        · exact mem_iUnion₂.mpr ⟨I,hI,by simpa using h⟩
        · apply mem_iUnion₂.mpr ⟨J,hJ,?_⟩
          simp only [stretch_one, mem_Icc]; grind
      · exact mem_iUnion₂.mpr ⟨K, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hrest), ht⟩
    calc
      _ ≤ volume (intervalCover F' s) := measure_mono (hsub s hs)
      _ ≤ ENNReal.ofReal s * volume (intervalCover F' 1) := volume_intervalCover_stretch s hs F'
      _ ≤ _ := by gcongr
termination_by F.card

end LonelyRunner
