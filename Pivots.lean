module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
The ties in §2 of three_speed.md. Use ordered pairs throughout, so the
per-pivot cutoff is 96 h and the total budget is 2 h².
-/

namespace LonelyRunner.FirstFailure.ThreeSpeed

open Finset

variable {ι : Type*}

def proj (u m : ι → ℤ) (i j : ι) : ℤ := |u i * m j - m i * u j|

/-- At most one pivot can be parallel to a vector whose first coordinate
is nonzero. The pivot directions are pairwise nonparallel. -/
private theorem single_direction (s : Finset ι) (u m : ι → ℤ)
    (sep : ∀ i ∈ s, ∀ j ∈ s, u i * m j = m i * u j → i = j)
    {a : ℤ} (ha : a ≠ 0) (b : ℤ) :
    (s.filter fun i => u i * b = m i * a).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi', he⟩ := mem_filter.mp hi
  obtain ⟨hj', hf⟩ := mem_filter.mp hj
  apply sep i hi' j hj'
  apply mul_right_cancel₀ ha
  linear_combination u j * he - u i * hf

/-- Equal absolute determinants force a direction parallel to the sum
or the difference. Both have nonzero first coordinate. -/
theorem tied_pivots (s : Finset ι) (u m : ι → ℤ)
    (sep : ∀ i ∈ s, ∀ j ∈ s, u i * m j = m i * u j → i = j)
    {j k : ι} (hd : u j ≠ u k) (hs : u j + u k ≠ 0) :
    (s.filter fun i => proj u m i j = proj u m i k).card ≤ 2 := by
  classical
  have left := single_direction s u m sep (sub_ne_zero.mpr hd) (m j - m k)
  have right := single_direction s u m sep hs (m j + m k)
  refine (card_le_card ?_).trans ((card_union_le _ _).trans (Nat.add_le_add left right))
  intro i hi
  obtain ⟨hi', eq⟩ := mem_filter.mp hi
  unfold proj at eq
  rcases abs_eq_abs.mp eq with h | h
  · exact mem_union_left _ (mem_filter.mpr ⟨hi', by linear_combination h⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hi', by linear_combination h⟩)

variable [DecidableEq ι]

def ties (s : Finset ι) (d : ι → ℤ) : ℕ :=
  ∑ j ∈ s, ∑ k ∈ s, if j ≠ k ∧ d j = d k then 1 else 0

/-- Sum the two-pivot estimate over all ordered pairs. -/
theorem total_ties (s : Finset ι) (u m : ι → ℤ)
    (sep : ∀ i ∈ s, ∀ j ∈ s, u i * m j = m i * u j → i = j)
    (pos : ∀ i ∈ s, 0 < u i) (distinct : Set.InjOn u s) :
    ∑ i ∈ s, ties s (proj u m i) ≤ s.card * (s.card * 2) := by
  unfold ties
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ (s.card * 2) ?_).trans (by simp)
  intro j hj
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ 2 ?_).trans (by simp)
  intro k hk
  by_cases h : j = k
  · simp [h]
  have hd : u j ≠ u k := fun e => h (distinct hj hk e)
  have hs := (add_pos (pos j hj) (pos k hk)).ne'
  simpa only [h, ne_eq, not_false_eq_true, true_and, card_filter] using
    tied_pivots s u m sep hd hs

/-- An interval inherits the pivot's bound on ordered ties. -/
theorem ties_mono {s t : Finset ι} (sub : s ⊆ t) (d : ι → ℤ) :
    ties s d ≤ ties t d := by
  unfold ties
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg sub (by intros; omega))
  intro i _
  exact sum_le_sum_of_subset_of_nonneg sub (by intros; omega)

/-- The diagonal contributes exactly one per point. -/
theorem multiplicity_sum (s : Finset ι) (d : ι → ℤ) :
    ∑ y ∈ s.image d, (s.filter fun j => d j = y).card ^ 2 = s.card + ties s d := by
  let w (y : ℤ) := (s.filter fun j => d j = y).card
  have map : ∀ j ∈ s, d j ∈ s.image d := fun _ hj => mem_image_of_mem d hj
  have fiber : (∑ y ∈ s.image d, (s.filter fun j => d j = y).card ^ 2) =
      ∑ j ∈ s, w (d j) := by
    rw [← sum_fiberwise_of_maps_to map (fun j => w (d j))]
    apply sum_congr rfl
    intro y _
    calc
      _ = ∑ _j ∈ s.filter (fun j => d j = y), w y := by simp [w, sq]
      _ = _ := by
        apply sum_congr rfl
        intro j hj
        rw [(mem_filter.mp hj).2]
  rw [fiber]
  unfold ties
  have hone : s.card = ∑ _j ∈ s, (1 : ℕ) := by simp
  rw [hone]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  let f := s.filter fun k => d k = d j
  have hmem : j ∈ f := mem_filter.mpr ⟨hj, rfl⟩
  have hcard := card_erase_add_one hmem
  have heq : f.erase j = s.filter fun k => j ≠ k ∧ d j = d k := by
    ext k
    simp only [f, mem_erase, mem_filter]
    simp [and_left_comm, eq_comm]
  rw [heq, card_filter] at hcard
  rw [Nat.add_comm 1]
  exact hcard.symm

/-- The numerical constant c = 1/60000 in effective_height.md. -/
theorem many_projections (s : Finset ι) (d : ι → ℤ) {h : ℕ}
    (hh : 0 < h) (large : h ≤ 24*s.card) (small : s.card ≤ h)
    (few : ties s d ≤ 96*h) :
    h < 60000 * (s.image d).card := by
  have cs := sq_sum_le_card_mul_sum_sq (s := s.image d)
    (f := fun y => (s.filter fun j => d j = y).card)
  rw [← card_eq_sum_card_image d s, multiplicity_sum, Nat.cast_id] at cs
  have h₁ := Nat.pow_le_pow_left large 2
  have h₂ := Nat.mul_le_mul_left (s.image d).card (show s.card + ties s d ≤ 97*h by omega)
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le h)
  have hd : 0 < (s.image d).card := by
    rw [card_pos, image_nonempty, ← card_pos]
    omega
  nlinarith only [h₁, cs, h₂, Nat.mul_pos hd hh]

/-- Apply the global tie budget to any family of candidate intervals.
From at least h/12 candidates of size h/24, retain at least h/16
pivots, each with more than h/60000 distinct projected values. -/
theorem retain_pivots (s good : Finset ι) (u m : ι → ℤ) (entries : ι → Finset ι)
    (hs : 0 < s.card) (sub : good ⊆ s) (many : s.card ≤ 12 * good.card)
    (intervals : ∀ i ∈ good, entries i ⊆ s ∧ s.card ≤ 24 * (entries i).card)
    (sep : ∀ i ∈ s, ∀ j ∈ s, u i * m j = m i * u j → i = j)
    (pos : ∀ i ∈ s, 0 < u i) (distinct : Set.InjOn u s) :
    ∃ keep ⊆ good, s.card ≤ 16 * keep.card ∧
      ∀ i ∈ keep, s.card < 60000 * ((entries i).image (proj u m i)).card := by
  let ok (i : ι) := ties s (proj u m i) ≤ 96*s.card
  let bad := good.filter fun i => ¬ok i
  have fewer : 48*bad.card ≤ s.card := by
    have cost : bad.card * (96*s.card) ≤ s.card * (s.card * 2) := by
      calc
        _ = ∑ _i ∈ bad, 96*s.card := by simp
        _ ≤ ∑ i ∈ bad, ties s (proj u m i) := by
          apply sum_le_sum
          exact fun i hi => (lt_of_not_ge (mem_filter.mp hi).2).le
        _ ≤ ∑ i ∈ s, ties s (proj u m i) := by
          exact sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans sub) (by intros; omega)
        _ ≤ _ := total_ties s u m sep pos distinct
    apply le_of_mul_le_mul_right _ hs
    nlinarith only [cost]
  refine ⟨good.filter ok, filter_subset _ _, ?_, ?_⟩
  · have counts : (good.filter ok).card + bad.card = good.card :=
      card_filter_add_card_filter_not ok
    omega
  · intro i hi
    obtain ⟨hi', hcost⟩ := mem_filter.mp hi
    obtain ⟨inside, large⟩ := intervals i hi'
    exact many_projections _ _ hs large (card_le_card inside)
      ((ties_mono inside _).trans hcost)

#print axioms retain_pivots
#print axioms tied_pivots
#print axioms total_ties
#print axioms ties_mono
#print axioms multiplicity_sum
#print axioms many_projections

end LonelyRunner.FirstFailure.ThreeSpeed
