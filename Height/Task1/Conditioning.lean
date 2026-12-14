module

public import Height.Core

@[expose] public section

/-! Finite conditioning, with probabilities expressed as counts. The cost of
a test need only bound its density after avoiding disjoint tests. This
form also works for a long test when just some of its factors are exposed. -/
namespace Height.Work1
open Finset
noncomputable section

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq ι]

def avoid (E : ι → Finset Ω) (A : Finset ι) : Finset Ω := univ \ A.biUnion E

omit [DecidableEq ι] in
@[simp] lemma mem_avoid {E : ι → Finset Ω} {A : Finset ι} {z : Ω} :
    z ∈ avoid E A ↔ ∀ i ∈ A, z ∉ E i := by simp [avoid]

lemma card_cover {α β : Type*} [DecidableEq β] {A : Finset α} {G : Finset β}
    {F : α → Finset β} (h : ∀ z ∈ G, ∃ i ∈ A, z ∈ F i) :
    (G.card : ℝ) ≤ ∑ i ∈ A, ((F i).card : ℝ) := by
  have hs : G ⊆ A.biUnion F := fun z hz => mem_biUnion.mpr (h z hz)
  exact_mod_cast (card_le_card hs).trans card_biUnion_le

/-- Density after exposing a set of coordinates disjoint from all conditions. -/
def Fresh (K : Finset ι) (E : ι → Finset Ω) (P : ι → Finset ℕ)
    (Q : Finset ℕ) (B : Finset Ω) (b : ℝ) : Prop :=
  ∀ A ⊆ K, (∀ i ∈ A, Disjoint (P i) Q) →
    ((avoid E A ∩ B).card : ℝ) ≤ b * (avoid E A).card

structure Sparse (K : Finset ι) (E : ι → Finset Ω) (P : ι → Finset ℕ)
    (c : ι → ℝ) (η : ℝ) : Prop where
  nonneg : 0 ≤ η
  small : 14 * η ≤ 1 / 2
  size : ∀ i ∈ K, (P i).card ≤ 6
  cost : ∀ i ∈ K, 0 ≤ c i ∧ c i ≤ η
  load : ∀ p, ∑ i ∈ K with p ∈ P i, c i ≤ η
  fresh : ∀ i ∈ K, Fresh K E P (P i) (E i) (c i)

namespace Sparse
variable {K : Finset ι} {E : ι → Finset Ω} {P : ι → Finset ℕ}
  {c : ι → ℝ} {η : ℝ} (H : Sparse K E P c η)
include H

/-- Only conditions meeting the exposed coordinates can decrease the
denominator. Count them once per common coordinate, allowing overcount. -/
private lemma loss {A : Finset ι} (ha : A ⊆ K) (Q : Finset ℕ)
    (ih : ∀ C ⊂ A, ∀ i ∈ K, i ∉ C →
      ((avoid E C ∩ E i).card : ℝ) ≤ 2 * c i * (avoid E C).card) :
    (1 - 2 * (Q.card : ℝ) * η) * (avoid E (A.filter fun i => Disjoint (P i) Q)).card ≤
      (avoid E A).card := by
  let C := A.filter fun i => Disjoint (P i) Q
  have sub : C ⊆ A := filter_subset _ _
  change (1 - 2 * (Q.card : ℝ) * η) * (avoid E C).card ≤ (avoid E A).card
  rcases eq_or_ssubset_of_subset sub with e | lt
  · rw [e]
    exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (by have := H.nonneg; positivity))
  let F (p : ℕ) := (A.filter fun i => p ∈ P i).biUnion fun i => avoid E C ∩ E i
  have bound (p) (hp : p ∈ Q) : ((F p).card : ℝ) ≤ 2 * η * (avoid E C).card := by
    let I := A.filter fun i => p ∈ P i
    have costI : ∑ i ∈ I, c i ≤ η := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ ha) ?_) (H.load p)
      exact fun i hi _ => (H.cost i (mem_filter.mp hi).1).1
    calc
      _ ≤ ∑ i ∈ I, ((avoid E C ∩ E i).card : ℝ) := by
        exact_mod_cast (card_biUnion_le (s := I) (t := fun i => avoid E C ∩ E i))
      _ ≤ ∑ i ∈ I, 2 * c i * (avoid E C).card := by
        apply sum_le_sum
        intro i hi
        obtain ⟨hiA,hip⟩ := mem_filter.mp hi
        exact ih C lt i (ha hiA) fun hc =>
          disjoint_left.mp (mem_filter.mp hc).2 hip hp
      _ ≤ _ := by rw [← sum_mul, ← mul_sum]; gcongr
  have cov : avoid E C ⊆ avoid E A ∪ Q.biUnion F := by
    intro z hz
    by_cases h : z ∈ avoid E A
    · exact mem_union_left _ h
    rw [mem_avoid] at h
    push Not at h
    obtain ⟨i,hi,hit⟩ := h
    have nd : ¬Disjoint (P i) Q := fun hd =>
      mem_avoid.mp hz i (mem_filter.mpr ⟨hi,hd⟩) hit
    obtain ⟨p,hip,hp⟩ := not_disjoint_iff.mp nd
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_biUnion.mpr
      ⟨i,mem_filter.mpr ⟨hi,hip⟩,mem_inter.mpr ⟨hz,hit⟩⟩⟩)
  have count : ((avoid E C).card : ℝ) ≤ (avoid E A).card + ∑ p ∈ Q, ((F p).card : ℝ) := by
    exact_mod_cast (card_le_card cov).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
  have total := sum_le_card_nsmul Q _ _ bound
  rw [nsmul_eq_mul] at total
  linarith only [count, total]

private lemma compare {A : Finset ι} (ha : A ⊆ K) {Q : Finset ℕ}
    {B : Finset Ω} {b : ℝ} (hb : 0 ≤ b) (hf : Fresh K E P Q B b)
    {r : ℝ} (hr : 0 ≤ r) (hq : r ≤ 1 - 2 * (Q.card : ℝ) * η)
    (ih : ∀ C ⊂ A, ∀ i ∈ K, i ∉ C →
      ((avoid E C ∩ E i).card : ℝ) ≤ 2 * c i * (avoid E C).card) :
    r * (avoid E A ∩ B).card ≤ b * (avoid E A).card := by
  let C := A.filter fun i => Disjoint (P i) Q
  have sub : C ⊆ A := filter_subset _ _
  have mono : avoid E A ∩ B ⊆ avoid E C ∩ B := by
    simp only [subset_iff, mem_inter, mem_avoid]
    exact fun _ h => ⟨fun i hi => h.1 i (sub hi),h.2⟩
  have h := hf C (sub.trans ha) (fun _ hi => (mem_filter.mp hi).2)
  calc
    _ ≤ r * (b * (avoid E C).card) :=
      mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (card_le_card mono)).trans h) hr
    _ = b * (r * (avoid E C).card) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)).trans (H.loss ha Q ih)) hb

theorem conditional {A : Finset ι} (ha : A ⊆ K) :
    ∀ i ∈ K, i ∉ A → ((avoid E A ∩ E i).card : ℝ) ≤ 2 * c i * (avoid E A).card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro i hi _
    have hq : ((P i).card : ℝ) ≤ 6 := by exact_mod_cast H.size i hi
    have small : 1 / 2 ≤ 1 - 2 * ((P i).card : ℝ) * η := by
      nlinarith [H.small, H.nonneg]
    have h := H.compare ha (H.cost i hi).1 (H.fresh i hi) (by norm_num) small
      fun C hC => ih C hC (hC.1.trans ha)
    linarith only [h]

theorem positive [Nonempty Ω] {A : Finset ι} (ha : A ⊆ K) : (avoid E A).Nonempty := by
  induction A using Finset.induction_on with
  | empty => simp [avoid]
  | @insert i A hi ih =>
    have sub := (insert_subset_iff.mp ha).2
    have mem := (insert_subset_iff.mp ha).1
    have pos : (0 : ℝ) < (avoid E A).card := by exact_mod_cast card_pos.mpr (ih sub)
    have lt : ((avoid E A ∩ E i).card : ℝ) < (avoid E A).card :=
      (H.conditional sub i mem hi).trans_lt
        (mul_lt_of_lt_one_left pos (by linarith [(H.cost i mem).2, H.small]))
    by_contra hn
    have small : avoid E A ⊆ avoid E A ∩ E i := by
      intro z hz
      refine mem_inter.mpr ⟨hz, ?_⟩
      by_contra h
      exact hn ⟨z, mem_avoid.mpr (by simpa only [forall_mem_insert] using And.intro h (mem_avoid.mp hz))⟩
    exact lt.not_ge (Nat.cast_le.mpr (card_le_card small))

theorem long {A : Finset ι} (ha : A ⊆ K) {Q : Finset ℕ} (hq : Q.card ≤ 7)
    {B : Finset Ω} {b : ℝ} (hb : 0 ≤ b) (hf : Fresh K E P Q B b) :
    (1 - 14 * η) * (avoid E A ∩ B).card ≤ b * (avoid E A).card := by
  have h : (Q.card : ℝ) ≤ 7 := by exact_mod_cast hq
  exact H.compare ha hb hf (by linarith [H.small]) (by nlinarith [H.nonneg])
    fun _ hc => H.conditional (hc.1.trans ha)

/-- The remaining union of long events does not exhaust the short survivors. -/
theorem escape [Nonempty Ω] {J : Type*} (L : Finset J) (B : J → Finset Ω)
    (b : J → ℝ) (h : ∀ j ∈ L, 0 ≤ b j ∧ ∃ Q : Finset ℕ, Q.card ≤ 7 ∧
      Fresh K E P Q (B j) (b j)) (budget : ∑ j ∈ L, b j < 1 - 14 * η) :
    ∃ z ∈ avoid E K, ∀ j ∈ L, z ∉ B j := by
  by_contra! hc
  have cover := card_cover (F := fun j => avoid E K ∩ B j) (A := L) (G := avoid E K)
    (fun z hz => by
      obtain ⟨j,hj,hit⟩ := hc z hz
      exact ⟨j,hj,mem_inter.mpr ⟨hz,hit⟩⟩)
  have pos : (0:ℝ) < (avoid E K).card := by
    exact_mod_cast card_pos.mpr (H.positive (Subset.refl K))
  apply (mul_lt_mul_of_pos_right budget pos).not_ge
  refine le_trans (mul_le_mul_of_nonneg_left cover (by linarith [H.small])) ?_
  rw [mul_sum, sum_mul]
  apply sum_le_sum
  intro j hj
  obtain ⟨hb,Q,hq,hf⟩ := h j hj
  exact H.long (Subset.refl K) hq hb hf

end Sparse
end
end Height.Work1
