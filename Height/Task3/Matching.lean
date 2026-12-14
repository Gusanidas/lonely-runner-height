module

public import Height.Design
import Mathlib.Tactic.Linarith

/-! The graph whose edges are labelled by the third point of a row. -/
@[expose] public section
noncomputable section
namespace Height.Work3
open Finset
open scoped Classical
variable {n m r x : ℕ} {γ : ℝ} {B : Matrix (Fin r) (Fin m) ℤ}

def support (B : Matrix (Fin r) (Fin m) ℤ) (i : Fin r) :=
  univ.filter fun j => B i j ≠ 0

@[simp] lemma in_support {i j} : j ∈ support B i ↔ B i j ≠ 0 := by simp [support]

def Link (B : Matrix (Fin r) (Fin m) ℤ) (j k z : Fin m) : Prop :=
  j ≠ k ∧ j ≠ z ∧ k ≠ z ∧ ∃ i, support B i = {j, k, z}

/-- Newest labels first. The same label can be used at several steps. -/
inductive Run (B : Matrix (Fin r) (Fin m) ℤ) :
    List (Fin m) → Finset (Fin m) → Prop where
  | start : Run B [] ∅
  | step {L R S z} : Run B L R →
      (∀ j ∈ S, j ∈ R ∨ j = z ∨ ∃ k ∈ R, Link B j k z) → Run B (z :: L) S

def Can (B : Matrix (Fin r) (Fin m) ℤ) (a : ℕ) (R : Finset (Fin m)) :=
  ∃ L, L.length ≤ a ∧ Run B L R

lemma Can.weaken {a b} {R} (h : Can B a R) (hab : a ≤ b) : Can B b R := by
  obtain ⟨L, hL, hr⟩ := h
  exact ⟨L, hL.trans hab, hr⟩

lemma Can.step {a} {R S} (h : Can B a R) (z : Fin m)
    (hs : ∀ j ∈ S, j ∈ R ∨ j = z ∨ ∃ k ∈ R, Link B j k z) : Can B (a+1) S := by
  obtain ⟨L, hL, hr⟩ := h
  exact ⟨z :: L, Nat.succ_le_succ hL, hr.step hs⟩

private lemma card_by_choice {I J : Type} {s : Finset I} {t : Finset J} (P : I → J → Prop)
    (he : ∀ i ∈ s, ∃ j ∈ t, P i j)
    (hu : ∀ i k j, P i j → P k j → i = k) : s.card ≤ t.card := by
  have hex (i : s) : ∃ j : t, P i j := by
    obtain ⟨j, hj, hp⟩ := he i i.property
    exact ⟨⟨j, hj⟩, hp⟩
  choose f hf using hex
  have hin : Function.Injective f := by
    intro i k h
    apply Subtype.ext
    exact hu i k (f k) (h ▸ hf i) (hf k)
  simpa using Fintype.card_le_of_injective f hin

lemma uniqueRow (D : Design n γ B) {i l j k} (hjk : j ≠ k)
    (hij : j ∈ support B i) (hik : k ∈ support B i)
    (hlj : j ∈ support B l) (hlk : k ∈ support B l) : i = l :=
  card_le_one_iff.mp (D.pairs j k hjk)
    (mem_filter.mpr ⟨mem_univ _, in_support.mp hij, in_support.mp hik⟩)
    (mem_filter.mpr ⟨mem_univ _, in_support.mp hlj, in_support.mp hlk⟩)

private lemma matching (D : Design n γ B) {j k l z} (h : Link B j k z)
    (h' : Link B j l z) : k = l := by
  obtain ⟨hjk, hjz, hkz, i, hi⟩ := h
  obtain ⟨hjl, _, hlz, i', hi'⟩ := h'
  have he : i = i' := uniqueRow D hjz (by rw [hi]; simp) (by rw [hi]; simp)
    (by rw [hi']; simp) (by rw [hi']; simp)
  subst i'
  have hk : k ∈ support B i := by rw [hi]; simp
  simpa [hi', hjk.symm, hkz] using hk

def adjacent (B : Matrix (Fin r) (Fin m) ℤ) (j k : Fin m) : Prop := ∃ z, Link B j k z

def deg (B : Matrix (Fin r) (Fin m) ℤ) (S : Finset (Fin m)) (j : Fin m) :=
  (S.filter (adjacent B j)).card

def edges (B : Matrix (Fin r) (Fin m) ℤ) (R S : Finset (Fin m)) := ∑ j ∈ R, deg B S j

lemma edges_flip (B : Matrix (Fin r) (Fin m) ℤ) (R S : Finset (Fin m)) :
    edges B R S = edges B S R := by
  have flip (j k) : adjacent B j k → adjacent B k j := by
    rintro ⟨z, hjk, hjz, hkz, i, hi⟩
    exact ⟨z, hjk.symm, hkz, hjz, i, hi.trans (insert_comm _ _ _)⟩
  unfold edges deg
  simp only [card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => if_congr ⟨flip j k, flip k j⟩ rfl rfl

lemma minDegree (D : Design n γ B) (hmn : m ≤ n) (hg : 12 ≤ γ*x) (j : Fin m) :
    m ≤ x * deg B univ j := by
  let s := univ.filter fun i => B i j ≠ 0
  have hc : s.card ≤ deg B univ j := by
    refine card_by_choice (fun i k => j ≠ k ∧ j ∈ support B i ∧ k ∈ support B i) ?_ ?_
    · intro i hi
      have hj := in_support.mpr (mem_filter.mp hi).2
      have h : ((support B i).erase j).card = 2 := by
        have he := card_erase_add_one hj
        rw [show (support B i).card = 3 from D.rows i] at he
        omega
      obtain ⟨k, z, hkz, he⟩ := card_eq_two.mp h
      have hk : k ∈ (support B i).erase j := by rw [he]; simp
      have hz : z ∈ (support B i).erase j := by rw [he]; simp
      have hjk := (mem_erase.mp hk).1.symm
      have hjz := (mem_erase.mp hz).1.symm
      refine ⟨k, mem_filter.mpr ⟨mem_univ _, z, hjk, hjz, hkz, i, ?_⟩,
        hjk, hj, (mem_erase.mp hk).2⟩
      rw [← he, insert_erase hj]
    · rintro i l k ⟨hne, h1, h2⟩ ⟨_, h3, h4⟩
      exact uniqueRow D hne h1 h2 h3 h4
  refine hmn.trans (le_trans ?_ (Nat.mul_le_mul_left x hc))
  have hcol : γ*n/12 ≤ s.card := D.columns j
  have hx : (n : ℝ) ≤ (x : ℝ) * s.card := by
    nlinarith [mul_le_mul_of_nonneg_left hcol (Nat.cast_nonneg (α := ℝ) x),
      mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α := ℝ) n)]
  exact_mod_cast hx

/-- Double counting, with one hit per target vertex for a fixed label. -/
theorem oneLabel (D : Design n γ B) (hm : 0 < m) (R U : Finset (Fin m)) :
    ∃ z : Fin m, ∃ H ⊆ U, edges B U R ≤ m * H.card ∧
      ∀ j ∈ H, ∃ k ∈ R, Link B j k z := by
  let hits (z) := U.filter fun j => ∃ k ∈ R, Link B j k z
  have h : edges B U R ≤ ∑ z, (hits z).card := by
    unfold edges hits
    simp only [card_filter]
    rw [sum_comm (s := univ)]
    refine sum_le_sum fun j _ => ?_
    rw [← card_filter]
    refine card_by_choice (fun k z => Link B j k z) ?_ ?_
    · intro k hk
      obtain ⟨hr, z, hz⟩ := mem_filter.mp hk
      exact ⟨z, mem_filter.mpr ⟨mem_univ _, k, hr, hz⟩, hz⟩
    · exact fun _ _ _ => matching D
  obtain ⟨z, _, hz⟩ := exists_max_image univ (fun z => (hits z).card)
    ⟨⟨0, hm⟩, mem_univ _⟩
  refine ⟨z, hits z, filter_subset _ _, h.trans ?_, fun _ hj => (mem_filter.mp hj).2⟩
  simpa using sum_le_card_nsmul univ (fun z => (hits z).card) (hits z).card hz

end Height.Work3
