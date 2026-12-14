module

public import Height.Round2
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section
namespace Height.Work8

open Finset
open scoped Classical
noncomputable section

variable {Ω ι : Type*} [Fintype Ω]

def survivors (F : ι → Finset Ω) (A : Finset ι) : Finset Ω :=
  univ.filter (fun z => ∀ i ∈ A, z ∉ F i)

@[simp] lemma mem_survivors {F : ι → Finset Ω} {A : Finset ι} {z : Ω} :
    z ∈ survivors F A ↔ ∀ i ∈ A, z ∉ F i := by simp [survivors]

lemma survivors_antitone (F : ι → Finset Ω) : Antitone (survivors F) := by
  intro A B hAB z hz
  exact mem_survivors.mpr fun i hi => mem_survivors.mp hz i (hAB hi)

/-- Avoiding additional tests loses at most their total intersection with the original survivors. -/
lemma survivors_loss (F : ι → Finset Ω) (A B : Finset ι) :
    ((survivors F A).card : ℝ) ≤
      (survivors F B).card + ∑ i ∈ B \ A, ((survivors F A ∩ F i).card : ℝ) := by
  have h : survivors F A ⊆ survivors F B ∪
      (B \ A).biUnion (fun i => survivors F A ∩ F i) := by
    intro z hz
    by_cases hb : z ∈ survivors F B
    · exact mem_union_left _ hb
    · have hb' := mt mem_survivors.mpr hb
      push Not at hb'
      obtain ⟨i, hi, hzi⟩ := hb'
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨i, mem_sdiff.mpr ⟨hi, fun ha => mem_survivors.mp hz i ha hzi⟩,
          mem_inter.mpr ⟨hz, hzi⟩⟩)
  exact_mod_cast (card_le_card h).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))

variable (K : Finset ι) (F : ι → Finset Ω) (edge : ι → ι → Prop) (μ : ι → ℝ)

def load (i : ι) : ℝ := ∑ j ∈ K with edge i j, μ j

/-- This condition is stated with counts so it applies even when the conditioning
    event has probability zero. -/
def Fresh : Prop :=
  ∀ i ∈ K, ∀ A ⊆ K, i ∉ A → (∀ j ∈ A, ¬ edge i j) →
    ((survivors F A ∩ F i).card : ℝ) ≤ μ i * (survivors F A).card

lemma conditional (hμ : ∀ i ∈ K, 0 ≤ μ i)
    (fresh : Fresh K F edge μ) {A : Finset ι} (hA : A ⊆ K) :
    ∀ i ∈ K, i ∉ A → load K edge μ i ≤ 2 / 9 →
      (∀ j ∈ A, load K edge μ j ≤ 2 / 9) →
      ((survivors F A ∩ F i).card : ℝ) ≤ 3 / 2 * μ i * (survivors F A).card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro i hi hiA hload ha
    let C := A.filter (fun j => ¬ edge i j)
    have sub : C ⊆ A := filter_subset _ _
    have hf := fresh i hi C (sub.trans hA) (fun h => hiA (sub h))
      (fun j hj => (mem_filter.mp hj).2)
    rcases eq_or_ssubset_of_subset sub with h | h
    · rw [h] at hf
      refine hf.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      linarith [hμ i hi]
    have hc : ((survivors F C).card : ℝ) ≤
        (survivors F A).card + 1 / 3 * (survivors F C).card := by
      refine (survivors_loss F C A).trans (add_le_add_right ?_ _)
      have hsum : ∑ j ∈ A \ C, μ j ≤ 2 / 9 := by
        refine (sum_le_sum_of_subset_of_nonneg
          (t := K.filter (edge i)) ?_ (fun j hj _ => hμ j (mem_filter.mp hj).1)).trans hload
        intro j hj
        obtain ⟨hjA, hjC⟩ := mem_sdiff.mp hj
        exact mem_filter.mpr ⟨hA hjA, not_not.mp (fun hn => hjC (mem_filter.mpr ⟨hjA, hn⟩))⟩
      calc
        _ ≤ ∑ j ∈ A \ C, 3 / 2 * μ j * (survivors F C).card := by
          refine sum_le_sum fun j hj => ?_
          obtain ⟨hjA, hjC⟩ := mem_sdiff.mp hj
          exact ih C h (sub.trans hA) j (hA hjA) hjC (ha j hjA) (fun k hk => ha k (sub hk))
        _ = (3 / 2 * ∑ j ∈ A \ C, μ j) * (survivors F C).card := by rw [← sum_mul, ← mul_sum]
        _ ≤ _ := by gcongr; linarith
    have hcard : (2 / 3 : ℝ) * (survivors F C).card ≤ (survivors F A).card := by linarith
    have hm : survivors F A ∩ F i ⊆ survivors F C ∩ F i := fun z hz =>
      mem_inter.mpr ⟨survivors_antitone F sub (mem_inter.mp hz).1, (mem_inter.mp hz).2⟩
    have hm' : ((survivors F A ∩ F i).card : ℝ) ≤ (survivors F C ∩ F i).card := by
      exact_mod_cast card_le_card hm
    calc
      _ ≤ μ i * (survivors F C).card := hm'.trans hf
      _ = (3 / 2 * μ i) * ((2 / 3) * (survivors F C).card) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcard (mul_nonneg (by norm_num) (hμ i hi))

private lemma exp_cost {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    Real.exp (-3 * x) ≤ 1 - 3 / 2 * x := by
  have hfour : (4 : ℝ) ≤ Real.exp (3 / 2) := by
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 2 by norm_num) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hquarter : Real.exp (-(3 / 2)) ≤ (1 : ℝ) / 4 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hfour
  have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-(3 / 2) : ℝ))
    (show 0 ≤ 1 - 2*x by linarith) (show 0 ≤ 2*x by positivity)
    (show 1 - 2*x + 2*x = 1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
  rw [show -3*x = (2*x) * -(3 / 2) by ring]
  exact hc.trans (by nlinarith [mul_le_mul_of_nonneg_left hquarter (by positivity : 0 ≤ 2*x)])

private lemma survivors_insert (F : ι → Finset Ω) (A : Finset ι) (i : ι) :
    survivors F (insert i A) = survivors F A \ (survivors F A ∩ F i) := by
  ext z
  simp only [mem_survivors, forall_mem_insert, mem_sdiff, mem_inter]
  tauto

lemma survivors_exp (hμ : ∀ i ∈ K, 0 ≤ μ i ∧ μ i ≤ 1 / 2)
    (fresh : Fresh K F edge μ) {A : Finset ι} (hA : A ⊆ K)
    (hload : ∀ j ∈ A, load K edge μ j ≤ 2 / 9) :
    Real.exp (-3 * ∑ i ∈ A, μ i) * Fintype.card Ω ≤ (survivors F A).card := by
  induction A using Finset.induction_on with
  | empty => simp [survivors]
  | @insert i A hi ih =>
    have hiK := hA (mem_insert_self i A)
    have sub : A ⊆ K := fun j hj => hA (mem_insert_of_mem hj)
    have ha := fun j hj => hload j (mem_insert_of_mem hj)
    have hc := conditional K F edge μ (fun j hj => (hμ j hj).1)
      fresh sub i hiK hi (hload i (mem_insert_self i A)) ha
    rw [survivors_insert, card_sdiff_of_subset inter_subset_left,
      Nat.cast_sub (card_le_card inter_subset_left), sum_insert hi, mul_add, Real.exp_add, mul_assoc]
    have hb := ih sub ha
    have hcost := exp_cost (hμ i hiK).1 (hμ i hiK).2
    calc
      _ ≤ Real.exp (-3 * μ i) * (survivors F A).card :=
        mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
      _ ≤ (1 - 3 / 2 * μ i) * (survivors F A).card :=
        mul_le_mul_of_nonneg_right hcost (by positivity)
      _ ≤ _ := by linarith

theorem finite_avoidance [Nonempty Ω]
    (hμ : ∀ i ∈ K, 0 ≤ μ i ∧ μ i ≤ 1 / 2)
    (mass : ∀ i ∈ K, ((F i).card : ℝ) = μ i * Fintype.card Ω)
    (fresh : Fresh K F edge μ) :
    Real.exp (-3 * ∑ i ∈ K, μ i) - 9 / 2 * (∑ i ∈ K, μ i * load K edge μ i) ≤
      (survivors F K).card / (Fintype.card Ω : ℝ) := by
  let A := K.filter (fun i => load K edge μ i ≤ 2 / 9)
  have sub : A ⊆ K := filter_subset _ _
  have hA (i : ι) (hi : i ∈ A) : load K edge μ i ≤ 2 / 9 := (mem_filter.mp hi).2
  have hexp := survivors_exp K F edge μ hμ fresh sub hA
  have hmono : Real.exp (-3 * ∑ i ∈ K, μ i) ≤ Real.exp (-3 * ∑ i ∈ A, μ i) := by
    rw [Real.exp_le_exp]
    have hs := sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => (hμ i hi).1)
    linarith
  have hloss := survivors_loss F A K
  have hcost : ∑ i ∈ K \ A, ((survivors F A ∩ F i).card : ℝ) ≤
      (9 / 2 * ∑ i ∈ K, μ i * load K edge μ i) * Fintype.card Ω := by
    have hn (i : ι) (hi : i ∈ K) : 0 ≤ load K edge μ i :=
      sum_nonneg fun j hj => (hμ j (mem_filter.mp hj).1).1
    rw [mul_sum, sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (sdiff_subset : K \ A ⊆ K)
      (fun i hi _ => mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (hμ i hi).1 (hn i hi))) (by positivity)))
    apply sum_le_sum
    intro i hi
    obtain ⟨hiK, hiA⟩ := mem_sdiff.mp hi
    have ht : 2 / 9 < load K edge μ i := lt_of_not_ge
      (fun h => hiA (mem_filter.mpr ⟨hiK, h⟩))
    have hcard : ((survivors F A ∩ F i).card : ℝ) ≤ (F i).card := by
      exact_mod_cast (card_le_card inter_subset_right)
    rw [mass i hiK] at hcard
    have hw := mul_nonneg (hμ i hiK).1 (show 0 ≤ load K edge μ i - 2 / 9 by linarith)
    exact hcard.trans (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
  rw [le_div_iff₀ (by exact_mod_cast Fintype.card_pos (α := Ω)), sub_mul]
  linarith only [hloss, hcost, hexp, mul_le_mul_of_nonneg_right hmono
    (show (0 : ℝ) ≤ Fintype.card Ω by positivity)]

end
end Height.Work8
