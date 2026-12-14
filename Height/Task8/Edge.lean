module

public import Height.Task8.Atoms
public import Height.Task8.Joint

@[expose] public section
namespace Height.Work8

open Finset MeasureTheory
open Translation
open scoped Classical
noncomputable section

variable {d m N M : ℕ} (R : Fin m → Row d)

def pairTest (a b : Atom R) : Set (Torus d) :=
  {x | active (N := N) (M := M) R x a ∧ active (N := N) (M := M) R x b}

lemma pairTest_measurable (a b : Atom R) :
    MeasurableSet (pairTest (N := N) (M := M) R a b) := by
  exact ((block_measurable N).preimage ((Work2.phase_cont M _).measurable.add_const _)).inter
    ((block_measurable N).preimage ((Work2.phase_cont M _).measurable.add_const _))

def pairCost (edge : Atom R → Atom R → Prop) (i j : Fin m) (x : Torus d) : ℝ :=
  letI : NeZero (R i).q := ⟨(R i).pos.ne'⟩
  letI : NeZero (R j).q := ⟨(R j).pos.ne'⟩
  ∑ a : ZMod (R i).q, ∑ b : ZMod (R j).q,
    if edge ⟨i, a⟩ ⟨j, b⟩ then
      (pairTest (N := N) (M := M) R ⟨i, a⟩ ⟨j, b⟩).indicator
        (fun _ => atomWeight R ⟨i, a⟩ * atomWeight R ⟨j, b⟩) x
    else 0

lemma pairCost_integrable (edge : Atom R → Atom R → Prop) (i j : Fin m) :
    Integrable (pairCost (N := N) (M := M) R edge i j) := by
  let _ : NeZero (R i).q := ⟨(R i).pos.ne'⟩
  let _ : NeZero (R j).q := ⟨(R j).pos.ne'⟩
  unfold pairCost
  refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ?_
  split
  · exact (integrable_const _).indicator (pairTest_measurable R _ _)
  · exact integrable_zero _ _ _

lemma edgeCost_eq_pairCost (edge : Atom R → Atom R → Prop) (x : Torus d) :
    edgeCost (N := N) (M := M) R edge x =
      ∑ i, ∑ j, pairCost (N := N) (M := M) R edge i j x := by
  let _ (i : Fin m) : NeZero (R i).q := ⟨(R i).pos.ne'⟩
  let f (a b : Atom R) :=
    if active (N := N) (M := M) R x a ∧ active (N := N) (M := M) R x b ∧ edge a b then
      atomWeight R a * atomWeight R b else 0
  have h : edgeCost (N := N) (M := M) R edge x = ∑ a, ∑ b, f a b := by
    simp only [edgeCost, load, activeAtoms, sum_filter]
    apply sum_congr rfl
    intro a _
    by_cases ha : active (N := N) (M := M) R x a
    · simp only [ha, f, ite_true, true_and, mul_sum]
      apply sum_congr rfl
      intro b _
      by_cases hb : active (N := N) (M := M) R x b <;>
        by_cases he : edge a b <;> simp [hb, he]
    · simp [f, ha]
  rw [h, Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  simp_rw [Fintype.sum_sigma]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  unfold pairCost
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  simp only [f, pairTest, Set.indicator_apply, Set.mem_ofPred_eq]
  by_cases ha : active (N := N) (M := M) R x ⟨i,a⟩ <;>
    by_cases hb : active (N := N) (M := M) R x ⟨j,b⟩ <;>
    by_cases he : edge ⟨i,a⟩ ⟨j,b⟩ <;> simp [ha, hb, he]

lemma pairCost_nonneg (edge : Atom R → Atom R → Prop) (i j : Fin m) (x : Torus d) :
    0 ≤ pairCost (N := N) (M := M) R edge i j x := by
  unfold pairCost
  refine sum_nonneg fun a _ => sum_nonneg fun b _ => ?_
  simp only [Set.indicator_apply]
  split_ifs <;> first | exact le_rfl | unfold atomWeight; positivity

lemma pairCost_transverse (edge : Atom R → Atom R → Prop) (i j : Fin m)
    (hN : 4 ≤ N) (hM : 0 < M) (hi : (R i).q ∣ M) (hj : (R j).q ∣ M)
    (hab : transverse (R i).a (R j).a) :
    (∫ x, pairCost (N := N) (M := M) R edge i j x) ≤ (2 / (N : ℝ))^2 := by
  let _ : NeZero (R i).q := ⟨(R i).pos.ne'⟩
  let _ : NeZero (R j).q := ⟨(R j).pos.ne'⟩
  unfold pairCost
  have hterm (a : ZMod (R i).q) (b : ZMod (R j).q) :
      Integrable ((pairTest (N := N) (M := M) R ⟨i, a⟩ ⟨j, b⟩).indicator
        (fun _ => atomWeight R ⟨i, a⟩ * atomWeight R ⟨j, b⟩)) :=
    (integrable_const _).indicator (pairTest_measurable R _ _)
  have hif (a : ZMod (R i).q) (b : ZMod (R j).q) :
      Integrable (fun x => if edge ⟨i, a⟩ ⟨j, b⟩ then
        (pairTest (N := N) (M := M) R ⟨i, a⟩ ⟨j, b⟩).indicator
          (fun _ => atomWeight R ⟨i, a⟩ * atomWeight R ⟨j, b⟩) x else 0) := by
    split_ifs
    · exact hterm _ _
    · exact integrable_zero _ _ _
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hif a b))]
  simp_rw [integral_finsetSum _ (fun b _ => hif _ b)]
  let w : ℝ := (2 / (N : ℝ))^2
  let c : ℝ := (1 / ((R i).q : ℝ)) * (1 / ((R j).q : ℝ))
  change (∑ a, ∑ b, _) ≤ w
  calc
    _ ≤ ∑ _a : ZMod (R i).q, ∑ _b : ZMod (R j).q, c * w := by
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      split_ifs
      · rw [integral_indicator (pairTest_measurable R _ _), setIntegral_const, smul_eq_mul]
        change volume.real {x | phase M (R i) x + atomOffset R ⟨i, a⟩ ∈ Model.block N ∧
          phase M (R j) x + atomOffset R ⟨j, b⟩ ∈ Model.block N} * c ≤ c * w
        rw [joint_block_width (R i) (R j) hN hM hi hj hab]
        exact mul_comm _ _ |>.le
      · rw [integral_zero]
        positivity
    _ = w := by
      simp only [sum_const, card_univ, nsmul_eq_mul, ZMod.card, c]
      have hi' : ((R i).q : ℝ) ≠ 0 := by exact_mod_cast (R i).pos.ne'
      have hj' : ((R j).q : ℝ) ≠ 0 := by exact_mod_cast (R j).pos.ne'
      field_simp

lemma charge_of_pair_bounds (edge : Atom R → Atom R → Prop)
    (hedge : ∀ a b, edge a b → 1 < (R a.1).q.gcd (R b.1).q)
    (hpair : ∀ i j, 1 < (R i).q.gcd (R j).q →
      (∫ x, pairCost (N := N) (M := M) R edge i j x) ≤ (2 / (N : ℝ))^2) :
    (∫ x, edgeCost (N := N) (M := M) R edge x) ≤
      (2 / (N : ℝ)) ^ 2 * pairs (fun i => (R i).q) := by
  have h (i j : Fin m) : (∫ x, pairCost (N := N) (M := M) R edge i j x) ≤
      if 1 < (R i).q.gcd (R j).q then (2 / (N : ℝ)) ^ 2 else 0 := by
    split_ifs with hg
    · exact hpair i j hg
    · have hz (x : Torus d) : pairCost (N := N) (M := M) R edge i j x = 0 := by
        unfold pairCost
        simp only [show ∀ a b, ¬ edge (Sigma.mk i a) (Sigma.mk j b) from
          fun a b ha => hg (hedge _ _ ha), ite_false, sum_const_zero]
      simp_rw [hz, integral_zero]
      exact le_rfl
  simp_rw [edgeCost_eq_pairCost]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
    pairCost_integrable R edge i j))]
  simp_rw [integral_finsetSum _ (fun j _ => pairCost_integrable R edge _ j)]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => h i j).trans_eq ?_
  let f (p : Fin m × Fin m) : ℝ :=
    if 1 < (R p.1).q.gcd (R p.2).q then (2 / (N : ℝ)) ^ 2 else 0
  change (∑ i, ∑ j, f (i,j)) = _
  rw [← Fintype.sum_prod_type f]
  simp only [f, pairs, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

end
end Height.Work8
