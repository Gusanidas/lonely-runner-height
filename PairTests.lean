module

public import Directions
public import Selection
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! The initial square budget and the large-error half of a bad record. -/
namespace LonelyRunner.FirstFailure.ThreeSpeed
open Finset

variable {l r A p q : ℕ}

def Supported (v : Fin l → ℕ) (A x : ℕ) : Prop :=
  0 < x ∧ ∃ (idx : Fin 3 → Fin l) (a : Fin 3 → ℤ),
    (∀ i, |a i| ≤ (A:ℤ)) ∧ (combination v idx a).natAbs = x

/-- Diagonal for single tests, upper triangle for sums, lower for differences. -/
def base (v : Fin l → ℕ) (i j : Fin l) : ℤ :=
  if i = j then v i else if i < j then (v i : ℤ) + v j else (v i : ℤ) - v j

def initials (v : Fin l → ℕ) : Finset ℕ :=
  univ.image (fun ij : Fin l × Fin l => (base v ij.1 ij.2).natAbs)

lemma initial_cost (v : Fin l → ℕ) : (initials v).card ≤ l^2 :=
  card_image_le.trans (by simp [sq])

lemma initial_form {v : Fin l → ℕ} (hv : ∀ i, 0 < v i) (inj : Function.Injective v)
    (hA : 0 < A) {x : ℕ} (hx : x ∈ initials v) : Supported v A x := by
  obtain ⟨⟨i,j⟩, _, rfl⟩ := mem_image.mp hx
  change Supported v A (base v i j).natAbs
  have h₁ := hv i
  have h₂ := hv j
  have h₃ : i ≠ j → v i ≠ v j := inj.ne
  constructor
  · apply Int.natAbs_pos.mpr
    unfold base
    split_ifs <;> grind
  · refine ⟨![i,j,i], ![1, if i = j then 0 else if i < j then 1 else -1, 0], ?_, ?_⟩
    · intro k
      fin_cases k <;> simp <;> first | omega | (split_ifs <;> simp <;> omega)
    · simp only [combination, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, base]
      split_ifs <;> simp [sub_eq_add_neg]

def Pass (S : Finset ℕ) (N t : ℝ) : Prop :=
  ∀ x ∈ S, ∀ m : ℤ, 1/N < |(x:ℝ)*t-m|

private lemma scaled {S : Finset ℕ} {N t : ℝ} (hN : 0 < N) (h : Pass S N t)
    {w : ℤ} (hw : w.natAbs ∈ S) (m : ℤ) : 1 < |N*((w:ℝ)*t-m)| := by
  rw [abs_mul, abs_of_pos hN, mul_comm, ← div_lt_iff₀ hN]
  have hn : (w.natAbs : ℝ) = |(w:ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rcases le_total 0 (w:ℝ) with a | a
  · simpa only [hn, abs_of_nonneg a] using h _ hw m
  · simpa only [hn, abs_of_nonpos a, neg_mul, Int.cast_neg, neg_sub_neg, abs_sub_comm (m:ℝ)]
      using h _ hw (-m)

/-- The initial tests separate absolute errors at any integer lifts. -/
theorem separated {v : Fin l → ℕ} {N t : ℝ} (hN : 0 < N)
    (h : Pass (initials v) N t) (idx : Fin r → Fin l) (hi : Function.Injective idx)
    (m : Fin r → ℤ) :
    let e := err (fun i => v (idx i)) m N t
    (∀ i, 1 < |e i|) ∧ ∀ i j, i ≠ j → 1 < abs (|e i| - |e j|) := by
  let e := err (fun i => (v (idx i) : ℤ)) m N t
  have aux (i j : Fin l) (z : ℤ) : 1 < |N*((base v i j : ℝ)*t-z)| :=
    scaled hN h (mem_image.mpr ⟨(i,j), mem_univ _, rfl⟩) z
  have both (i j : Fin r) (ij : idx i < idx j) :
      1 < |e i + e j| ∧ 1 < |e j - e i| := by
    have a := aux (idx i) (idx j) (m i + m j)
    have b := aux (idx j) (idx i) (m j - m i)
    simp only [base, ite_eq_right ij.ne, ite_eq_right ij.ne', ite_eq_left ij, ite_eq_right ij.not_gt] at a b
    unfold e err
    push_cast at a b ⊢
    constructor
    · convert a using 2
      ring
    · convert b using 2
      ring
  constructor
  · intro i
    simpa only [base, ite_true, err] using aux (idx i) (idx i) (m i)
  intro i j hne
  have pair : 1 < |e i + e j| ∧ 1 < |e j - e i| := by
    rcases lt_or_gt_of_ne (hi.ne hne) with hij | hij
    · exact both _ _ hij
    · rw [add_comm, abs_sub_comm]
      exact both _ _ hij
  change 1 < abs (|e i| - |e j|)
  simp only [lt_abs] at pair ⊢
  rcases le_total 0 (e i) with ai | ai <;> rcases le_total 0 (e j) with aj | aj <;>
    (first | rw [abs_of_nonneg ai] | rw [abs_of_nonpos ai]) <;>
    (first | rw [abs_of_nonneg aj] | rw [abs_of_nonpos aj]) <;> grind

/-- Fewer than half the slots can have absolute error below r/2.
Use floor cells starting at 1. -/
lemma large_half (e : Fin r → ℝ) (one : ∀ i, 1 < |e i|)
    (apart : ∀ i j, i ≠ j → 1 < abs (|e i| - |e j|)) :
    ∃ s : Finset (Fin r), r ≤ 2*s.card ∧ ∀ i ∈ s, (r:ℝ) ≤ 2*|e i| := by
  let P (i : Fin r) := (r:ℝ) ≤ 2*|e i|
  let small := univ.filter fun i => ¬ P i
  have inj : Set.InjOn (fun i => ⌊|e i|⌋₊) small := by
    intro i _ j _ eq
    by_contra h
    have a := Nat.floor_le (abs_nonneg (e i))
    have b := Nat.lt_floor_add_one |e i|
    change ⌊|e i|⌋₊ = ⌊|e j|⌋₊ at eq
    rw [eq] at a b
    have c := Nat.floor_le (abs_nonneg (e j))
    have d := Nat.lt_floor_add_one |e j|
    rcases lt_abs.mp (apart i j h) with h' | h' <;> linarith
  have cost : small.card ≤ (Icc 1 (r/2)).card := by
    apply card_le_card_of_injOn _ _ inj
    intro i hi
    apply mem_Icc.mpr
    constructor
    · exact Nat.le_floor (by simpa using (one i).le)
    · have a : ¬ (r:ℝ) ≤ 2 * |e i| := (mem_filter.mp hi).2
      have b : 2 * (⌊|e i|⌋₊ : ℝ) ≤ r := by linarith [Nat.floor_le (abs_nonneg (e i))]
      have c : 2 * ⌊|e i|⌋₊ ≤ r := by exact_mod_cast b
      change ⌊|e i|⌋₊ ≤ r/2
      omega
  have total : (univ.filter P).card + small.card = r := by
    rw [show small = univ.filter (fun i => ¬ P i) from rfl, card_filter_add_card_filter_not,
      card_univ, Fintype.card_fin]
  rw [Nat.card_Icc] at cost
  exact ⟨univ.filter P, by omega, fun _ hi => (mem_filter.mp hi).2⟩

#print axioms separated
#print axioms large_half
end LonelyRunner.FirstFailure.ThreeSpeed
