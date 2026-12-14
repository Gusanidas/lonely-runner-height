module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Rational recovery, including the inhomogeneous parameters from earlier rounds. -/
@[expose] public section
namespace Height
open Finset

structure Design {r m : ℕ} (n : ℕ) (γ : ℝ) (B : Matrix (Fin r) (Fin m) ℤ) : Prop where
  rows : ∀ i, (univ.filter fun j => B i j ≠ 0).card = 3
  columns : ∀ j, γ * n / 12 ≤ ((univ.filter fun i => B i j ≠ 0).card : ℝ)
  pairs : ∀ j k, j ≠ k → (univ.filter fun i => B i j ≠ 0 ∧ B i k ≠ 0).card ≤ 1

def RankGoal : Prop :=
  ∀ {n m r : ℕ} {γ : ℝ} (B : Matrix (Fin r) (Fin m) ℤ),
    0 < γ → 0 < m → m ≤ n → Design n γ B →
    m ≤ (B.map (fun z => (z:ℚ))).rank + ⌈72/γ⌉₊

/-- The new parameters are actual vertices. Coefficients may use all old
generators and the selected vertices, with a separate denominator per row. -/
def RecoveryGoal : Prop :=
  ∀ {n m r d x : ℕ} {γ : ℝ} (B : Matrix (Fin r) (Fin m) ℤ)
    (C : Matrix (Fin r) (Fin d) ℤ) (v : Fin m → ℕ) (b : Fin d → ℕ),
    0 < γ → γ ≤ 1 → 0 < m → m ≤ n → 2^32 ≤ x → (2*n)^32 ≤ 2^x →
    12 ≤ γ*x → Design n γ B →
    (∀ i j, (B i j).natAbs ≤ 2^(x^114)) → (∀ i j, (C i j).natAbs ≤ 2^(x^114)) →
    (∀ i, (∑ j, B i j * (v j : ℤ)) = ∑ j, C i j * (b j : ℤ)) →
    ∃ I : Finset (Fin m), I.card ≤ ⌈72/γ⌉₊ ∧
      ∀ j, ∃ (q : ℕ) (a : Fin d → ℤ) (c : Fin m → ℤ),
        1 ≤ q ∧ q ≤ 2^(x^128) ∧ (∀ l, (a l).natAbs ≤ 2^(x^128)) ∧
        (∀ k, (c k).natAbs ≤ 2^(x^128)) ∧
        (q:ℤ) * (v j : ℤ) = (∑ l, a l * (b l : ℤ)) + ∑ k ∈ I, c k * (v k : ℤ)

end Height
