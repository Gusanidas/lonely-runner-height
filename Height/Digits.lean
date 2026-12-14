module

public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Interface between the Boolean (task 4) and Fourier (task 2) proofs.
Digits carry exact uniform counting measure, with no powers-of-two restriction. -/
@[expose] public section
namespace Height
noncomputable section
variable {ι : Type} {q : ι → ℕ}

abbrev Word {ι : Type} (q : ι → ℕ) := ∀ i, Fin (q i)

def Reads {α : Type} (J : Finset ι) (f : Word q → α) : Prop :=
  ∀ u v, (∀ i ∈ J, u i = v i) → f u = f v

def sparse (q : ι → ℕ) (r : ℕ) : Submodule ℝ (Word q → ℝ) :=
  Submodule.span ℝ {f : Word q → ℝ | ∃ J : Finset ι, J.card ≤ r ∧ Reads J f}

/-- A conjunction of local tests admits two pointwise bounds. The sum is
unnormalized, so the *mean* gap is at most μ/8. Constant tests are allowed. -/
def DigitGoal : Prop :=
  ∀ (x : ℕ) (μ : ℝ), 2^32 ≤ x → 0 < μ → μ ≤ 1 → 1 ≤ μ * 2^x →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (q : ι → ℕ),
    Fintype.card ι ≤ 2^x → (∀ i, 0 < q i ∧ q i ≤ 2^x) →
  ∀ (m : ℕ) (test : Fin m → Word q → Bool), m ≤ 2^x →
    (∀ j, ∃ J : Finset ι, J.card ≤ x * (x+1) ∧ Reads J (test j)) →
    ∃ L ∈ sparse q (x^110), ∃ U ∈ sparse q (x^110),
      (∀ w, L w ≤ (if ∀ j, test j w = true then (1:ℝ) else 0) ∧
        (if ∀ j, test j w = true then (1:ℝ) else 0) ≤ U w) ∧
      (∑ w : Word q, (U w - L w)) ≤ μ / 8 * Fintype.card (Word q)

end
end Height
