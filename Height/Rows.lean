module

public import Height.Core
public import Mathlib.MeasureTheory.Constructions.Pi

/-! Formal and actual phases. Divide the formal coordinates by their common
period M. Clear a common rational time scale so the orbit vector b is integral.
For comparing single extra speeds use the same scale for that speed. -/
@[expose] public section
namespace Height
open MeasureTheory Finset
noncomputable section
abbrev Torus (d : ℕ) := Fin d → UnitAddCircle
abbrev Vec (d : ℕ) := Fin d → ℤ
variable {d m : ℕ}

def size (a : Vec d) := univ.sup (fun i => (a i).natAbs)
def dot (a b : Vec d) : ℤ := ∑ i, a i * b i
def FreeTo (b : Vec d) (K : ℕ) : Prop :=
  ∀ a, size a ≤ K → dot a b = 0 → a = 0

structure Row (d : ℕ) where
  a : Vec d
  nz : a ≠ 0
  q : ℕ
  pos : 0 < q
  forbid : Set UnitAddCircle
  measurable : MeasurableSet forbid
  ends : Finset UnitAddCircle
  boundary : frontier forbid ⊆ (ends : Set UnitAddCircle)

def cost (R : Fin m → Row d) : ℕ :=
  1 + ∑ j, (R j).ends.card * size (R j).a
def phase (M : ℕ) (r : Row d) (x : Torus d) : UnitAddCircle :=
  (M / r.q) • (∑ i, r.a i • x i)
def formalSet (M : ℕ) (R : Fin m → Row d) : Set (Torus d) :=
  {x | ∀ j, phase M (R j) x ∉ (R j).forbid}
def orbit (b : Vec d) (t : UnitAddCircle) : Torus d := fun i => b i • t
def actualSet (b : Vec d) (M : ℕ) (R : Fin m → Row d) : Set UnitAddCircle :=
  orbit b ⁻¹' formalSet M R
def cutoff (R : Fin m → Row d) (μ : ℝ) : ℕ :=
  ⌈1000 * (d:ℝ)^2 * (cost R : ℝ) / μ^2⌉₊
def close (b : Vec d) (M : ℕ) (R : Fin m → Row d) (μ : ℝ) : Prop :=
  |volume.real (actualSet b M R) - volume.real (formalSet M R)| ≤ μ

/-- Lemma 4.1 in normalized coordinates. The bounds on x use integer powers. -/
def ComparisonGoal : Prop :=
  ∀ {n d m x M Q : ℕ} (b : Vec d) (R : Fin m → Row d) (μ : ℝ),
    1 ≤ n → 1 ≤ d → 1 ≤ Q → 1 ≤ M →
    2^32 ≤ x → d ≤ x → (2*n)^32 ≤ 2^x → Q ≤ 2^x →
    0 < μ → μ ≤ 1 → 1 ≤ μ * 2^x →
    (∀ j, (R j).q ∣ M ∧ (R j).q ≤ Q) →
    (univ.filter fun j => (R j).q ≠ 1).card ≤ 5*n →
    FreeTo b (cutoff R μ * Q^(x^110)) → close b M R μ

def MaskGoal : Prop :=
  ∀ {d m : ℕ} (b : Vec d) (R : Fin m → Row d) (μ : ℝ),
    1 ≤ d → 0 < μ → μ ≤ 1 → (∀ j, (R j).q = 1) →
    FreeTo b (cutoff R μ) → close b 1 R μ

/-- Lemma 4.2. Here n counts moving speeds and N = n+1. -/
def SingleGoal : Prop :=
  ∀ {d m n H : ℕ} (b : Vec d) (R : Fin m → Row d) (v : ℕ),
    1 ≤ d → 2000*d^2 ≤ n → 0 < v → (∀ j, (R j).q = 1) → cost R ≤ H →
    FreeTo b (H*n^25) →
    (∀ (a : ℕ) (c : Vec d), 1 ≤ a → a ≤ n^25 → size c ≤ H*n^25 →
      (a:ℤ) * v ≠ dot c b) →
    volume.real (actualSet b 1 R ∩ {t : UnitAddCircle | ‖v • t‖ ≤ 1/((n:ℝ)+1)}) ≤
      (2/((n:ℝ)+1)) * volume.real (actualSet b 1 R) + 3/(n:ℝ)^12

end
end Height
