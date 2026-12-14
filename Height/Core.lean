module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Integer speeds, unit-circle conventions, and the common targets.
Every name ending in Goal denotes a proposition. It is not a proof. -/
@[expose] public section
namespace Height
open MeasureTheory
noncomputable section

abbrev Speeds := Finset ℕ
def Positive (V : Speeds) : Prop := ∀ v ∈ V, 0 < v
def Valid (N : ℕ) (V : Speeds) : Prop := Positive V ∧ V.card + 1 = N
def topSpeed (V : Speeds) : ℕ := V.sup id
def divisor (V : Speeds) : ℕ := V.gcd id
def height (V : Speeds) : ℝ := (topSpeed V : ℝ) / divisor V
def phi (n : ℕ) : ℝ :=
  (n : ℝ) ^ (2/3 : ℝ) * (Real.log (2*(n:ℝ))) ^ (4/3 : ℝ)
def Safe (N : ℕ) (V : Speeds) : Prop :=
  ∃ t : UnitAddCircle, ∀ v ∈ V, 1/(N:ℝ) ≤ ‖v • t‖
def WeakCover (N : ℕ) (V : Speeds) : Prop :=
  ∀ t : UnitAddCircle, ∃ v ∈ V, ‖v • t‖ ≤ 1/(N:ℝ)
def avoidance (N : ℕ) (V : Speeds) : ℝ :=
  volume.real {t : UnitAddCircle | ∀ v ∈ V, 1/(N:ℝ) < ‖v • t‖}
def LR (N : ℕ) : Prop := ∀ V, Valid N V → Safe N V

/-- Every smaller set containing S is allowed to contain new speeds. -/
def Restricted (V S : Speeds) : Prop :=
  ∀ W : Speeds, Positive W → S ⊆ W → W.card < V.card → Safe (W.card+1) W
def missing (V S : Speeds) : ℕ := (V \ S).card

structure GrowthInput (σ : ℝ) (N : ℕ) (V S : Speeds) : Prop where
  large : (1000 / σ)^2 ≤ N
  valid : Valid N V
  cover : WeakCover N V
  subset : S ⊆ V
  nonempty : S.Nonempty
  deficit : 1 ≤ missing V S
  margin : (missing V S : ℝ) ≤ (1 - σ) * N / 2
  smaller : Restricted V S

def MaxGoal (σ : ℝ) : Prop :=
  ∀ N V S, GrowthInput σ N V S →
    Real.log ((topSpeed V : ℝ) / topSpeed S) ≤
      (60 / σ) * Real.sqrt (missing V S) * Real.log N
def GcdGoal (σ C : ℝ) : Prop :=
  ∀ N V S, GrowthInput σ N V S →
    Real.log ((divisor S : ℝ) / divisor V) ≤ C * phi (missing V S)

/-- Proposition 1.4, specialized to rational margins for effective constants.
The coefficient is a separate function supplied by the proof. -/
def GrowthGoal (cg : ℚ → ℚ) : Prop :=
  ∀ σ : ℚ, 0 < σ → σ < 1 → 0 < cg σ ∧ MaxGoal σ ∧ GcdGoal σ (cg σ)

def UyarGoal : Prop :=
  ∀ (V : Speeds), Positive V → ∀ N : ℕ, 4 ≤ N → avoidance N V ≤ 1/2^119 →
    (1/2 + 1/2^119 : ℝ) * N < V.card

def MajorityGoal (N₀ : ℕ) : Prop :=
  ∀ N V, N₀ ≤ N → Valid N V → WeakCover N V →
    ∃ S : Speeds, S ⊆ V ∧ (1/2 + 1/2^119 : ℝ) * N < S.card ∧
      Real.log (height S) ≤ Real.sqrt N

/-- Both parts of Theorem 1.1, with the constant and onset explicit. -/
def HeightGoal (C : ℚ) (N₀ : ℕ) : Prop :=
  0 < C ∧ 2 ≤ N₀ ∧
  (∀ N V, N₀ ≤ N → Valid N V → (∀ j, 2 ≤ j → j < N → LR j) →
    WeakCover N V → Real.log (height V) ≤ (C:ℝ) * phi N) ∧
  (∀ N V, 2*N₀ ≤ N → Valid N V → ¬ Safe N V →
    ∃ M U, N < 2*M ∧ M ≤ N ∧ Valid M U ∧ ¬ Safe M U ∧
      N < 2*(V ∩ U).card ∧ Real.log (height U) ≤ ((C:ℝ)+1) * phi M)

end
end Height
