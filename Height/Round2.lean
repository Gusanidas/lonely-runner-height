module

public import Height.Contracts
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Interfaces for §§4.3, 5 and 6.1. The model parameters are symbolic.
No hypothesis in these targets is a proof constant. -/
@[expose] public section
noncomputable section
namespace Height
open MeasureTheory Finset
open scoped Classical

def direction {d : ℕ} (a : Vec d) (x : Torus d) : UnitAddCircle :=
  ∑ i, a i • x i

def transverse {d : ℕ} (a b : Vec d) : Prop :=
  ∃ i j, a i * b j ≠ a j * b i

/-- Lemma 4.3 in lower bound form. Take z equal to the smaller slack when positive.
Each row here is already a single group of parallel rows. -/
def StripGoal : Prop :=
  ∀ {d m : ℕ} (R : Fin m → Row d) (z : ℝ),
    (∀ i, (R i).q = 1) →
    (∀ i j, i ≠ j → transverse (R i).a (R j).a) →
    0 ≤ z → (∀ i, volume.real (R i).forbid ≤ 1-z) →
    (∑ i, volume.real (R i).forbid) ≤ 2*(1-z) →
    z^2 ≤ volume.real (formalSet 1 R)

namespace Model

def alpha : ℝ := 1/10000
def eta (β : ℝ) := 100000000 * β
def dim (β : ℝ) (J : ℕ) := 720000 + J * ⌈72/β⌉₊
def cap (β : ℝ) (J X : ℕ) := X ^ (128 ^ (dim β J + J + 1))

/-- Uniform slack for the intermediate model proposition, with ρ = 2η. -/
structure Params (n X J : ℕ) (β : ℝ) : Prop where
  beta : 0 < β
  small : eta β ≤ 1/100
  rounds : 1 ≤ β * J
  scale : 2^32 ≤ X
  length : (2*n)^32 ≤ 2^X
  room : dim β J + 3 ≤ X
  betaX : 12 ≤ β * X
  large : 2^32 ≤ n
  betan : 1 ≤ β * n

def Represents {d : ℕ} (B : Speeds) (b : Vec d) (x : ℕ) : Prop :=
  (∀ i, ∃ v ∈ B, b i = (v:ℤ)) ∧
  ∀ v ∈ B, ∃ (a : Vec d) (q : ℕ), 1 ≤ q ∧ q ≤ 2^x ∧ size a ≤ 2^x ∧
    (q:ℤ) * v = dot a b

def Exceptional {d : ℕ} (b : Vec d) (x : ℕ) (I : Speeds) : Prop :=
  ∃ (h : ℕ → ℤ) (c : Vec d), (∃ v ∈ I, h v ≠ 0) ∧
    (∀ v ∈ I, (h v).natAbs ≤ 2^(x^114)) ∧ size c ≤ 2^(x^114) ∧
    (∑ v ∈ I, h v * (v:ℤ)) = dot c b

def Rich {d : ℕ} (b : Vec d) (x n : ℕ) (U : Speeds) (γ : ℝ) : Prop :=
  ∀ P : Finset Speeds, (∀ e ∈ P, e ⊆ U ∧ e.card = 2) →
    (∀ I ⊆ U, 2 ≤ I.card → I.card ≤ 3 → Exceptional b x I → ∃ e ∈ P, e ⊆ I) →
    γ * (n:ℝ)^2 < P.card

def singles {d : ℕ} (b : Vec d) (x : ℕ) (W : Speeds) :=
  W.filter fun v => Exceptional b x {v}

/-- The analytic part of §5 ends at the two density contradictions. -/
def DensityGoal : Prop :=
  ∀ {n X J x d : ℕ} {β : ℝ} {V B : Speeds} (b : Vec d),
    Params n X J β → Valid (n+1) V → WeakCover (n+1) V →
    B ⊆ V → Represents B b x → d ≤ dim β J → X ≤ x → FreeTo b (2^(x^114)) →
    (B = ∅ → Rich b x n V alpha) ∧
    (alpha * n ≤ B.card → eta β < avoidance (n+1) B →
      let A := singles b x (V \ B)
      10 * β * n ≤ A.card ∨ Rich b x n ((V \ B) \ A) β)

def block (N : ℕ) := {t : UnitAddCircle | ‖t‖ ≤ 1/(N:ℝ)}

/-- Proposition 5.1 with the same witness rows for the identities and the measure. -/
def ModelGoal : Prop :=
  ∀ {n X J : ℕ} {β : ℝ} {V : Speeds},
    Params n X J β → Valid (n+1) V → WeakCover (n+1) V →
    ∃ (B : Speeds) (d M : ℕ) (b : Vec d) (v : Fin B.card ≃ ↥B) (R : Fin B.card → Row d),
      B.Nonempty ∧ B ⊆ V ∧ 1 ≤ d ∧ d ≤ dim β J ∧ 1 ≤ M ∧
      (∀ i, ∃ u ∈ B, b i = (u:ℤ)) ∧
      (∀ i, (R i).q ∣ M ∧ (R i).q ≤ 2^(cap β J X) ∧ size (R i).a ≤ 2^(cap β J X) ∧
        ((R i).q:ℤ) * ((v i).val:ℤ) = dot (R i).a b ∧ (R i).forbid = block (n+1)) ∧
      volume.real (formalSet M R) ≤ 2 * eta β

end Model

namespace Translation

def reduced {d : ℕ} (r : Row d) : Prop :=
  Nat.Coprime r.q (univ.gcd (fun i => (r.a i).natAbs))

def pairs {m : ℕ} (q : Fin m → ℕ) : ℕ :=
  (univ.filter fun ij : Fin m × Fin m => 1 < Nat.gcd (q ij.1) (q ij.2)).card

/-- Uniform sum on the q possible residues of the primitive phase. -/
def density (N q : ℕ) (t : UnitAddCircle) : ℝ :=
  ((univ.filter fun j : Fin q =>
    ‖t + (((j.val:ℝ) / q : ℝ) : UnitAddCircle)‖ ≤ 1/(N:ℝ)).card:ℝ) / q

def Z {d : ℕ} (N M : ℕ) (r : Row d) (x : Torus d) : ℝ :=
  density N r.q (phase M r x)

def Invariant {d : ℕ} (M : ℕ) (E : Set (Torus d)) : Prop :=
  ∀ x y, M • y = (0 : Torus d) → (x+y ∈ E ↔ x ∈ E)

/-- Lemma 6.1. The event E may include temporary restrictions. -/
def ShiftGoal : Prop :=
  ∀ {N M d m : ℕ} (R : Fin m → Row d) (E : Set (Torus d)),
    4 ≤ N → 1 ≤ M →
    (∀ i, 1 < (R i).q ∧ (R i).q ∣ M ∧ reduced (R i) ∧ (R i).forbid = Model.block N) →
    MeasurableSet E → Invariant M E →
    (∫ x in E, Real.exp (-3 * ∑ i, Z N M (R i) x)) -
        9/2 * (2/(N:ℝ))^2 * pairs (fun i => (R i).q) ≤
      volume.real (E ∩ formalSet M R)

def MeanGoal : Prop :=
  ∀ {N M d : ℕ} (r : Row d), 4 ≤ N → 1 ≤ M → r.q ∣ M →
    Measurable (Z N M r) ∧ (∀ x, 0 ≤ Z N M r x ∧ Z N M r x ≤ 1) ∧
    (∀ x y, M • y = (0 : Torus d) → Z N M r (x+y) = Z N M r x) ∧
    (∫ x, Z N M r x) = 2/(N:ℝ)

end Translation

def Task5 : Prop := StripGoal
def Task6 : Prop := Model.DensityGoal
def Task7 : Prop := Model.DensityGoal → Model.ModelGoal
def Task8 : Prop := Translation.ShiftGoal ∧ Translation.MeanGoal

end Height
