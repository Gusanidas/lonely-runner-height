module

public import Height.Assembly.Removal

@[expose] public section

/-! The interfaces for the four parts of denominator removal (§6).
All generators in an integral system share a positive denominator L.
The stored generator vector b has integral entries. A speed v has phase
L v t on the orbit b t. After division by D replace L by D L. -/
namespace Height
namespace Removal
open MeasureTheory Finset Translation Schedule
noncomputable section

def theta : ℝ := 1 / 2^119
def fraction (n k : ℕ) : ℝ := (k:ℝ) / ((n:ℝ)+1)

structure Masks (d : ℕ) where
  m : ℕ
  rows : Fin m → Row d
  integral : ∀ i, (rows i).q = 1

def Masks.empty (d : ℕ) : Masks d := ⟨0,Fin.elim0,fun i => Fin.elim0 i⟩

def Masks.width {d : ℕ} (P : Masks d) : ℝ :=
  ∑ i, volume.real (P.rows i).forbid

def Masks.cost {d : ℕ} (P : Masks d) : ℕ :=
  ∑ i, (P.rows i).ends.card * size (P.rows i).a

/-- The exact speed set is separate from the temporary masks. -/
structure State (n : ℕ) (V : Speeds) where
  d : ℕ
  dimPos : 1 ≤ d
  b : Vec d
  L : ℕ
  pos : 0 < L
  B : Speeds
  nonempty : B.Nonempty
  sub : B ⊆ V
  a : ↥B → Vec d
  nz : ∀ i, a i ≠ 0
  eqn : ∀ i, (L:ℤ) * (i.val:ℤ) = dot (a i) b
  aux : Masks d

def ordinary {d : ℕ} {B : Speeds} (n : ℕ) (a : ↥B → Vec d) : Set (Torus d) :=
  {x | ∀ i, direction (a i) x ∉ Model.block (n+1)}

namespace State
variable {n : ℕ} {V : Speeds} (s : State n V)

def clear : State n V := {s with aux := Masks.empty s.d}
def cost : ℕ := 1 + (∑ i, 2 * size (s.a i)) + s.aux.cost
def deficit : ℕ := missing V s.B
def event : Set (Torus s.d) := ordinary (B := s.B) n s.a ∩ formalSet 1 s.aux.rows
def formal : ℝ := volume.real s.event
def actual : ℝ := volume.real (orbit s.b ⁻¹' s.event)

/-- A slightly larger cutoff than Rₙ in (6.2), already covered by Updates.eliminate. -/
def clean (X h : ℕ) : Prop := FreeTo s.b (2^(h+X^128))
end State

def Found (n : ℕ) (V : Speeds) (h : ℕ) : Prop :=
  ∃ S : Speeds, S ⊆ V ∧ avoidance (n+1) S ≤ theta ∧ height S ≤ (2:ℝ)^h

/-- A single operation shared by initialization and ordinary updates.
The input rows may be unreduced. Fixed rows keep their speed labels.
Only the residual rows need to be passed to the translation lemma. -/
def SplitGoal : Prop :=
  ∀ {n d M L k P W Q T : ℕ} {B : Speeds} {δ : ℝ}
    (b : Vec d) (v : Fin B.card ≃ ↥B) (R : Fin B.card → Row d),
    0 < M → 0 < L → Positive B → B.card ≤ k → 0 < k → 0 < P →
    Q ≤ 2^P → 0 < δ → 1 ≤ δ*T →
    (∀ i, (R i).q ∣ M ∧ (R i).q ≤ Q ∧ size (R i).a ≤ W ∧
      ((R i).q:ℤ) * ((L:ℤ) * ((v i).val:ℤ)) = dot (R i).a b ∧
      (R i).forbid = Model.block (n+1)) →
    ∃ (D : ℕ) (F : Speeds) (a : ↥F → Vec d) (m : ℕ) (U : Fin m → Row d),
      0 < D ∧ D ∣ M ∧ D ≤ 2^(T*P^2) ∧ F ⊆ B ∧
      (∀ i, a i ≠ 0 ∧ size (a i) ≤ D*W ∧
        ((D*L:ℕ):ℤ) * (i.val:ℤ) = dot (a i) b) ∧
      m ≤ k ∧ (∀ i, 1 < (U i).q ∧ (U i).q ∣ M/D ∧ (U i).q ≤ Q ∧
        reduced (U i) ∧ size (U i).a ≤ D*W ∧ (U i).forbid = Model.block (n+1)) ∧
      (pairs (fun i => (U i).q):ℝ) ≤ δ * (k:ℝ)^2 ∧
      formalSet M R =
        ((fun x : Torus d => (M/D) • x) ⁻¹' ordinary (B := F) n a) ∩ formalSet (M/D) U

/-- U is the integer reciprocal of u₀. Keeping it symbolic avoids evaluating
the tower when using the result at J₀ and K₀. -/
def InitialGoal : Prop :=
  ∀ {U J K n : ℕ} {V : Speeds}, 0 < U → J = rounds U → Admissible J K →
    K^4 ≤ n → Valid (n+1) V →
  ∀ (B : Speeds) (d M : ℕ) (b : Vec d) (v : Fin B.card ≃ ↥B) (R : Fin B.card → Row d),
    B.Nonempty → B ⊆ V → 1 ≤ d → d ≤ Model.dim (beta J) J → 1 ≤ M →
    (∀ i, ∃ u ∈ B, b i = (u:ℤ)) →
    (∀ i, (R i).q ∣ M ∧ (R i).q ≤ 2^(Model.cap (beta J) J (scale K n)) ∧
      size (R i).a ≤ 2^(Model.cap (beta J) J (scale K n)) ∧
      ((R i).q:ℤ) * ((v i).val:ℤ) = dot (R i).a b ∧ (R i).forbid = Model.block (n+1)) →
    volume.real (formalSet M R) ≤ 2 * Model.eta (beta J) →
    ∃ s : State n V, s.d ≤ dimension J ∧ s.aux.m = 0 ∧
      s.cost ≤ 2^(initial J (scale K n)) ∧ s.formal ≤ (1/(U:ℝ))^2/8

/-- A parallel class succeeds, or the strip lemma applies after paying for
all auxiliary masks. This applies even when no generator test has passed. -/
def ExtractionGoal : Prop :=
  ∀ {n h : ℕ} {V : Speeds} (s : State n V) (z : ℝ),
    3 ≤ n → Valid (n+1) V → s.cost ≤ 2^h → 0 ≤ z →
    z + s.aux.width ≤ theta →
    2 * (s.B.card:ℝ) / ((n:ℝ)+1) + s.aux.width ≤ 2*(1-z) →
    Found n V h ∨ z^2 ≤ s.formal

/-- Mask construction for one family of moving rows.
Its exceptional set is measured on the original period M. -/
def TemporaryGoal : Prop :=
  ∀ {n M d m Q W : ℕ} (R : Fin m → Row d) (u : ℝ),
    3 ≤ n → 0 < M → 0 ≤ u → (m:ℝ) ≤ u*((n:ℝ)+1) →
    (∀ i, 1 < (R i).q ∧ (R i).q ∣ M ∧ (R i).q ≤ Q ∧
      reduced (R i) ∧ size (R i).a ≤ W ∧ (R i).forbid = Model.block (n+1)) →
    ∃ P : Masks d, P.width ≤ 2*u/1000 ∧ P.cost ≤ 4*m*Q*W ∧
      volume.real {x ∈ formalSet M P.rows | 2000 < ∑ i, Z (n+1) M (R i) x} ≤ 2*u^2/1000^2

/-- Only local numeric assumptions for comparison, independent of the tower. -/
structure Room (n X d : ℕ) : Prop where
  large : 2^32 ≤ n
  scale : 2^32 ≤ X
  length : 32 * Nat.clog 2 (2*n) ≤ X
  dim : d ≤ X
  square : 2000*d^2 ≤ n

def CloseGoal : Prop :=
  ∀ {n X h : ℕ} {V : Speeds} (s : State n V),
    Room n X s.d → s.cost ≤ 2^h → s.clean X h →
    |s.actual - s.formal| ≤ 1/(n:ℝ)^12

/-- k is fixed for the whole stage. If the new state is singular, it will
be eliminated before comparison. The new cost and width bounds always hold. -/
def UpdateGoal : Prop :=
  ∀ {n X h k : ℕ} {V : Speeds} {A : ℝ} (s : State n V),
    Room n X s.d → Valid (n+1) V → WeakCover (n+1) V →
    1 ≤ A → Real.exp 6000 ≤ A → 100*A ≤ n → 1000000*A ≤ X →
    1 ≤ k → k ≤ n → s.deficit ≤ k → s.cost ≤ 2^h → s.clean X h →
    ∃ t : State n V, t.d = s.d ∧ s.B ⊆ t.B ∧ t.cost ≤ 2^(h + X^6) ∧
      t.aux.width ≤ s.aux.width + 2 * fraction n k / 1000 ∧
      (t.clean X (h + X^6) →
        t.actual ≤ 2*A*fraction n k*s.actual + (fraction n k)^2/10000)

end
end Removal

def Task9 : Prop := Removal.SplitGoal ∧ Removal.InitialGoal
def Task10 : Prop := Removal.ExtractionGoal ∧ Removal.TemporaryGoal
def Task11 : Prop := Removal.CloseGoal ∧
  (Removal.SplitGoal → Removal.TemporaryGoal → Removal.UpdateGoal)
def Task12 : Prop := Task9 → Task10 → Task11 → RemovalGoal Schedule.J₀ Schedule.K₀

end Height
