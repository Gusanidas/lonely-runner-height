module

public import Height.Task1.Slack

@[expose] public section

namespace Height.Work1
open Finset LonelyRunner.FirstFailure.ThreeSpeed
noncomputable section

def squareList (W : Speeds) := initials (W.orderEmbOfFin rfl)

lemma square_cost (W : Speeds) : (squareList W).card ≤ W.card^2 := initial_cost _

lemma square_pos {W : Speeds} (hw : Positive W) : Positive (squareList W) :=
  fun _ h => (initial_form (v := W.orderEmbOfFin rfl)
    (fun i => hw _ (orderEmbOfFin_mem ..)) (W.orderEmbOfFin rfl).injective
    (by decide : 0 < 1) h).1

def error (N t : ℝ) (v : ℕ) := N * |(v:ℝ)*t - round ((v:ℝ)*t)|

structure Separated (W : Speeds) (x : ℕ → ℝ) : Prop where
  gt : ∀ u ∈ W, 1 < x u
  gap : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → 1 < |x u - x v|

lemma square_separated {N t : ℝ} {W : Speeds} (hn : 0 < N)
    (pass : Pass (squareList W) N t) : Separated W (error N t) := by
  let v := W.orderEmbOfFin rfl
  have h := separated (v := v) hn pass id Function.injective_id
    (fun i => round ((v i:ℝ)*t))
  simp only [err, id_eq, Int.cast_natCast,abs_mul,abs_of_pos hn] at h
  have rep (u) (hu : u ∈ W) : ∃ i, v i = u :=
    show u ∈ Set.range v by rw [show Set.range v = W by simp [v]]; exact hu
  constructor
  · intro u hu
    obtain ⟨i,rfl⟩ := rep u hu
    exact h.1 i
  · intro u hu w hw ne
    obtain ⟨i,rfl⟩ := rep u hu
    obtain ⟨j,rfl⟩ := rep w hw
    exact h.2 i j (fun e => ne (congrArg v e))

/-- Use cells numbered from one. Points exactly at an upper endpoint
are included, and arbitrary ties in the nearest integer are allowed. -/
lemma Separated.count {W A : Speeds} {x : ℕ → ℝ} (h : Separated W x)
    (sub : A ⊆ W) {d : ℕ} (bound : ∀ u ∈ A, x u ≤ d) : A.card ≤ d := by
  have map (u) (hu : u ∈ A) : ⌊x u⌋₊ ∈ Icc 1 d :=
    mem_Icc.mpr ⟨Nat.le_floor (by simpa using (h.gt u (sub hu)).le),
      Nat.floor_le_of_le (bound u hu)⟩
  have inj : Set.InjOn (fun u => ⌊x u⌋₊) ↑A := by
    intro u hu v hv e
    by_contra ne
    have h1 := Nat.floor_le (show 0 ≤ x u by linarith [h.gt u (sub hu)])
    have h2 := Nat.floor_le (show 0 ≤ x v by linarith [h.gt v (sub hv)])
    change ⌊x u⌋₊ = ⌊x v⌋₊ at e
    have a := Nat.lt_floor_add_one (x u)
    have b := Nat.lt_floor_add_one (x v)
    rw [e] at h1 a
    rcases lt_abs.mp (h.gap u (sub hu) v (sub hv) ne) with s|s <;> linarith
  simpa using card_le_card_of_injOn _ (fun u hu => map u hu) inj

end
end Height.Work1
