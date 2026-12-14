module

public import LonelyRunner.ClassGraph
public import LonelyRunner.EdgeSeparation

@[expose] public section

namespace LonelyRunner
open Finset

/-- All data for the remaining small-prime classification, including zero-cancellation
budgets and the transfer of separation at incident edges. -/
structure RatioGeometry (G : SpeedEdges) (L R : Finset ℕ) (F : ℕ → ℕ × ℕ) (N : ℕ × ℕ → ℕ × ℕ) (U V S : ℝ) : Prop where
  subset : G ⊆ L ×ˢ R
  positive : ∀ x ∈ L ∪ R,0 < (F x).1 ∧ 0 < (F x).2
  rough : ∀ x ∈ L ∪ R,((F x).1=1 ∨ 1270 < (F x).1) ∧ ((F x).2=1 ∨ 1270 < (F x).2)
  small : ∀ z ∈ G,0 < (N z).1 ∧ 0 < (N z).2 ∧ (N z).1.Coprime (N z).2 ∧
    (∀ p ∈ (N z).1.primeFactors,p ≤ 1270) ∧ (∀ p ∈ (N z).2.primeFactors,p ≤ 1270)
  budget : ∀ z ∈ G,
    ((N z).1:ℝ)*(((F z.1).1:ℝ)*(F z.2).2) ≤ U ∧ ((N z).2:ℝ)*(((F z.1).2:ℝ)*(F z.2).1) ≤ V ∧
    ((N z).1:ℝ)*(N z).2*(((F z.1).1:ℝ)*(F z.1).2*(((F z.2).1:ℝ)*(F z.2).2)) ≤ S
  separation : ∀ z ∈ G,∀ z' ∈ G,z ≠ z' → ∀ b ≤ 109,quotientHeight (N z) (N z') ≤ 2^b →
    (z.1=z'.1 → 2^(109-b) < quotientHeight (F z.2) (F z'.2)) ∧
    (z.2=z'.2 → 2^(109-b) < quotientHeight (F z.1) (F z'.1))

theorem RatioGeometry.classGeometry {G L R F N U V S} (H : RatioGeometry G L R F N U V S)
    {E : SpeedEdges} (hE : E ⊆ G) {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (hc : ∀ z ∈ E,a ≤ (N z).1 ∧ b ≤ (N z).2 ∧ s ≤ ((N z).1:ℝ)*(N z).2) :
    ClassGeometry E L R F (U/a) (V/b) (S/s) := by
  refine ⟨hE.trans H.subset,H.positive,H.rough,?_⟩
  intro z hz
  obtain ⟨h1,h2,h3⟩ := H.budget z (hE hz); obtain ⟨ha',hb',hs'⟩ := hc z hz
  constructor
  · exact (le_div_iff₀ ha).mpr ((mul_comm _ _).le.trans ((mul_le_mul_of_nonneg_right ha' (by positivity)).trans h1))
  constructor
  · exact (le_div_iff₀ hb).mpr ((mul_comm _ _).le.trans ((mul_le_mul_of_nonneg_right hb' (by positivity)).trans h2))
  · exact (le_div_iff₀ hs).mpr ((mul_comm _ _).le.trans ((mul_le_mul_of_nonneg_right hs' (by positivity)).trans h3))

theorem RatioGeometry.classSeparation {G L R F N U V S} (H : RatioGeometry G L R F N U V S)
    {E : SpeedEdges} (hE : E ⊆ G) {b : ℕ} (hb : b ≤ 109)
    (hc : ∀ z ∈ E,∀ z' ∈ E,quotientHeight (N z) (N z') ≤ 2^b) :
    (∀ x,starSeparated (rowEdges E x) (fun z => F z.2) (109-b)) ∧
    (∀ y,starSeparated (colEdges E y) (fun z => F z.1) (109-b)) := by
  constructor
  · intro x z hz z' hz' hn; obtain ⟨he,hx⟩ := Finset.mem_filter.mp hz; obtain ⟨he',hx'⟩ := Finset.mem_filter.mp hz'
    exact (H.separation z (hE he) z' (hE he') hn b hb (hc z he z' he')).1 (hx.trans hx'.symm)
  · intro y z hz z' hz' hn; obtain ⟨he,hy⟩ := Finset.mem_filter.mp hz; obtain ⟨he',hy'⟩ := Finset.mem_filter.mp hz'
    exact (H.separation z (hE he) z' (hE he') hn b hb (hc z he z' he')).2 (hy.trans hy'.symm)

end LonelyRunner
