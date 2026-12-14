module

public import LonelyRunner.TypedStar
public import LonelyRunner.MatrixWeights
public import LonelyRunner.DistinctRow

@[expose] public section

namespace LonelyRunner
open Finset

abbrev SpeedEdges := Finset (ℕ × ℕ)
def rowEdges (E : SpeedEdges) (x : ℕ) := E.filter (fun z => z.1=x)
def colEdges (E : SpeedEdges) (y : ℕ) := E.filter (fun z => z.2=y)

def starSeparated (T : SpeedEdges) (F : ℕ × ℕ → ℕ × ℕ) (e : ℕ) : Prop :=
  ∀ i ∈ T,∀ j ∈ T,i ≠ j → 2^e < quotientHeight (F i) (F j)

/-- Coordinate and oriented-budget data shared by all edge classes. -/
structure ClassGeometry (E : SpeedEdges) (L R : Finset ℕ) (F : ℕ → ℕ × ℕ) (U V S : ℝ) : Prop where
  subset : E ⊆ L ×ˢ R
  positive : ∀ x ∈ L ∪ R,0 < (F x).1 ∧ 0 < (F x).2
  rough : ∀ x ∈ L ∪ R,((F x).1=1 ∨ 1270 < (F x).1) ∧ ((F x).2=1 ∨ 1270 < (F x).2)
  budget : ∀ z ∈ E,
    ((F z.1).1:ℝ)*(F z.2).2 ≤ U ∧ ((F z.1).2:ℝ)*(F z.2).1 ≤ V ∧
    (((F z.1).1:ℝ)*(F z.1).2)*(((F z.2).1:ℝ)*(F z.2).2) ≤ S

theorem ClassGeometry.row {E L R F U V S} (H : ClassGeometry E L R F U V S) (x : ℕ) {z : ℕ × ℕ} (h : z ∈ rowEdges E x) :
    z.2 ∈ L ∪ R ∧ (((F x).1:ℝ)*(F z.2).2 ≤ U ∧ ((F x).2:ℝ)*(F z.2).1 ≤ V ∧
      (((F x).1:ℝ)*(F x).2)*(((F z.2).1:ℝ)*(F z.2).2) ≤ S) := by
  obtain ⟨he,hx⟩ := Finset.mem_filter.mp h
  exact ⟨Finset.mem_union_right L (Finset.mem_product.mp (H.subset he)).2, hx ▸ H.budget z he⟩

theorem ClassGeometry.col {E L R F U V S} (H : ClassGeometry E L R F U V S) (y : ℕ) {z : ℕ × ℕ} (h : z ∈ colEdges E y) :
    z.1 ∈ L ∪ R ∧ (((F y).1:ℝ)*(F z.1).2 ≤ V ∧ ((F y).2:ℝ)*(F z.1).1 ≤ U ∧
      (((F y).1:ℝ)*(F y).2)*(((F z.1).1:ℝ)*(F z.1).2) ≤ S) := by
  obtain ⟨he,hy⟩ := Finset.mem_filter.mp h
  obtain ⟨h₁,h₂,h₃⟩ := H.budget z he
  subst y
  exact ⟨Finset.mem_union_left R (Finset.mem_product.mp (H.subset he)).1,by simpa only [mul_comm] using h₂,
    by simpa only [mul_comm] using h₁,by simpa only [mul_comm] using h₃⟩

private theorem edge_card_of_schur {E : SpeedEdges} {L R : Finset ℕ} {D : ℝ} (hD : 0 ≤ D)
    (H : (E.card:ℝ)^2 ≤ D^2*L.card*R.card) : (E.card:ℝ) ≤ D*Real.sqrt ((L.card:ℝ)*R.card) := by
  apply (sq_le_sq₀ (Nat.cast_nonneg _) (mul_nonneg hD (Real.sqrt_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt (by positivity)]; linarith only [H]

private theorem vertexWeight_pos {p : ℕ × ℕ} (h : 0 < p.1 ∧ 0 < p.2) : 0 < vertexWeight p := by
  have hc : (0:ℝ) < p.1 := by exact_mod_cast h.1
  have hd : (0:ℝ) < p.2 := by exact_mod_cast h.2
  unfold vertexWeight; positivity

/-- Adjacency bound for one separated nonunit class. -/
theorem separated_class_count {E L R F U V S} (H : ClassGeometry E L R F U V S)
    {e : ℕ} (he : e=53 ∨ e=87) (hU : 0 < U) (hV : 0 < V) (hS : 0 < S)
    {a b : ℝ} (ha : axisDensity e ≤ a) (hb : interiorDensity e ≤ b)
    (hsL : ∀ x ∈ L,starSeparated (rowEdges E x) (fun z => F z.2) e)
    (hsR : ∀ y ∈ R,starSeparated (colEdges E y) (fun z => F z.1) e)
    (hn : ∀ z ∈ E,F z.1≠(1,1) ∧ F z.2≠(1,1)) :
    (E.card:ℝ) ≤ separatedNorm (U*V/S) a b*Real.sqrt S*Real.sqrt ((L.card:ℝ)*R.card) := by
  let D := separatedNorm (U*V/S) a b
  obtain ⟨hD,_,A,I,hA,hI,hr₁,hr₂⟩ := separated_weights ((axisDensity_pos e).trans_le ha) ((interiorDensity_pos e).trans_le hb) (div_pos (mul_pos hU hV) hS)
  have hD' : 0 ≤ D*Real.sqrt S := mul_nonneg ((by have := (axisDensity_pos e).trans_le ha; positivity : 0 ≤ 2*a).trans hD) (Real.sqrt_nonneg _)
  have hp (x : ℕ) (hx : x ∈ L ∪ R) : 0 < typedWeight A I (F x) := by
    unfold typedWeight; split <;> apply mul_pos _ (vertexWeight_pos (H.positive x hx)) <;> assumption
  apply edge_card_of_schur hD'
  apply schur_edge_count L R E H.subset (fun x => typedWeight A I (F x)) (fun y => typedWeight A I (F y))
    (fun x hx => hp x (mem_union_left R hx)) (fun y hy => hp y (mem_union_right L hy)) hD'
  · intro x hx
    apply typed_star_row (rowEdges E x) (fun z => F z.2) (F x) he (fun z hz => H.rough _ (H.row x hz).1) (hsL x hx)
      (fun z hz => (hn z (Finset.mem_filter.mp hz).1).2) (H.positive x (mem_union_left R hx)) hU hV hS ha hb hA.le hI.le hr₁ hr₂
      (fun _ hz => (H.row x hz).2)
  · intro y hy
    apply typed_star_row (colEdges E y) (fun z => F z.1) (F y) he (fun z hz => H.rough _ (H.col y hz).1) (hsR y hy)
      (fun z hz => (hn z (Finset.mem_filter.mp hz).1).1) (H.positive y (mem_union_right L hy)) hV hU hS ha hb hA.le hI.le
      (by simpa only [mul_comm V U] using hr₁) (by simpa only [mul_comm V U] using hr₂) (fun _ hz => (H.col y hz).2)

/-- Preliminary edge count in the same class, with units included. -/
theorem inclusive_class_count {E L R F U V S} (H : ClassGeometry E L R F U V S)
    {e : ℕ} (he : e=53 ∨ e=87) (hU : 0 < U) (hV : 0 < V) (hS : 0 < S)
    {a b : ℝ} (ha : axisDensity e ≤ a) (hb : interiorDensity e ≤ b)
    (hsL : ∀ x ∈ L,starSeparated (rowEdges E x) (fun z => F z.2) e)
    (hsR : ∀ y ∈ R,starSeparated (colEdges E y) (fun z => F z.1) e) :
    (E.card:ℝ) ≤ (1+4*a+b*boxKernel (U*V/S))*Real.sqrt S*Real.sqrt ((L.card:ℝ)*R.card) := by
  let D := 1+4*a+b*boxKernel (U*V/S)
  have hD : 0 ≤ D*Real.sqrt S := by
    have := (axisDensity_pos e).trans_le ha; have := (interiorDensity_pos e).trans_le hb; have := boxKernel_nonneg (U*V/S)
    dsimp [D]; positivity
  apply edge_card_of_schur hD
  apply schur_edge_count L R E H.subset (fun x => vertexWeight (F x)) (fun y => vertexWeight (F y))
    (fun x hx => vertexWeight_pos (H.positive _ (mem_union_left R hx))) (fun y hy => vertexWeight_pos (H.positive _ (mem_union_right L hy))) hD
  · intro x hx
    exact inclusive_star_row (rowEdges E x) (fun z => F z.2) (F x) he (fun z hz => H.rough _ (H.row x hz).1) (hsL x hx)
      (H.positive _ (mem_union_left R hx)) hU hV hS ha hb (fun _ hz => (H.row x hz).2)
  · intro y hy
    change (∑ z ∈ colEdges E y, vertexWeight (F z.1)) ≤ (1+4*a+b*boxKernel (U*V/S))*Real.sqrt S*vertexWeight (F y)
    simpa only [mul_comm V U] using inclusive_star_row (colEdges E y) (fun z => F z.1) (F y) he (fun z hz => H.rough _ (H.col y hz).1) (hsR y hy)
      (H.positive _ (mem_union_right L hy)) hV hU hS ha hb (fun _ hz => (H.col y hz).2)

/-- The budget for a coarse class of pairwise distinct rough coordinates, including units. -/
theorem distinct_class_count {E L R F U V S} (H : ClassGeometry E L R F U V S)
    (hU : 0 < U) (hV : 0 < V) (hS : 0 < S)
    (hsL : ∀ x ∈ L,Set.InjOn (fun z : ℕ × ℕ => F z.2) (rowEdges E x:Set (ℕ × ℕ)))
    (hsR : ∀ y ∈ R,Set.InjOn (fun z : ℕ × ℕ => F z.1) (colEdges E y:Set (ℕ × ℕ))) :
    (E.card:ℝ) ≤ boxKernel (U*V/S)*Real.sqrt S*Real.sqrt ((L.card:ℝ)*R.card) := by
  have hD := mul_nonneg (boxKernel_nonneg (U*V/S)) (Real.sqrt_nonneg S)
  apply edge_card_of_schur hD
  apply schur_edge_count L R E H.subset (fun x => vertexWeight (F x)) (fun y => vertexWeight (F y))
    (fun x hx => vertexWeight_pos (H.positive _ (mem_union_left R hx))) (fun y hy => vertexWeight_pos (H.positive _ (mem_union_right L hy))) hD
  · intro x hx
    obtain ⟨hc,hd⟩ := H.positive x (mem_union_left R hx)
    have h := distinct_fraction_row (rowEdges E x) (fun z => F z.2) (fun _ hz => H.positive _ (H.row x hz).1)
      (hsL x hx) hU hV hS (by exact_mod_cast hc) (by exact_mod_cast hd) (fun _ hz => (H.row x hz).2)
    apply h.trans_eq; rw [Real.sqrt_div hS.le]; unfold vertexWeight; ring
  · intro y hy
    obtain ⟨hc,hd⟩ := H.positive y (mem_union_right L hy)
    have h := distinct_fraction_row (colEdges E y) (fun z => F z.1) (fun _ hz => H.positive _ (H.col y hz).1)
      (hsR y hy) hV hU hS (by exact_mod_cast hc) (by exact_mod_cast hd) (fun _ hz => (H.col y hz).2)
    apply h.trans_eq; rw [Real.sqrt_div hS.le,mul_comm V U]; unfold vertexWeight; ring

end LonelyRunner
