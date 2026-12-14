module

public import LonelyRunner.AxisRows
public import LonelyRunner.StarCoordinates

@[expose] public section

open Finset
namespace LonelyRunner

def isAxis (p : ℕ × ℕ) : Prop := p.1=1 ∨ p.2=1
instance (p : ℕ × ℕ) : Decidable (isAxis p) := by unfold isAxis; infer_instance

noncomputable def vertexWeight (p : ℕ × ℕ) := 1/Real.sqrt ((p.1:ℝ)*p.2)

def axesOf {ι : Type*} (T : Finset ι) (F : ι → ℕ × ℕ) := T.filter (fun i => isAxis (F i) ∧ F i ≠ (1,1))
def interiorsOf {ι : Type*} (T : Finset ι) (F : ι → ℕ × ℕ) := T.filter (fun i => ¬isAxis (F i))
def unitsOf {ι : Type*} (T : Finset ι) (F : ι → ℕ × ℕ) := T.filter (fun i => F i=(1,1))

/-- The nonunit axes, interior, and unit partition an arbitrary neighbor row. -/
theorem sum_by_vertex_type {ι : Type*} (T : Finset ι) (F : ι → ℕ × ℕ) (w : ι → ℝ) :
    (∑ i ∈ T,w i) = (∑ i ∈ axesOf T F,w i)+(∑ i ∈ interiorsOf T F,w i)+(∑ i ∈ unitsOf T F,w i) := by
  classical
  simp only [axesOf,interiorsOf,unitsOf,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  by_cases hu : F i=(1,1)
  · simp [hu,isAxis]
  · by_cases h : isAxis (F i) <;> simp [h,hu]

private theorem axes_split {ι : Type*} (T : Finset ι) (F : ι → ℕ × ℕ) :
    (∑ i ∈ axesOf T F,vertexWeight (F i)) =
    (∑ i ∈ T.filter (fun i => (F i).2=1 ∧ (F i).1≠1),1/Real.sqrt (F i).1)+
    (∑ i ∈ T.filter (fun i => (F i).1=1 ∧ (F i).2≠1),1/Real.sqrt (F i).2) := by
  classical
  simp only [axesOf,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  by_cases h1 : (F i).1=1 <;> by_cases h2 : (F i).2=1 <;> simp [isAxis,Prod.ext_iff,h1,h2,vertexWeight]

/-- Row estimates for both nonunit axes of a separated star, using the center orientation. -/
theorem star_axes {ι : Type*} (T : Finset ι) (F : ι → ℕ × ℕ) {e : ℕ} (he : e=53 ∨ e=87)
    (hr : ∀ i ∈ T, ((F i).1=1 ∨ 1270 < (F i).1) ∧ ((F i).2=1 ∨ 1270 < (F i).2))
    (hs : ∀ i ∈ T,∀ j ∈ T,i ≠ j → 2^e < quotientHeight (F i) (F j))
    {c d U V S : ℝ} (hc : 0 < c) (hd : 0 < d) (hU : 0 < U) (hV : 0 < V) (hS : 0 < S)
    (hedge : ∀ i ∈ T,c*(F i).2 ≤ U ∧ d*(F i).1 ≤ V ∧ c*d*(((F i).1:ℝ)*(F i).2) ≤ S) :
    let mass := ∑ i ∈ axesOf T F,vertexWeight (F i)
    mass ≤ 4*axisDensity e*Real.sqrt (S/(c*d)) ∧
    ((c=1 ∨ d=1) → mass ≤ 2*axisDensity e*(1+min 1 (Real.sqrt (U*V/S/1270)))*Real.sqrt (S/(c*d))) := by
  let A := T.filter (fun i => (F i).2=1 ∧ (F i).1≠1)
  let B := T.filter (fun i => (F i).1=1 ∧ (F i).2≠1)
  have hA (i : ι) (hi : i ∈ A) := Finset.mem_filter.mp hi
  have hB (i : ι) (hi : i ∈ B) := Finset.mem_filter.mp hi
  have hLa (i : ι) (hi : i ∈ A) := ((hr i (hA i hi).1).1).resolve_left (hA i hi).2.2
  have hLb (i : ι) (hi : i ∈ B) := ((hr i (hB i hi).1).2).resolve_left (hB i hi).2.2
  have hsa (i : ι) (hi : i ∈ A) (j : ι) (hj : j ∈ A) (hn : i ≠ j) : 2^e < ratioHeight (F i).1 (F j).1 := by
    simpa [quotientHeight,(hA i hi).2.1,(hA j hj).2.1] using hs i (hA i hi).1 j (hA j hj).1 hn
  have hsb (i : ι) (hi : i ∈ B) (j : ι) (hj : j ∈ B) (hn : i ≠ j) : 2^e < ratioHeight (F i).2 (F j).2 := by
    simpa [quotientHeight,(hB i hi).2.1,(hB j hj).2.1] using hs j (hB j hj).1 i (hB i hi).1 hn.symm
  have ha (i : ι) (hi : i ∈ A) : c*d*(F i).1 ≤ S ∧ d*(F i).1 ≤ V := by
    obtain ⟨_,h₂,h₃⟩ := hedge i (hA i hi).1
    exact ⟨by simpa [(hA i hi).2.1] using h₃,h₂⟩
  have hb (i : ι) (hi : i ∈ B) : c*d*(F i).2 ≤ S ∧ c*(F i).2 ≤ U := by
    obtain ⟨h₁,_,h₃⟩ := hedge i (hB i hi).1
    exact ⟨by simpa [(hB i hi).2.1] using h₃,h₁⟩
  dsimp only; rw [axes_split]
  constructor
  · have H := add_le_add (separated_axis_row A _ he hLa hsa (div_pos hS (mul_pos hc hd))
      (fun i hi => (le_div_iff₀ (mul_pos hc hd)).mpr ((mul_comm _ _).le.trans (ha i hi).1)))
      (separated_axis_row B _ he hLb hsb (div_pos hS (mul_pos hc hd))
      (fun i hi => (le_div_iff₀ (mul_pos hc hd)).mpr ((mul_comm _ _).le.trans (hb i hi).1)))
    exact H.trans_eq (by ring)
  · rintro (rfl|rfl)
    · have H := separated_two_axis_row B A (fun i => (F i).2) (fun i => (F i).1) he hLb hLa hsb hsa hd hV hS
        (fun i hi => by simpa using hb i hi) (fun i hi => by simpa using ha i hi)
      simpa only [one_mul,mul_comm V U,add_comm] using H
    · have H := separated_two_axis_row A B (fun i => (F i).1) (fun i => (F i).2) he hLa hLb hsa hsb hc hU hS
        (fun i hi => by simpa using ha i hi) (fun i hi => by simpa using hb i hi)
      simpa only [mul_one] using H

/-- At most one rough unit can occur in a separated star, and it fits the row budget. -/
theorem star_units {ι : Type*} (T : Finset ι) (F : ι → ℕ × ℕ) {e : ℕ}
    (hs : ∀ i ∈ T,∀ j ∈ T,i ≠ j → 2^e < quotientHeight (F i) (F j))
    {s : ℝ} (hcap : ∀ i ∈ T, ((F i).1:ℝ)*(F i).2 ≤ s) :
    (∑ i ∈ unitsOf T F,vertexWeight (F i)) ≤ Real.sqrt s := by
  classical
  let O := unitsOf T F
  have hc : O.card ≤ 1 := Finset.card_le_one.mpr (fun i hi j hj => by
    by_contra hn
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi; obtain ⟨hj,hf⟩ := Finset.mem_filter.mp hj
    have H := hs i hi j hj hn; rw [he,hf] at H
    exact H.not_ge (by simpa [quotientHeight,ratioHeight] using (Nat.one_le_two_pow (n := e))))
  by_cases h : O.Nonempty
  · obtain ⟨i,hi⟩ := h; obtain ⟨hm,hf⟩ := Finset.mem_filter.mp hi
    have H := hcap i hm; rw [hf] at H
    have H₁ : 1 ≤ s := by simpa using H
    have hsum : (∑ j ∈ O,vertexWeight (F j))=(O.card:ℝ) := by
      rw [Finset.sum_congr rfl (fun j hj => show vertexWeight (F j)=1 by simp [vertexWeight,(Finset.mem_filter.mp hj).2])]
      simp
    exact hsum.le.trans ((by exact_mod_cast hc : (O.card:ℝ) ≤ 1).trans ((Real.one_le_sqrt).mpr H₁))
  · change (∑ i ∈ O,_) ≤ _; rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty]
    exact Real.sqrt_nonneg _

end LonelyRunner
