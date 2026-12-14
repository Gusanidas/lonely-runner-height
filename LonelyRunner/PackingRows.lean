module

public import LonelyRunner.PackingDensity
public import LonelyRunner.NeighborKernel

@[expose] public section

open Finset
namespace LonelyRunner

noncomputable def axisDensity (e : ℕ) := max (1/(1270:ℝ)) (packingTau e+1/(2:ℝ)^(e/2))
noncomputable def interiorDensity (e : ℕ) := 2/(2:ℝ)^(e/2)+(packingTau e+1/(1270:ℝ))^2

theorem axisDensity_pos (e : ℕ) : 0 < axisDensity e := (by norm_num : (0:ℝ) < 1/1270).trans_le (le_max_left _ _)
theorem interiorDensity_pos (e : ℕ) : 0 < interiorDensity e := by unfold interiorDensity; positivity

/-- Prefix counts on a single nonunit axis, for real cutoffs and arbitrary vertex labels. -/
theorem axis_prefix {ι : Type*} (T : Finset ι) (f : ι → ℕ) {e : ℕ} (he : e=53 ∨ e=87)
    (hlarge : ∀ i ∈ T,1270 < f i) (hs : ∀ i ∈ T,∀ j ∈ T,i ≠ j → 2^e < ratioHeight (f i) (f j))
    (X : ℝ) (hX : 0 ≤ X) : ((T.filter (fun i => (f i:ℝ) ≤ X)).card:ℝ) ≤ axisDensity e*X := by
  classical
  let U := T.filter (fun i => (f i:ℝ) ≤ X)
  have ht (i : ι) (h : i ∈ U) := (Finset.mem_filter.mp h).1
  have H := separated_axis_density (U.image f) (X := ⌊X⌋₊) he (by decide : 0 < 1270)
    (fun v hv => by obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
                    exact ⟨hlarge i (ht i hi),Nat.le_floor (Finset.mem_filter.mp hi).2⟩)
    (fun a ha b hb hn => by
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha; obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
      exact hs i (ht i hi) j (ht j hj) (fun h => hn (congrArg f h)))
  have hinj : Set.InjOn f (U:Set ι) := by
    intro i hi j hj h
    by_contra hn
    have H := hs i (ht i hi) j (ht j hj) hn
    rw [h] at H
    have le1 : ratioHeight (f j) (f j) ≤ 1 := by simp [ratioHeight,Nat.gcd_self,Nat.div_self (by have := hlarge j (ht j hj); omega : 0 < f j)]
    exact H.not_ge (le1.trans Nat.one_le_two_pow)
  rw [Finset.card_image_of_injOn hinj] at H
  exact H.trans (mul_le_mul_of_nonneg_left (Nat.floor_le hX) (axisDensity_pos e).le)

/-- Real anchored-box counts for distinct interior rough fractions at a star. -/
theorem interior_prefix {ι : Type*} (T : Finset ι) (f g : ι → ℕ) {e : ℕ} (he : e=53 ∨ e=87)
    (hlarge : ∀ i ∈ T,1270 < f i ∧ 1270 < g i)
    (hs : ∀ i ∈ T,∀ j ∈ T,i ≠ j → 2^e < quotientHeight (f i,g i) (f j,g j))
    (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    ((T.filter (fun i => (f i:ℝ) ≤ X ∧ (g i:ℝ) ≤ Y)).card:ℝ) ≤ interiorDensity e*X*Y := by
  classical
  let F (i : ι) := (f i,g i)
  let U := T.filter (fun i => (f i:ℝ) ≤ X ∧ (g i:ℝ) ≤ Y)
  have ht (i : ι) (h : i ∈ U) := (Finset.mem_filter.mp h).1
  have H := separated_interior_density (U.image F) (X := ⌊X⌋₊) (Y := ⌊Y⌋₊) he (by decide : 0 < 1270)
    (fun v hv => by obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv; obtain ⟨h1,h2⟩ := hlarge i (ht i hi)
                    exact ⟨⟨h1,Nat.le_floor (Finset.mem_filter.mp hi).2.1⟩,h2,Nat.le_floor (Finset.mem_filter.mp hi).2.2⟩)
    (fun a ha b hb hn => by
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha; obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
      exact hs i (ht i hi) j (ht j hj) (fun h => hn (congrArg F h)))
  have hinj : Set.InjOn F (U:Set ι) := by
    intro i hi j hj h
    by_contra hn
    have H := hs i (ht i hi) j (ht j hj) hn
    change 2^e < quotientHeight (F i) (F j) at H
    rw [h] at H
    obtain ⟨h1,h2⟩ := hlarge j (ht j hj)
    have hpos : 0 < f j*g j := Nat.mul_pos (by omega) (by omega)
    have le1 : quotientHeight (F j) (F j) ≤ 1 := by simp [F,quotientHeight,ratioHeight,Nat.div_self hpos]
    exact H.not_ge (le1.trans Nat.one_le_two_pow)
  rw [Finset.card_image_of_injOn hinj] at H
  exact H.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Nat.floor_le hX) (interiorDensity_pos e).le)
    (Nat.floor_le hY) (Nat.cast_nonneg _) (mul_nonneg (interiorDensity_pos e).le hX))

/-- The nonunit axis row with its actual oriented cutoff. -/
theorem separated_axis_row {ι : Type*} (T : Finset ι) (f : ι → ℕ) {e : ℕ} (he : e=53 ∨ e=87)
    (hlarge : ∀ i ∈ T,1270 < f i) (hs : ∀ i ∈ T,∀ j ∈ T,i ≠ j → 2^e < ratioHeight (f i) (f j))
    {X : ℝ} (hX : 0 < X) (hcap : ∀ i ∈ T,(f i:ℝ) ≤ X) :
    (∑ i ∈ T,1/Real.sqrt (f i)) ≤ 2*axisDensity e*Real.sqrt X := by
  apply weighted_prefix_sqrt T (fun i => (f i:ℝ)) (fun _ => 1) hX
  · intro i hi; exact ⟨by exact_mod_cast (by have := hlarge i hi; omega : 0 < f i),hcap i hi⟩
  · intro A hA; simpa using axis_prefix T f he hlarge hs A hA

/-- An interior star directly satisfies the logarithmic Schur row estimate. -/
theorem separated_interior_row {ι : Type*} (T : Finset ι) (f g : ι → ℕ) {e : ℕ} (he : e=53 ∨ e=87)
    (hlarge : ∀ i ∈ T,1270 < f i ∧ 1270 < g i)
    (hs : ∀ i ∈ T,∀ j ∈ T,i ≠ j → 2^e < quotientHeight (f i,g i) (f j,g j))
    {U V S c d : ℝ} (hU : 0 < U) (hV : 0 < V) (hS : 0 < S) (hc : 0 < c) (hd : 0 < d)
    (hedge : ∀ i ∈ T,c*g i ≤ U ∧ d*f i ≤ V ∧ c*d*((f i:ℝ)*g i) ≤ S) :
    (∑ i ∈ T,1/Real.sqrt ((f i:ℝ)*g i)) ≤ interiorDensity e*Real.sqrt (S/(c*d))*boxKernel (U*V/S) := by
  refine interior_neighbor_row T (fun i => (f i:ℝ)) (fun i => (g i:ℝ)) (interiorDensity_pos e).le hU hV hS hc hd ?_ hedge (interior_prefix T f g he hlarge hs)
  intro i hi; obtain ⟨h1,h2⟩ := hlarge i hi; exact ⟨by exact_mod_cast (by omega : 0 < f i),by exact_mod_cast (by omega : 0 < g i)⟩

end LonelyRunner
