module

public import LonelyRunner.NeighborKernel
public import LonelyRunner.StarCoordinates

@[expose] public section

open Finset
namespace LonelyRunner

/-- Distinct positive fractions pay the full rectangle bound even when a unit is present. -/
theorem distinct_fraction_prefix {ι : Type*} (T : Finset ι) (F : ι → ℕ × ℕ)
    (hpos : ∀ i ∈ T,0 < (F i).1 ∧ 0 < (F i).2) (hinj : Set.InjOn F (T:Set ι))
    (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    ((T.filter (fun i => ((F i).1:ℝ) ≤ X ∧ ((F i).2:ℝ) ≤ Y)).card:ℝ) ≤ X*Y := by
  let A := T.filter (fun i => ((F i).1:ℝ) ≤ X ∧ ((F i).2:ℝ) ≤ Y)
  let box := Finset.Ioc 0 ⌊X⌋₊ ×ˢ Finset.Ioc 0 ⌊Y⌋₊
  have H : A.card ≤ box.card := Finset.card_le_card_of_injOn F (fun i hi => by
    obtain ⟨ht,h1,h2⟩ := Finset.mem_filter.mp hi
    obtain ⟨hf,hg⟩ := hpos i ht
    exact Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr ⟨hf,Nat.le_floor h1⟩,Finset.mem_Ioc.mpr ⟨hg,Nat.le_floor h2⟩⟩)
    (fun _ hx _ hy he => hinj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 he)
  have hc : A.card ≤ ⌊X⌋₊*⌊Y⌋₊ := by simpa [box] using H
  exact (by exact_mod_cast hc : (A.card:ℝ) ≤ (⌊X⌋₊:ℝ)*⌊Y⌋₊).trans
    (mul_le_mul (Nat.floor_le hX) (Nat.floor_le hY) (Nat.cast_nonneg _) hX)

theorem distinct_fraction_row {ι : Type*} (T : Finset ι) (F : ι → ℕ × ℕ)
    (hpos : ∀ i ∈ T,0 < (F i).1 ∧ 0 < (F i).2) (hinj : Set.InjOn F (T:Set ι))
    {U V S c d : ℝ} (hU : 0 < U) (hV : 0 < V) (hS : 0 < S) (hc : 0 < c) (hd : 0 < d)
    (hedge : ∀ i ∈ T,c*(F i).2 ≤ U ∧ d*(F i).1 ≤ V ∧ c*d*(((F i).1:ℝ)*(F i).2) ≤ S) :
    (∑ i ∈ T,1/Real.sqrt (((F i).1:ℝ)*(F i).2)) ≤ Real.sqrt (S/(c*d))*boxKernel (U*V/S) := by
  have H := interior_neighbor_row T (fun i => ((F i).1:ℝ)) (fun i => ((F i).2:ℝ))
    (by norm_num : (0:ℝ) ≤ 1) hU hV hS hc hd
    (fun i hi => ⟨by exact_mod_cast (hpos i hi).1,by exact_mod_cast (hpos i hi).2⟩) hedge
    (fun X Y hX hY => by simpa only [one_mul] using distinct_fraction_prefix T F hpos hinj X Y hX hY)
  simpa only [one_mul] using H

theorem distinct_of_rough_separation {ι : Type*} (T : Finset ι) (F : ι → ℕ × ℕ)
    {e : ℕ} (hpos : ∀ i ∈ T,0 < (F i).1 ∧ 0 < (F i).2)
    (hs : ∀ i ∈ T,∀ j ∈ T,i ≠ j → 2^e < quotientHeight (F i) (F j)) : Set.InjOn F (T:Set ι) := by
  intro i hi j hj h
  by_contra hn
  have H := hs i hi j hj hn; rw [h] at H
  have hp := Nat.mul_pos (hpos _ hj).1 (hpos _ hj).2
  have HH : quotientHeight (F j) (F j)=1 := by simp [quotientHeight,ratioHeight,Nat.div_self hp]
  exact H.not_ge (HH.le.trans Nat.one_le_two_pow)

end LonelyRunner
