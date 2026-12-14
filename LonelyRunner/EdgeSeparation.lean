module

public import LonelyRunner.StarCoordinates
public import LonelyRunner.Centers

@[expose] public section

namespace LonelyRunner
open Finset
open scoped Classical

private theorem survivor_height {V : Finset ℕ} {u v : ℕ} (hu : u ∈ V \ hasClosePredecessor V (2^109))
    (hv : v ∈ V \ hasClosePredecessor V (2^109)) (hn : u ≠ v) : 2^109 < ratioHeight u v := by
  rcases lt_or_gt_of_ne hn with h|h
  · exact (remaining_heights_exceed V _ (Finset.mem_sdiff.mp hu).1 hv h).trans_le (le_max_right _ _)
  · have H := remaining_heights_exceed V _ (Finset.mem_sdiff.mp hv).1 hu h
    rw [Nat.gcd_comm] at H; exact H.trans_le (le_max_left _ _)

/-- It suffices to control the small ratio of edges through a center, in either orientation.
This statement uses the original speed set and its actual deleted subset. -/
theorem incident_edge_separation {V L R : Finset ℕ} (hp : ∀ u ∈ V,0 < u)
    (hL : L ⊆ V \ hasClosePredecessor V (2^109)) (hR : R ⊆ V \ hasClosePredecessor V (2^109))
    (k : ℕ → ℕ) {b : ℕ} (hb : b ≤ 109) {z z' : ℕ × ℕ} (hz : z ∈ L ×ˢ R) (hz' : z' ∈ L ×ˢ R) (hn : z ≠ z')
    (hsmall : quotientHeight (smallRatio V z.1 z.2) (smallRatio V z'.1 z'.2) ≤ 2^b) :
    (z.1=z'.1 → 2^(109-b) < quotientHeight (roughFraction V L R k z.2) (roughFraction V L R k z'.2)) ∧
    (z.2=z'.2 → 2^(109-b) < quotientHeight (roughFraction V L R k z.1) (roughFraction V L R k z'.1)) := by
  obtain ⟨hl,hr⟩ := Finset.mem_product.mp hz; obtain ⟨hl',hr'⟩ := Finset.mem_product.mp hz'
  have H := fixed_factors_common (V := V) hl hl' hr hr'
  have ul := (Finset.mem_sdiff.mp (hL hl)).1; have ur := (Finset.mem_sdiff.mp (hR hr)).1
  have ul' := (Finset.mem_sdiff.mp (hL hl')).1; have ur' := (Finset.mem_sdiff.mp (hR hr')).1
  constructor
  · intro hf
    apply star_coordinate_separation (z := z.1) k hb ur ur' (hp _ ur') (hp _ ur) H.2.2
      (survivor_height (hR hr) (hR hr') (fun he => hn (Prod.ext hf he)))
    simpa only [hf] using hsmall
  · intro hf
    apply star_coordinate_separation (z := z.2) k hb ul ul' (hp _ ul') (hp _ ul) H.2.1
      (survivor_height (hL hl) (hL hl') (fun he => hn (Prod.ext he hf)))
    have hh := (quotientHeight_inverse (smallRatio V z.1 z.2) (smallRatio V z'.1 z'.2)).le.trans hsmall
    change quotientHeight (smallRatio V z.2 z.1) (smallRatio V z'.2 z'.1) ≤ _ at hh
    simpa only [hf] using hh

/-- Two ratios whose products are at most the cutoff have mutual height at most the cutoff squared. -/
theorem small_product_class {a b c d C : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h₁ : a*b ≤ C) (h₂ : c*d ≤ C) : quotientHeight (a,b) (c,d) ≤ C^2 := by
  have hA := (Nat.le_mul_of_pos_right a hb).trans h₁
  have hB := (Nat.le_mul_of_pos_left b ha).trans h₁
  have hC := (Nat.le_mul_of_pos_right c hd).trans h₂
  have hD := (Nat.le_mul_of_pos_left d hc).trans h₂
  exact (ratioHeight_le _ _).trans (by simpa only [sq] using max_le (Nat.mul_le_mul hA hD) (Nat.mul_le_mul hC hB))

/-- The dyadic numerator and denominator bounds in a star transfer simultaneously. -/
theorem dyadic_small_class {a b c d i j : ℕ}
    (h₁ : a < 2^(i+1)) (h₂ : c < 2^(i+1)) (h₃ : b < 2^(j+1)) (h₄ : d < 2^(j+1)) :
    quotientHeight (a,b) (c,d) ≤ 2^(i+j+2) := by
  apply (ratioHeight_le _ _).trans
  have H : (2:ℕ)^(i+1)*2^(j+1)=2^(i+j+2) := by rw [← pow_add]; congr 1; omega
  exact (max_le (Nat.mul_le_mul h₁.le h₄.le) (Nat.mul_le_mul h₂.le h₃.le)).trans_eq H

end LonelyRunner
