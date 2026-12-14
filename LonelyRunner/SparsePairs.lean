module

public import LonelyRunner.TwoRadius

@[expose] public section

open MeasureTheory

namespace LonelyRunner

/-- Count each pair once, with its smaller speed first. -/
def closePairs (V : Finset ℕ) : Finset (ℕ × ℕ) :=
  (V ×ˢ V).filter fun (u,v) => u < v ∧ v / Nat.gcd u v ≤ 64*V.card

def SparsePairs (V : Finset ℕ) : Prop := 64*(closePairs V).card ≤ V.card^2

def speedPairs (V : Finset ℕ) : Finset (ℕ × ℕ) :=
  (V ×ˢ V).filter (fun p => p.1 < p.2)

theorem pairMass_eq_sum (V : Finset ℕ) (d : ℝ) :
    pairMass V d = ∑ p ∈ speedPairs V, volume.real (badArc p.2 d ∩ badArc p.1 d) := by
  simp only [pairMass, speedPairs, Finset.sum_filter, Finset.sum_product_right]

/-- Average a pair estimate using the exact number of unordered close pairs. -/
theorem sparse_sum_bound (V : Finset ℕ) (hV : 2 ≤ V.card) (hs : SparsePairs V)
    (f : ℕ × ℕ → ℝ) {M c F : ℝ} (hM : 0 ≤ M) (hF : 0 ≤ F) (hc : F ≤ c)
    (hf : ∀ p ∈ speedPairs V, f p ≤ (M + if p.2 / p.1.gcd p.2 ≤ 64*V.card then c else F)/(V.card:ℝ)^2) :
    ∑ p ∈ speedPairs V, f p ≤ M/2 + c/64 + 31*F/64 := by
  classical
  let n : ℝ := V.card
  have hn : 0 < n := by dsimp [n]; exact_mod_cast (by omega : 0 < V.card)
  have he (p : ℕ × ℕ) : (M + if p.2 / p.1.gcd p.2 ≤ 64*V.card then c else F) =
      (M+F) + (if p.2 / p.1.gcd p.2 ≤ 64*V.card then c-F else 0) := by split <;> ring
  have hfilter : (speedPairs V).filter (fun p => p.2 / p.1.gcd p.2 ≤ 64*V.card) = closePairs V := by
    ext p; simp [speedPairs, closePairs, and_assoc]
  have hsize : ((speedPairs V).card : ℝ) ≤ n^2/2 := by
    rw [speedPairs, Finset.card_product_filter_lt]
    have h := Nat.choose_two_right V.card
    have heq : 2 * V.card.choose 2 ≤ V.card * V.card := calc
      _ = 2 * (V.card * (V.card-1)/2) := by rw [h]
      _ ≤ V.card * (V.card-1) := Nat.mul_div_le _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have heq' : 2*(V.card.choose 2 : ℝ) ≤ n*n := by dsimp [n]; exact_mod_cast heq
    nlinarith only [heq']
  have hclose : 64*((closePairs V).card : ℝ) ≤ n^2 := by dsimp [n]; unfold SparsePairs at hs; exact_mod_cast hs
  have H := Finset.sum_le_sum hf
  simp_rw [he] at H
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_filter, hfilter] at H
  simp only [Finset.sum_const, nsmul_eq_mul] at H
  apply H.trans
  apply (div_le_iff₀ (sq_pos_of_pos hn)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hsize (add_nonneg hM hF),
    mul_le_mul_of_nonneg_right hclose (sub_nonneg.mpr hc)]

end LonelyRunner
