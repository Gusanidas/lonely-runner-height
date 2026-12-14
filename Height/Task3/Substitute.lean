module

public import Height.Task3.Cramer
import Mathlib.Tactic.Linarith

/-! Substitute the common-denominator expressions, including the direct old terms.
The final index map forgets membership in the temporary set and is injective. -/
public section
namespace Height.Work3
open Finset Matrix

variable {m r d A H K : ℕ} {B : Matrix (Fin r) (Fin m) ℤ} {C : Matrix (Fin r) (Fin d) ℤ}
  {S : Finset (Fin m)} {v : Fin m → ℤ} {b : Fin d → ℤ}

private lemma substituteEq {D : ℤ} {U : Finset S} {q : ℤ} (j : Fin m)
    (f : Fin d → ℤ) (w : S → ℤ) (a : S → Fin d → ℤ) (c : S → S → ℤ)
    (hv : q * v j = (∑ l, f l * b l) + ∑ i, w i * v i.val)
    (hu : ∀ i : S, D * v i.val = (∑ l, a i l * b l) + ∑ k ∈ U, c i k * v k.val) :
    (q*D) * v j =
      (∑ l, (f l*D + ∑ i, w i*a i l) * b l) +
        ∑ k ∈ U, (∑ i, w i*c i k) * v k.val := by
  calc
    _ = (∑ l, f l*D * b l) + ∑ i, w i * (D * v i.val) := by
      rw [mul_comm q, mul_assoc, hv, mul_add, mul_sum, mul_sum]
      exact congrArg₂ (· + ·) (sum_congr rfl (by intros; ring)) (sum_congr rfl (by intros; ring))
    _ = _ := by
      simp_rw [hu, mul_add, mul_sum, add_mul, sum_mul, sum_add_distrib, mul_assoc]
      rw [← add_assoc]
      congr 1
      · congr 1
        rw [sum_comm]
      · rw [sum_comm]

private theorem substitute (p : Chart B C S A) (hv : B *ᵥ v = C *ᵥ b)
    {U : Finset S} {D : ℤ} (hd : D ≠ 0) (hb : D.natAbs ≤ H)
    (hu : ∀ i : S, ∃ (a : Fin d → ℤ) (c : S → ℤ),
      (∀ l, (a l).natAbs ≤ H) ∧ (∀ k, (c k).natAbs ≤ H) ∧
      D * v i.val = (∑ l, a l * b l) + ∑ k ∈ U, c k * v k.val) (j : Fin m) :
    ∃ (q : ℤ) (a : Fin d → ℤ) (c : S → ℤ),
      q ≠ 0 ∧ q.natAbs ≤ (S.card+1)*A*H ∧ (∀ l, (a l).natAbs ≤ (S.card+1)*A*H) ∧
      (∀ k, (c k).natAbs ≤ (S.card+1)*A*H) ∧
      q * v j = (∑ l, a l * b l) + ∑ k ∈ U, c k * v k.val := by
  choose a c ha hc he using hu
  obtain ⟨hq, hqa, hfa, hw, _⟩ := p.valid j
  have heq : (S.card+1)*A*H = A*H + S.card*(A*H) := by ring
  have hs (f : S → ℤ) (hf : ∀ i, (f i).natAbs ≤ H) :
      (∑ i, p.W j i * f i).natAbs ≤ S.card*(A*H) := by
    rw [← Fintype.card_coe, ← card_univ]
    exact sum_bound fun i _ => mul_bound (hw i) (hf i)
  refine ⟨p.q j * D, fun l => p.old j l * D + ∑ i, p.W j i * a i l,
    fun k => ∑ i, p.W j i * c i k, mul_ne_zero hq hd, ?_, ?_, ?_,
    substituteEq j _ _ a c (p.original hv j) he⟩
  · rw [heq]
    exact (mul_bound hqa hb).trans (Nat.le_add_right _ _)
  · intro l
    rw [heq]
    exact (Int.natAbs_add_le _ _).trans
      (Nat.add_le_add (mul_bound (hfa l) hb) (hs _ fun i => ha i l))
  · intro k
    rw [heq]
    exact (hs (fun i => c i k) (fun i => hc i k)).trans (Nat.le_add_left _ _)

private lemma positiveRow {U : Finset S} {q : ℤ} {j : Fin m}
    {a : Fin d → ℤ} {c : S → ℤ} (hq : q ≠ 0) (hb : q.natAbs ≤ H)
    (ha : ∀ l, (a l).natAbs ≤ H) (hc : ∀ k, (c k).natAbs ≤ H)
    (he : q * v j = (∑ l, a l * b l) + ∑ k ∈ U, c k * v k.val) :
    ∃ (q : ℕ) (a : Fin d → ℤ) (c : Fin m → ℤ),
      1 ≤ q ∧ q ≤ H ∧ (∀ l, (a l).natAbs ≤ H) ∧ (∀ k, (c k).natAbs ≤ H) ∧
      (q : ℤ) * v j = (∑ l, a l * b l) + ∑ k ∈ U.image Subtype.val, c k * v k := by
  let g (k : Fin m) := if hk : k ∈ S then c ⟨k, hk⟩ else 0
  have hg (k : Fin m) : (g k).natAbs ≤ H := by
    unfold g
    split
    · exact hc _
    · simp
  refine ⟨q.natAbs, fun l => q.sign * a l, fun k => q.sign * g k,
    Int.natAbs_pos.mpr hq, hb, ?_, ?_, ?_⟩
  · intro l
    simpa [Int.natAbs_mul, Int.natAbs_sign, hq] using ha l
  · intro k
    simpa [Int.natAbs_mul, Int.natAbs_sign, hq] using hg k
  · rw [← Int.sign_mul_self, mul_assoc, he, mul_add, mul_sum, mul_sum,
      sum_image (fun _ _ _ _ h => Subtype.ext h)]
    simp [g, mul_assoc]

theorem recoverChart (p : Chart B C S A) (hv : B *ᵥ v = C *ᵥ b)
    {R : ℕ} (he : ∀ i j, (p.E i j).natAbs ≤ R) (hf : ∀ i j, (p.F i j).natAbs ≤ R)
    (hr : m ≤ (rat B).rank + K)
    (cap : (S.card+1)*A*((rat p.E).rank.factorial * R^(rat p.E).rank) ≤ H) :
    ∃ I : Finset (Fin m), I.card ≤ K ∧
      ∀ j, ∃ (q : ℕ) (a : Fin d → ℤ) (c : Fin m → ℤ),
        1 ≤ q ∧ q ≤ H ∧ (∀ l, (a l).natAbs ≤ H) ∧ (∀ k, (c k).natAbs ≤ H) ∧
        (q : ℤ)*v j = (∑ l, a l * b l) + ∑ k ∈ I, c k * v k := by
  have hbudget : Fintype.card S ≤ (rat p.E).rank + K := by
    rw [Fintype.card_coe]
    exact p.rankBudget hr
  obtain ⟨U, hu, D, hd, hb, h⟩ := eliminate p.E p.F _ _ (p.reduced hv) he hf hbudget
  refine ⟨U.image Subtype.val, card_image_le.trans hu, fun j => ?_⟩
  obtain ⟨q, a, c, hq, hq', ha, hc, heq⟩ := substitute p hv hd hb h j
  exact positiveRow hq (hq'.trans cap) (fun l => (ha l).trans cap) (fun k => (hc k).trans cap) heq

end Height.Work3
