module

public import Height.Task4.Blocks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Conditional averages over all bit preimages. Exchanging whole blocks
between two preimages proves locality without choosing a preferred preimage. -/
@[expose] public section
namespace Height.Work4
open Finset
open scoped BigOperators
noncomputable section

variable {ι : Type} [Fintype ι] {k n : ℕ}
  (e : ι × Fin k ≃ Fin n) {q : ι → ℕ} (hp : ∀ i, 0 < q i)

def avg (f : (Fin n → Bool) → ℝ) (w : Word q) : ℝ :=
  𝔼 b ∈ fiber e hp w, f b

variable (hne : ∀ w, (fiber e hp w).Nonempty)
include hne

theorem avg_bounds {L U : (Fin n → Bool) → ℝ} {f : Word q → ℝ}
    (h : ∀ b, L b ≤ f (decode e hp b) ∧ f (decode e hp b) ≤ U b) (w : Word q) :
    avg e hp L w ≤ f w ∧ f w ≤ avg e hp U w := by
  have hh (b) (hb : b ∈ fiber e hp w) : L b ≤ f w ∧ f w ≤ U b := by
    simpa only [(mem_fiber e hp).mp hb] using h b
  unfold avg
  rw [← expect_const (hne w) (f w)]
  exact ⟨expect_le_expect fun b hb => (hh b hb).1, expect_le_expect fun b hb => (hh b hb).2⟩

theorem avg_reads [DecidableEq ι] {J : Finset ι} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ b c, (∀ i ∈ J, ∀ j, b (e (i,j)) = c (e (i,j))) → f b = f c) :
    Reads J (avg e hp f) := by
  intro u v huv
  let A := fiber e hp u
  let B := fiber e hp v
  let mix (a b : Fin n → Bool) (l : Fin n) := if (e.symm l).1 ∈ J then a l else b l
  have hm {s t : Word q} (h : ∀ i ∈ J, s i = t i)
      {a b} (ha : a ∈ fiber e hp s) (hb : b ∈ fiber e hp t) : mix a b ∈ fiber e hp t := by
    rw [mem_fiber] at ha hb ⊢
    funext i
    by_cases hi : i ∈ J
    · exact (decode_eq e hp (b := mix a b) (c := a) (i := i)
        (fun j => by simp [mix, hi])).trans ((congrFun ha i).trans (h i hi))
    · exact (decode_eq e hp (b := mix a b) (c := b) (i := i)
        (fun j => by simp [mix, hi])).trans (congrFun hb i)
  let swap (p : (Fin n → Bool) × (Fin n → Bool)) := (mix p.2 p.1, mix p.1 p.2)
  have hs (p) (h : p ∈ A ×ˢ B) : swap p ∈ A ×ˢ B := by
    obtain ⟨ha,hb⟩ := mem_product.mp h
    exact mem_product.mpr ⟨hm (fun i hi => (huv i hi).symm) hb ha, hm huv ha hb⟩
  have hinv (p) (_ : p ∈ A ×ˢ B) : swap (swap p) = p := by
    apply Prod.ext <;> funext l <;> by_cases h : (e.symm l).1 ∈ J <;> simp [swap, mix, h]
  have hsum : (∑ p ∈ A ×ˢ B, f p.1) = ∑ p ∈ A ×ˢ B, f p.2 := by
    refine sum_bij' (fun p _ => swap p) (fun p _ => swap p) hs hs hinv hinv ?_
    exact fun p _ => hf _ _ fun i hi j => by simp [swap, mix, hi]
  rw [sum_product, sum_product] at hsum
  simp only [sum_const, nsmul_eq_mul, ← mul_sum] at hsum
  unfold avg
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, div_eq_div_iff
    (by exact_mod_cast (card_pos.mpr (hne u)).ne') (by exact_mod_cast (card_pos.mpr (hne v)).ne')]
  simpa only [mul_comm] using hsum

theorem avg_gap [DecidableEq ι] {μ : ℝ} (hμ : 0 < μ)
    (hd : ∀ w, (3/4 : ℝ) * Fintype.card (Fin n → Bool) ≤
      (Fintype.card (Word q) : ℝ) * (fiber e hp w).card)
    {L U : (Fin n → Bool) → ℝ} (hle : ∀ b, L b ≤ U b)
    (hgap : (𝔼 b, (U b - L b)) ≤ μ / 32) :
    (∑ w, (avg e hp U w - avg e hp L w)) ≤ μ / 8 * Fintype.card (Word q) := by
  let C : ℝ := Fintype.card (Fin n → Bool)
  let D : ℝ := Fintype.card (Word q)
  have hc : 0 < C := by unfold C; positivity
  have hd0 : 0 ≤ D := by unfold D; positivity
  let G (b : Fin n → Bool) := U b - L b
  have hg (w) : 0 ≤ ∑ b ∈ fiber e hp w, G b := sum_nonneg fun b _ => sub_nonneg.mpr (hle b)
  rw [expect_eq_sum_div_card, card_univ, div_le_iff₀ hc] at hgap
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 3/4 * C by positivity)
  calc
    _ = ∑ w, (3/4 * C) * ((∑ b ∈ fiber e hp w, G b) / (fiber e hp w).card) := by
      rw [mul_sum]
      simp only [avg, expect_eq_sum_div_card, G, sum_sub_distrib, sub_div]
    _ ≤ ∑ w, D * (∑ b ∈ fiber e hp w, G b) := by
      apply sum_le_sum
      intro w _
      rw [← mul_div_assoc, div_le_iff₀ (by exact_mod_cast card_pos.mpr (hne w))]
      simpa only [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_right (hd w) (hg w)
    _ = D * ∑ b, G b := by
      rw [← mul_sum]
      exact congrArg (D * ·) (sum_fiberwise univ (decode e hp) G)
    _ ≤ D * (μ / 32 * C) := mul_le_mul_of_nonneg_left hgap hd0
    _ ≤ 3/4 * C * (μ / 8 * D) := by
      linarith only [show 0 ≤ D * μ * C by positivity]

end
end Height.Work4
