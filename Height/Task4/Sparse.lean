module

public import Height.Task4.Average
public import Height.Task4.Vendor.CslibFrontier.Foundations.BooleanAnalysis.LowDegree

/-! Averaging a squarefree bit monomial only reads blocks that it meets. -/
public section
namespace Height.Work4
open Finset Cslib.BitString

theorem avg_sparse {ι : Type} [Fintype ι] [DecidableEq ι] {k n : ℕ}
    (e : ι × Fin k ≃ Fin n) {q : ι → ℕ} (hp : ∀ i, 0 < q i)
    (hne : ∀ w, (fiber e hp w).Nonempty) {d r : ℕ} (hd : d ≤ r)
    {f : (Fin n → Bool) → ℝ} (hf : f ∈ lowDegree ℝ (Fin n) d) :
    avg e hp f ∈ sparse q r := by
  unfold lowDegree at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨S, (hS : S.card ≤ d), rfl⟩ := hf
    let J := S.image fun l => (e.symm l).1
    refine Submodule.subset_span ⟨J, card_image_le.trans (hS.trans hd), avg_reads e hp hne ?_⟩
    intro b c h
    apply prod_congr rfl
    intro l hl
    exact congrArg (bitVal ℝ) (by
      simpa only [Prod.mk.eta, Equiv.apply_symm_apply] using
        h _ (mem_image_of_mem _ hl) (e.symm l).2)
  | zero =>
    have h : avg e hp 0 = 0 := by ext; simp [avg, expect_eq_sum_div_card]
    rw [h]
    exact (sparse q r).zero_mem
  | add f g _ _ hf hg =>
    have h : avg e hp (f + g) = avg e hp f + avg e hp g := by
      ext; simp [avg, expect_eq_sum_div_card, sum_add_distrib, add_div]
    rw [h]
    exact (sparse q r).add_mem hf hg
  | smul a f _ hf =>
    have h : avg e hp (a • f) = a • avg e hp f := by
      ext; simp [avg, expect_eq_sum_div_card, ← mul_sum, mul_div_assoc]
    rw [h]
    exact (sparse q r).smul_mem a hf

end Height.Work4
