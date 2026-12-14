module

public import LonelyRunner.EnvelopeReceipts
public import LonelyRunner.GridIntegral

@[expose] public section

namespace LonelyRunner

set_option maxRecDepth 16384
open MeasureTheory

noncomputable def certifiedEnvelope := gridEnvelope 2048 ((607255/10^6)/2048) (fun i => (receiptQ i 11:ℝ))

theorem certifiedEnvelope_nonneg (t : ℝ) : 0 ≤ certifiedEnvelope t := by
  apply gridEnvelope_nonneg; intro i; unfold receiptQ; push_cast; positivity

theorem certifiedEnvelope_integrable : IntervalIntegrable certifiedEnvelope volume 0 (607255/10^6) :=
  gridEnvelope_integrable _ _ _ _ _

private theorem list_mass (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range n,f i = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => simp [Finset.sum_range_succ,List.range_succ,ih]

theorem certifiedEnvelope_integral : (∫ t in (0:ℝ)..607255/10^6,certifiedEnvelope t) < 146589/10^6 := by
  let w : ℝ := (607255/10^6)/2048
  have H := gridEnvelope_integral 2048 (w := w) (by norm_num [w]) (fun i => (receiptQ i 11:ℝ))
  have J := (list_mass (fun i => envelopeDigit i 11) 2048).trans envelope_digit_mass
  have hsum : (∑ i ∈ Finset.range 2048,(receiptQ i 11:ℝ)) = (4943761247:ℝ)/10^7 := by
    simp only [receiptQ,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_natCast,← Finset.sum_div,← Nat.cast_sum,J]
    norm_num
  rw [hsum] at H
  have e : (2048:ℕ)*w=607255/(10^6:ℝ) := by norm_num [w]
  rw [e] at H
  exact H.trans_lt (by norm_num [w])

theorem chosen_envelope_cell {t : ℝ} (ht : 0 < t) (hC : t ≤ 607255/10^6) (hf : certifiedEnvelope t < 1) :
    ∃ i < 2048, 0 < i ∧ (leftThresholdQ i:ℝ) < t ∧
      t ≤ 607255/10^6*((i:ℝ)+1)/2048 ∧ certifiedEnvelope t=(receiptQ i 11:ℝ) ∧
      matrixCertificate i ∧ 0 < slabProductQ (i/32) ∧
      (slabProductQ (i/32))^11*(roundedCoefficient (receiptQ i 8) (receiptQ i 9) (receiptQ i 10) (receiptQ i 2))^22 ≤
        (receiptQ i 11)^40*(leftThresholdQ i)^11*(951664/10^6)^22 := by
  let w : ℝ := (607255/10^6)/2048
  have hN : t ≤ (2048:ℕ)*w := by norm_num [w] at hC ⊢; exact hC
  obtain ⟨i,hi,hl,hr,he⟩ := gridEnvelope_cell (by norm_num [w] : 0 < w) ht hN (fun i => (receiptQ i 11:ℝ))
  change certifiedEnvelope t=(receiptQ i 11:ℝ) at he
  have hv : receiptQ i 11 < 1 := by exact_mod_cast he ▸ hf
  obtain ⟨hm,hd⟩ := envelope_certified hi
  obtain ⟨hpos,hprod,hd⟩ := hd.resolve_left hv.not_ge
  have hi0 : i ≠ 0 := by intro h; subst i; norm_num [leftThresholdQ] at hpos
  refine ⟨i,hi,Nat.pos_of_ne_zero hi0,?_,?_,he,hm.resolve_left hi0,hprod,hd⟩
  · simpa only [leftThresholdQ,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_natCast] using
      (show 607255/10^6*(i:ℝ)/2048 < t by dsimp [w] at hl; linarith only [hl])
  · dsimp [w] at hr; linarith only [hr]

end LonelyRunner
