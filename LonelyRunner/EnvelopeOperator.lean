module

public import LonelyRunner.EnvelopeReceipts
public import LonelyRunner.PackingConstants

@[expose] public section

namespace LonelyRunner

/-- Operator coefficient with all four summands rounded upward. -/
noncomputable def denseCoefficient (R : ℝ) :=
  separatedNorm R (171133064/10^10) (3204354/10^10)+
  (22097087/10^9)*separatedNorm (2048*R) (286716773/10^10) (8678663/10^10)+
  (8963185/10^9)*separatedNorm R (286716773/10^10) (8678663/10^10)+
  (239971/10^9)*boxKernel R

theorem denseCoefficient_nonneg (R : ℝ) : 0 ≤ denseCoefficient R := by
  unfold denseCoefficient
  have H := separatedNorm_nonneg (R := R) (by norm_num : (0:ℝ) ≤ 171133064/10^10) (by norm_num : (0:ℝ) ≤ 3204354/10^10)
  have J := separatedNorm_nonneg (R := R) (by norm_num : (0:ℝ) ≤ 286716773/10^10) (by norm_num : (0:ℝ) ≤ 8678663/10^10)
  have K := separatedNorm_nonneg (R := 2048*R) (by norm_num : (0:ℝ) ≤ 286716773/10^10) (by norm_num : (0:ℝ) ≤ 8678663/10^10)
  have L := boxKernel_nonneg R
  positivity

theorem certified_coefficient {i : ℕ} (hm : matrixCertificate i) {R : ℝ} (hR : R ≤ (radiusRatioQ i:ℝ)) :
    denseCoefficient R ≤ (roundedCoefficient (receiptQ i 8) (receiptQ i 9) (receiptQ i 10) (receiptQ i 2):ℝ) := by
  obtain ⟨k,K,d₁,d₂,d₃⟩ := hm
  have hK := (boxKernel_mono hR).trans (kernelReceipt_sound k)
  have hR' : 2048*R ≤ ((2048*radiusRatioQ i:ℚ):ℝ) := by push_cast; linarith
  have hK' := (boxKernel_mono hR').trans (kernelReceipt_sound K)
  have e₁ := normReceipt_sound_of_le hR (by decide +kernel) (by decide +kernel) hK d₁
  have e₂ := normReceipt_sound_of_le hR' (by decide +kernel) (by decide +kernel) hK' d₂
  have e₃ := normReceipt_sound_of_le hR (by decide +kernel) (by decide +kernel) hK d₃
  simp only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow] at e₁ e₂ e₃
  simp only [roundedCoefficient,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,denseCoefficient]
  linarith only [e₁,e₂,e₃,hK]

theorem cell_operator_budget {i : ℕ} (hm : matrixCertificate i) {t : ℝ}
    (ht₀ : 0 < leftThresholdQ i) (ht : (leftThresholdQ i:ℝ) ≤ t) (hd : 0 < slabProductQ (i/32))
    (hcert : (slabProductQ (i/32))^11*(roundedCoefficient (receiptQ i 8) (receiptQ i 9) (receiptQ i 10) (receiptQ i 2))^22 ≤
      (receiptQ i 11)^40*(leftThresholdQ i)^11*(951664/10^6)^22) :
    let d : ℝ := slabProductQ (i/32)
    let B : ℝ := slabHeightQ (i/32)
    let C := denseCoefficient (B^2/(d*t))
    d^11*C^22 ≤ (receiptQ i 11:ℝ)^40*t^11*(951664/10^6)^22 := by
  let d : ℝ := slabProductQ (i/32); let B : ℝ := slabHeightQ (i/32)
  let r := B^2/(d*t)
  have hp : (0:ℝ) < leftThresholdQ i := by exact_mod_cast ht₀
  have hd' : 0 < d := by dsimp [d]; exact_mod_cast hd
  have hR : r ≤ (radiusRatioQ i:ℝ) := by
    simp only [radiusRatioQ,Rat.cast_pow,Rat.cast_div,Rat.cast_mul]
    exact div_le_div_of_nonneg_left (sq_nonneg B) (mul_pos hd' hp) (mul_le_mul_of_nonneg_left ht hd'.le)
  have H := certified_coefficient hm hR
  have H' := (Rat.cast_le (K := ℝ)).mpr hcert
  simp only [Rat.cast_pow,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] at H'
  have hf : 0 ≤ (receiptQ i 11:ℝ)^40 := by positivity
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (denseCoefficient_nonneg r) H 22) (pow_nonneg hd'.le 11)).trans
    (H'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le ht 11) hf) (by positivity)))

end LonelyRunner
