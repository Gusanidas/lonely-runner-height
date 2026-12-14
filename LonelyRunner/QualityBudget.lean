module

public import LonelyRunner.GraphProbabilities
public import LonelyRunner.DenseContradiction

@[expose] public section

namespace LonelyRunner

/-- Convert the quality of the original graph and its maximizing restriction into a
strict density inequality, with the original number of runners in the normalization. -/
theorem graph_quality_mass {E : Finset (ℕ × ℕ)} {W P L R : Finset ℕ} {n : ℕ} {f : ℝ}
    (hW : W.card ≤ n) (hE : E ⊆ W ×ˢ W)
    (he : (rectangleEdges E L R).Nonempty) (hf : 0 ≤ f) (hbig : f < E.card/(n:ℝ)^2)
    (hq : rectangleQuality P E W W ≤ rectangleQuality P E L R) :
    let a : ℝ := L.card
    let b : ℝ := R.card
    let ρ := (rectangleEdges E L R).card/(a*b)
    f^40*(n:ℝ)^24 < ρ^40*(a*b)^12*(valuationGain P L R:ℝ)^11 := by
  obtain ⟨z,hz⟩ := he
  have H := Finset.mem_inter.mp hz
  have hab := Finset.mem_product.mp H.2
  have hw := Finset.mem_product.mp (hE H.1)
  have hL : (0:ℝ) < L.card := by exact_mod_cast Finset.card_pos.mpr (show L.Nonempty from ⟨_,hab.1⟩)
  have hR : (0:ℝ) < R.card := by exact_mod_cast Finset.card_pos.mpr (show R.Nonempty from ⟨_,hab.2⟩)
  have hw' : 0 < W.card := Finset.card_pos.mpr ⟨_,hw.1⟩
  have hn : (0:ℝ) < n := by exact_mod_cast hw'.trans_le hW
  have hWW : rectangleEdges E W W = E := Finset.inter_eq_left.mpr hE
  have hg : 1 ≤ valuationGain P W W := by
    have H := valuationGain_fixed_parts P W W hw.1 hw.1
    dsimp only at H; simpa only [H,Nat.sub_self,pow_zero,Finset.prod_const_one,one_mul] using (le_refl (1:ℕ))
  unfold rectangleQuality at hq
  rw [hWW,div_le_div_iff₀ (by exact_mod_cast Nat.mul_pos hw' hw' |> fun h => pow_pos h 28)
      (by have a : (0:ℚ) < L.card := by exact_mod_cast hL
          have b : (0:ℚ) < R.card := by exact_mod_cast hR
          positivity)] at hq
  have hc : (E.card:ℝ)^40*(valuationGain P W W:ℝ)^11*((L.card:ℝ)*R.card)^28 ≤
      ((rectangleEdges E L R).card:ℝ)^40*(valuationGain P L R:ℝ)^11*((W.card:ℝ)*W.card)^28 := by exact_mod_cast hq
  have hgg : (1:ℝ) ≤ (valuationGain P W W:ℝ)^11 := one_le_pow₀ (by exact_mod_cast hg)
  have hpow := pow_lt_pow_left₀ (n := 40) ((lt_div_iff₀ (sq_pos_of_pos hn)).mp hbig) (mul_nonneg hf (sq_nonneg _)) (by decide)
  have H₁ : (f*(n:ℝ)^2)^40*((L.card:ℝ)*R.card)^28 <
      ((rectangleEdges E L R).card:ℝ)^40*(valuationGain P L R:ℝ)^11*((n:ℝ)*n)^28 := by
    apply (mul_lt_mul_of_pos_right hpow (pow_pos (mul_pos hL hR) 28)).trans_le
    apply (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (pow_nonneg (Nat.cast_nonneg _) 40) hgg) (by positivity)).trans
    apply hc.trans
    have hn' : (W.card:ℝ) ≤ n := by exact_mod_cast hW
    gcongr
  dsimp only
  rw [div_pow]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,lt_div_iff₀ (pow_pos (mul_pos hL hR) 40)]
  apply lt_of_mul_lt_mul_left (a := (n:ℝ)^56) _ (by positivity)
  have H₂ := mul_lt_mul_of_pos_right H₁ (pow_pos (mul_pos hL hR) 12)
  convert H₂ using 1 <;> ring

/-- A powered density receipt and the selected graph's quality give the strict input
to the unit and nonunit contradictions. -/
theorem quality_to_operator {f n size gain d t C ρ : ℝ}
    (hn : 0 < n) (hs : 0 < size) (hg : 0 < gain) (hd : 0 ≤ d) (ht : 0 < t)
    (hρ : 0 < ρ)
    (hquality : f^40*n^24 < ρ^40*size^12*gain^11)
    (hcert : d^11*C^22 ≤ f^40*t^11*(951664/10^6)^22) :
    C*Real.sqrt (d*n^2/(t*gain*size)) < (951664/10^6)*ρ^(20/11:ℝ)*(size/n^2)^(1/22:ℝ) := by
  let H : ℝ := 951664/10^6
  have hH : 0 < H := by norm_num [H]
  have hz : 0 < size/n^2 := div_pos hs (sq_pos_of_pos hn)
  have hr : 0 ≤ d*n^2/(t*gain*size) := by positivity
  change C*Real.sqrt (d*n^2/(t*gain*size)) < H*ρ^(20/11:ℝ)*(size/n^2)^(1/22:ℝ)
  apply lt_of_pow_lt_pow_left₀ (n := 22) (by positivity)
  rw [mul_pow,mul_pow,mul_pow,← Real.rpow_mul_natCast hρ.le,← Real.rpow_mul_natCast hz.le]
  simp only [Nat.cast_ofNat,show (20/11:ℝ)*22=40 by norm_num,show (1/22:ℝ)*22=1 by norm_num,Real.rpow_ofNat,Real.rpow_one]
  rw [show (Real.sqrt (d*n^2/(t*gain*size)))^22=(d*n^2/(t*gain*size))^11 by rw [show 22=2*11 by decide,pow_mul,Real.sq_sqrt hr]]
  change C^22*(d*n^2/(t*gain*size))^11 < H^22*ρ^40*(size/n^2)
  rw [div_pow,← mul_div_assoc,← mul_div_assoc,div_lt_div_iff₀ (pow_pos (mul_pos (mul_pos ht hg) hs) _) (sq_pos_of_pos hn)]
  calc
    _ = d^11*C^22*n^24 := by ring
    _ ≤ f^40*t^11*H^22*n^24 := mul_le_mul_of_nonneg_right hcert (by positivity)
    _ = (f^40*n^24)*(t^11*H^22) := by ring
    _ < (ρ^40*size^12*gain^11)*(t^11*H^22) := mul_lt_mul_of_pos_right hquality (by positivity)
    _ = _ := by ring

end LonelyRunner
