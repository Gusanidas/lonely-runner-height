module

public import LonelyRunner.QualityBudget
public import LonelyRunner.RemovedUnits

@[expose] public section

namespace LonelyRunner
open Finset

/-- Turn the preliminary and final edge counts for the selected graph into the
contradiction. Every count retains the size of its original side in the denominator. -/
theorem operator_contradiction {L R : Finset ℕ} {G Good Clean : SpeedEdges} {n : ℕ}
    (hn : 2^116 ≤ n) (hL : L.card ≤ n) (hR : R.card ≤ n) (he : G.Nonempty) (hG : G ⊆ L ×ˢ R)
    (hgood : Good ⊆ G) (hclean : Clean ⊆ Good) (hunits : (Good \ Clean).card ≤ L.card+R.card)
    {f gain d t C : ℝ} (hg : 0 < gain) (hd : 0 < d) (ht : 0 < t)
    (hq : let size := (L.card:ℝ)*R.card
      f^40*(n:ℝ)^24 < ((G.card:ℝ)/size)^40*size^12*gain^11)
    (hcert : d^11*C^22 ≤ f^40*t^11*(951664/10^6)^22)
    (hbad : let size := (L.card:ℝ)*R.card
      ((G \ Good).card:ℝ)/size ≤ discardedEnvelope ((G.card:ℝ)/size))
    (hpre : (31/1000)*Good.card ≤ C*Real.sqrt (d*(n:ℝ)^2/(t*gain))*Real.sqrt ((L.card:ℝ)*R.card))
    (hfinal : (Clean.card:ℝ) ≤ C*Real.sqrt (d*(n:ℝ)^2/(t*gain))*Real.sqrt ((L.card:ℝ)*R.card)) : False := by
  let size : ℝ := (L.card:ℝ)*R.card
  let ρ := (G.card:ℝ)/size
  let c := C*Real.sqrt (d*(n:ℝ)^2/(t*gain*size))
  obtain ⟨z,hz⟩ := he
  obtain ⟨hl,hr⟩ := Finset.mem_product.mp (hG hz)
  have ha : (0:ℝ) < L.card := by exact_mod_cast Finset.card_pos.mpr (show L.Nonempty from ⟨_,hl⟩)
  have hb : (0:ℝ) < R.card := by exact_mod_cast Finset.card_pos.mpr (show R.Nonempty from ⟨_,hr⟩)
  have hsize : 0 < size := mul_pos ha hb
  have hn' : (2:ℝ)^116 ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := (by norm_num : (0:ℝ) < 2^116).trans_le hn'
  have hgcard : (0:ℝ) < G.card := by exact_mod_cast Finset.card_pos.mpr (show G.Nonempty from ⟨z,hz⟩)
  have hρ : 0 < ρ := div_pos hgcard hsize
  have hcount : G.card ≤ L.card*R.card := (Finset.card_le_card hG).trans_eq (Finset.card_product _ _)
  have hρ1 : ρ ≤ 1 := (div_le_one hsize).mpr (by dsimp only [size]; exact_mod_cast hcount)
  have hQ := quality_to_operator hn₀ hsize hg hd.le ht hρ hq hcert
  change c < _ at hQ
  have heq : C*Real.sqrt (d*(n:ℝ)^2/(t*gain))*Real.sqrt size = c*size := by
    dsimp only [c]
    rw [← div_div (d*(n:ℝ)^2) (t*gain) size,Real.sqrt_div (show 0 ≤ d*(n:ℝ)^2/(t*gain) by positivity) size]
    conv_rhs => rhs; rw [← Real.sq_sqrt hsize.le]
    field_simp [(Real.sqrt_pos.mpr hsize).ne']
  change _ ≤ C*Real.sqrt (d*(n:ℝ)^2/(t*gain))*Real.sqrt size at hpre hfinal
  rw [heq] at hpre hfinal
  have hsum : ((G \ Good).card:ℝ)+Good.card=G.card := by exact_mod_cast Finset.card_sdiff_add_card_eq_card hgood
  have hsum' : ((Good \ Clean).card:ℝ)+Clean.card=Good.card := by exact_mod_cast Finset.card_sdiff_add_card_eq_card hclean
  have hρsize : ρ*size=G.card := div_mul_cancel₀ _ hsize.ne'
  change ((G \ Good).card:ℝ)/size ≤ discardedEnvelope ρ at hbad
  have hbad' := (div_le_iff₀ hsize).mp hbad
  have Hpre : 31/1000*(ρ-discardedEnvelope ρ) ≤ c := by
    apply (le_of_mul_le_mul_right (a := size) _ hsize)
    linarith only [hsum,hρsize,hbad',hpre]
  have hremove := unit_deletion_budget hn' ha hb (by exact_mod_cast hL) (by exact_mod_cast hR) hρ hρ1 hQ Hpre
  have hunit' : ((Good \ Clean).card:ℝ) ≤ (L.card:ℝ)+R.card := by exact_mod_cast hunits
  have hremove' : (L.card:ℝ)+R.card < (1/65)*ρ*size := by simpa only [size,mul_assoc] using hremove
  have Hfinal : (1-1/65)*ρ-discardedEnvelope ρ ≤ c := by
    apply (le_of_mul_le_mul_right (a := size) _ hsize)
    linarith only [hsum,hsum',hρsize,hbad',hfinal,hunit',hremove'.le]
  have hz1 : size/(n:ℝ)^2 ≤ 1 := (div_le_one (sq_pos_of_pos hn₀)).mpr
    (by simpa only [size,sq] using mul_le_mul (by exact_mod_cast hL : (L.card:ℝ) ≤ n) (by exact_mod_cast hR) hb.le hn₀.le)
  exact final_density_contradiction hρ.le hρ1 (div_nonneg hsize.le (sq_nonneg _)) hz1 hQ Hfinal

end LonelyRunner
