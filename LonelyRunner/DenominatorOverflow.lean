module

public import LonelyRunner.OverflowClasses

@[expose] public section

namespace LonelyRunner

set_option maxRecDepth 4096
open Finset

private theorem denominator_budget (T : Finset (ℕ × ℕ))
    (hT : ∀ z ∈ T,z.1 ≤ 108 ∧ 1 < z.2 ∧ z.2.primeFactors ⊆ smallPrimes) :
    (∑ z ∈ T,Real.sqrt (z.2.minFac:ℝ)/Real.sqrt (z.2:ℝ)) ≤ 109*8129930 := by
  let A := T.image Prod.snd
  let w (n : ℕ) := Real.sqrt (n.minFac:ℝ)/Real.sqrt (n:ℝ)
  have he (n : ℕ) (hn : n ∈ A) : 1 < n ∧ n.primeFactors ⊆ smallPrimes := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hn; exact (hT z hz).2
  have H := (one_sided_smooth_overflow smallPrimes A (fun p hp => (mem_smallPrimeTable.mp (List.mem_toFinset.mp hp)).2) he).trans one_sided_euler_constant
  change (∑ n ∈ A,w n) ≤ _ at H
  have hcard (n : ℕ) : (T.filter (fun z => z.2=n)).card ≤ 109 := by
    apply (Finset.card_le_card_of_injOn Prod.fst (t := Finset.range 109) ?_ ?_).trans_eq (Finset.card_range _)
    · intro z hz; apply Finset.mem_range.mpr; have hh := (hT z (Finset.mem_filter.mp hz).1).1; omega
    · intro z hz z' hz' hf; exact Prod.ext hf ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hz').2.symm)
  change (∑ z ∈ T,w z.2) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to (fun z (hz : z ∈ T) => Finset.mem_image_of_mem Prod.snd hz)]
  apply le_trans _ (mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ) ≤ 109))
  rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro n _
  have K : (∑ z ∈ T.filter (fun z => z.2=n),w z.2)=((T.filter (fun z => z.2=n)).card:ℝ)*w n := by
    rw [Finset.sum_congr rfl (fun z hz => congrArg w (Finset.mem_filter.mp hz).2),Finset.sum_const,nsmul_eq_mul]
  rw [K]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard n) (by dsimp [w]; positivity)

/-- All edges overflowing during denominator selection, grouped by the numerator's dyadic
band and the unselected denominator. Each remainder has at most 109 possible bands. -/
theorem denominator_overflow_cost {G L R F N U V S} (H : RatioGeometry G L R F N U V S)
    {E : SpeedEdges} (hE : E ⊆ G) (hU : 0 < U) (hV : 0 < V) (hS : 0 < S)
    (hover : ∀ z ∈ E,(N z).1 ≤ 2^108 ∧ 2^108 < (N z).1*(N z).2) :
    (E.card:ℝ) ≤ (109*(1/Real.sqrt ((2:ℝ)^107))*8129930)*boxKernel (U*V/S)*Real.sqrt S*Real.sqrt ((L.card:ℝ)*R.card) := by
  let r := U*V/S
  let stop (z : ℕ × ℕ) := stoppedPart (N z).1 (N z).2
  let key (z : ℕ × ℕ) := (Nat.log 2 (N z).1,(stop z).2)
  let Y := E.image key
  let w (a : ℕ × ℕ) := Real.sqrt (a.2.minFac:ℝ)/Real.sqrt (a.2:ℝ)
  let scale := 1/Real.sqrt ((2:ℝ)^107)
  let Z := boxKernel r*Real.sqrt S*Real.sqrt ((L.card:ℝ)*R.card)
  have hscale : 0 ≤ scale := by dsimp [scale]; positivity
  have hZ : 0 ≤ Z := mul_nonneg (mul_nonneg (boxKernel_nonneg r) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hspec (z : ℕ × ℕ) (hz : z ∈ E) := stoppedPart_spec (m := (N z).1) (n := (N z).2) (hover z hz).1 (hover z hz).2
  have hs (z : ℕ × ℕ) (hz : z ∈ E) := H.small z (hE hz)
  have hY (a : ℕ × ℕ) (ha : a ∈ Y) : a.1 ≤ 108 ∧ 1 < a.2 ∧ a.2.primeFactors ⊆ smallPrimes := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨he,_,hr,_,_⟩ := hspec z hz
    obtain ⟨hn,hb,_,_,hs2⟩ := hs z hz
    have hdvd : (stop z).2 ∣ (N z).2 := ⟨(stop z).1,he.trans (mul_comm _ _)⟩
    have H := (Nat.pow_log_le_self 2 hn.ne').trans (hover z hz).1
    exact ⟨(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp H,hr,
      (Nat.primeFactors_mono hdvd hb.ne').trans (fun p hp => List.mem_toFinset.mpr (mem_smallPrimeTable.mpr ⟨hs2 p hp,(Nat.mem_primeFactors.mp hp).1⟩))⟩
  have HH := denominator_budget Y hY
  have allclasses : (E.card:ℝ) ≤ (∑ a ∈ Y,w a)*(scale*Z) := by
    rw [← one_mul (E.card:ℝ)]; apply sum_label_cost E key w; intro a ha
    let T := E.filter (fun z => key z=a)
    have hT (z : ℕ × ℕ) (hz : z ∈ T) := Finset.mem_filter.mp hz
    have hpart (z : ℕ × ℕ) (hz : z ∈ T) :
        (N z).2=(stop z).1*a.2 ∧ (2^a.1 ≤ (N z).1 ∧ (N z).1 < 2^(a.1+1)) ∧ 0 < (stop z).1 ∧
        (N z).1*(stop z).1 ≤ 2^108 ∧ 2^108 < (N z).1*(stop z).1*a.2.minFac := by
      obtain ⟨hzE,he⟩ := hT z hz
      have hh := hspec z hzE
      have hkey₁ : Nat.log 2 (N z).1=a.1 := (Prod.ext_iff.mp he).1
      have hkey₂ : (stop z).2=a.2 := (Prod.ext_iff.mp he).2
      change (N z).2=(stop z).1*(stop z).2 ∧ _ at hh
      refine ⟨hh.1.trans (congrArg ((stop z).1*·) hkey₂),?_,hh.2.1,hh.2.2.2.1,?_⟩
      · rw [← hkey₁]; exact ⟨Nat.pow_log_le_self _ (hs z hzE).1.ne',Nat.lt_pow_succ_log_self (by decide) _⟩
      · rw [← hkey₂]; exact hh.2.2.2.2
    have ha' := hY a ha
    have h2 : (0:ℝ) < a.2 := by exact_mod_cast Nat.zero_lt_one.trans ha'.2.1
    have hp : (0:ℝ) < a.2.minFac := by exact_mod_cast Nat.minFac_pos a.2
    let α : ℝ := 2^a.1
    let β := (a.2:ℝ)*2^107/(α*a.2.minFac)
    have hα : 0 < α := by dsimp [α]; positivity
    have hβ : 0 < β := by dsimp [β]; positivity
    have Hc := labelled_distinct_bound H ((Finset.filter_subset _ E).trans hE) hU hV hS hα hβ (mul_pos hα hβ)
      (fun z hz => by
        obtain ⟨hN,hbin,hd,_,hstop⟩ := hpart z hz
        have hstop' : (2:ℝ)^108 ≤ ((N z).1:ℝ)*(stop z).1*a.2.minFac := by exact_mod_cast hstop.le
        have hA : α ≤ (N z).1 := by dsimp [α]; exact_mod_cast hbin.1
        have hA' : ((N z).1:ℝ) ≤ 2*α := by
          have h : (N z).1 ≤ 2*2^a.1 := by simpa only [pow_succ,mul_comm (2^a.1)] using hbin.2.le
          dsimp [α]; exact_mod_cast h
        have hB : β ≤ (N z).2 := by
          apply (div_le_iff₀ (mul_pos hα hp)).mpr
          rw [hN,Nat.cast_mul]
          have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA' (Nat.cast_nonneg (stop z).1)) hp.le
          have hv : (2:ℝ)^107 ≤ α*((stop z).1:ℝ)*a.2.minFac := by nlinarith only [hstop',hc]
          nlinarith only [mul_le_mul_of_nonneg_left hv h2.le]
        exact ⟨hA,hB,mul_le_mul hA hB hβ.le (Nat.cast_nonneg _)⟩)
      (fun z hz z' hz' => by
        obtain ⟨hn₁,bin₁,d₁,hl₁,_⟩ := hpart z hz; obtain ⟨hn₂,bin₂,d₂,hl₂,_⟩ := hpart z' hz'
        have e1 : N z=(1*(N z).1,a.2*(stop z).1) := Prod.ext (one_mul _).symm (hn₁.trans (mul_comm _ _))
        have e2 : N z'=(1*(N z').1,a.2*(stop z').1) := Prod.ext (one_mul _).symm (hn₂.trans (mul_comm _ _))
        rw [e1,e2,quotientHeight_common (by decide : 0<1) (Nat.zero_lt_one.trans ha'.2.1) ((N z).1,(stop z).1) ((N z').1,(stop z').1)]
        exact (dyadic_ratio_height bin₁.1 bin₁.2 bin₂.1 bin₂.2 d₁ d₂ hl₁ hl₂).le.trans_eq (by norm_num))
    have hratio : (U/α)*(V/β)/(S/(α*β))=r := by dsimp [r]; field_simp
    rw [hratio,Real.sqrt_div hS.le] at Hc
    have heq : Real.sqrt (α*β)=Real.sqrt (a.2:ℝ)*Real.sqrt ((2:ℝ)^107)/Real.sqrt (a.2.minFac:ℝ) := by
      have H : α*β=(a.2:ℝ)*2^107/a.2.minFac := by dsimp [β]; field_simp
      rw [H,Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity)]
    rw [heq] at Hc
    rw [one_mul]; apply Hc.trans_eq
    dsimp [w,scale,Z]; simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]; ring
  exact allclasses.trans ((mul_le_mul_of_nonneg_right HH (mul_nonneg hscale hZ)).trans_eq (by ring))

end LonelyRunner
