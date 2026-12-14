module

public import LonelyRunner.ChebyshevBound

@[expose] public section

open MeasureTheory Set Real

namespace LonelyRunner

private theorem theta_large {x : ℝ} (hx : (2:ℝ)^53 ≤ x) : Chebyshev.theta x ≤ (10741/10000)*x := by
  have hx0 : 0 ≤ x := by linarith [show (0:ℝ) ≤ 2^53 by norm_num]
  have hp := psi_mod210 ⌊x⌋₊
  rw [← Chebyshev.psi_eq_psi_coe_floor] at hp
  have hfl := Nat.floor_le hx0
  have hh := Real.sqrt_le_sqrt hfl
  have hl : 1000000 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) hx0).mpr (by norm_num at hx ⊢; linarith)
  have hsmall : 1000000*Real.sqrt x ≤ x := by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (Real.sqrt_nonneg x),Real.sq_sqrt hx0]
  exact (Chebyshev.theta_le_psi x).trans (by nlinarith only [hp,hfl,hh,hsmall])

private theorem theta_lower_at_scale {e : ℕ} (he : e = 53 ∨ e = 87) :
    (68/100:ℝ)*2^e ≤ Chebyshev.theta ((2:ℝ)^e) := by
  have H := Chebyshev.theta_ge (2^e)
  push_cast at H
  rw [Real.log_pow] at H
  have hM : (2:ℝ)^53 ≤ 2^e := by rcases he with rfl | rfl <;> norm_num
  have he' : (e:ℝ) ≤ 87 := by rcases he with rfl | rfl <;> norm_num
  have hlog : Real.log ((2:ℝ)^e+1) ≤ 88 := by
    have H := Real.log_le_log (by positivity : 0 < (2:ℝ)^e+1) (show (2:ℝ)^e+1 ≤ 2^(e+1) by rw [pow_succ]; linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := e)])
    rw [Real.log_pow] at H; push_cast at H
    nlinarith [Real.log_two_lt_d9,mul_nonneg (sub_nonneg.mpr he') (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  have hL : (693/1000:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogM : (e:ℝ)*Real.log 2 ≤ 87 := by nlinarith [mul_le_mul he' (by linarith [Real.log_two_lt_d9] : Real.log 2 ≤ 1) (Real.log_nonneg (by norm_num)) (by norm_num)]
  have hs : 1000000 ≤ Real.sqrt ((2:ℝ)^e) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by norm_num at hM ⊢; linarith)
  have hsq := Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2^e)
  have hroot := Real.sqrt_nonneg ((2:ℝ)^e)
  nlinarith only [H,hlog,mul_nonneg (sub_nonneg.mpr hL) (by positivity : (0:ℝ) ≤ 2^e),
    mul_nonneg (sub_nonneg.mpr hlogM) hroot, mul_nonneg (sub_nonneg.mpr hs) hroot,hsq,hM]

/-- Partial summation over `(M,X]`, retaining the subtraction of the primes below `M`. -/
theorem primeCounting_interval_upper {M X C β : ℝ} (hM : 2 ≤ M) (hX : M ≤ X) (hC : 0 ≤ C)
    (hlo : β*M ≤ Chebyshev.theta M) (hup : ∀ t ∈ Icc M X, Chebyshev.theta t ≤ C*t) :
    (Nat.primeCounting ⌊X⌋₊ : ℝ) - Nat.primeCounting ⌊M⌋₊ ≤
      C*X/log X-β*M/log M + C*(X-M)/(log M)^2 := by
  let f (t : ℝ) := Chebyshev.theta t/(t*log t^2)
  have hi {l r : ℝ} (hl : 2 ≤ l) (hr : l ≤ r) : IntervalIntegrable f volume l r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr]
    exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq r).mono_set (fun _ hx => ⟨hl.trans hx.1.le,hx.2⟩)
  have hML := Real.log_pos (by linarith : 1 < M)
  have hXL := Real.log_pos (by linarith : 1 < X)
  have hsub := intervalIntegral.integral_add_adjacent_intervals (hi (l := 2) le_rfl hM) (hi hM hX)
  have hInt := intervalIntegral.integral_mono_on hX (hi hM hX) (intervalIntegrable_const (c := C/(log M)^2))
    (fun t (ht : t ∈ Icc M X) => show f t ≤ C/(log M)^2 by
      have ht0 : 0 < t := by linarith [ht.1]
      have htlog := Real.log_le_log (by linarith : 0 < M) ht.1
      have htL := hML.trans_le htlog
      have htheta := hup t ht
      dsimp [f]
      apply (div_le_div_iff₀ (mul_pos ht0 (sq_pos_of_pos htL)) (sq_pos_of_pos hML)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right htheta (sq_nonneg (log M)),
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hML.le htlog 2) (mul_nonneg hC ht0.le)])
  rw [intervalIntegral.integral_const,smul_eq_mul] at hInt
  rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral (hM.trans hX), Chebyshev.primeCounting_eq_theta_div_log_add_integral hM]
  change Chebyshev.theta X/log X + (∫ t in (2:ℝ)..X, f t) - (Chebyshev.theta M/log M + (∫ t in (2:ℝ)..M, f t)) ≤ _
  rw [← hsub]
  calc
    _ ≤ C*X/log X - β*M/log M + (X-M)*(C/(log M)^2) := by
      linarith only [hInt,div_le_div_of_nonneg_right hlo hML.le,div_le_div_of_nonneg_right (hup X ⟨hX,le_rfl⟩) hXL.le]
    _ = _ := by ring

private theorem dyadic_band {M X : ℝ} (h : M ≤ X) :
    ∃ k : Fin 9, (2:ℝ)^k.val*M ≤ X ∧ (k.val = 8 ∨ X ≤ 2^(k.val+1)*M) := by
  classical
  let S := (Finset.range 9).filter (fun k : ℕ => (2:ℝ)^k*M ≤ X)
  have hs : S.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨by decide,by simpa using h⟩⟩
  let k := S.max' hs
  have hk := Finset.mem_filter.mp (S.max'_mem hs)
  have h9 := Finset.mem_range.mp hk.1
  refine ⟨⟨k,h9⟩,hk.2,?_⟩
  by_cases he : k = 8
  · exact Or.inl he
  · apply Or.inr; by_contra! hlt
    have H := S.le_max' (k+1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hlt.le⟩)
    change k+1 ≤ k at H; omega

private def bandCoefficient (e k : ℕ) : ℚ :=
  (10741/10000)*(e:ℚ)/(e+k) + (10741/10000)/((693/1000)*e) - if k = 8 then 0 else (68/100)/(2:ℚ)^(k+1)

private theorem band_coefficients : ∀ k : Fin 9, bandCoefficient 53 k ≤ 1024/1000 ∧ bandCoefficient 87 k ≤ 1024/1000 := by decide +kernel

/-- The prime-count estimate needed for both R3 packing scales. Keeping the lower
endpoint in Abel summation makes the mod-210 bound sufficient. -/
theorem packing_prime_count {e : ℕ} (he : e = 53 ∨ e = 87) {X : ℝ} (hX : (2:ℝ)^e ≤ X) :
    (Nat.primeCounting ⌊X⌋₊ : ℝ) - Nat.primeCounting (2^e) ≤ (1024/1000)*X/((e:ℝ)*log 2) := by
  let M := (2:ℝ)^e
  let C := (10741:ℝ)/10000
  let β := (68:ℝ)/100
  have hM : 2 ≤ M := by rcases he with rfl | rfl <;> norm_num [M]
  have hM53 : (2:ℝ)^53 ≤ M := by rcases he with rfl | rfl <;> norm_num [M]
  have hep : (0:ℝ) < e := by rcases he with rfl | rfl <;> norm_num
  have hM0 : 0 < M := by linarith
  have hX0 := hM0.trans_le hX
  have hML := Real.log_pos (by linarith : 1 < M)
  have hXL := Real.log_pos (by linarith : 1 < X)
  have H := primeCounting_interval_upper (M := M) (X := X) (C := C) hM hX (by norm_num [C])
    (theta_lower_at_scale he) (fun t ht => theta_large (hM53.trans ht.1))
  have hfloor : ⌊M⌋₊ = 2^e := by dsimp [M]; exact_mod_cast Nat.floor_natCast (R := ℝ) (2^e)
  rw [hfloor] at H
  obtain ⟨k,hk,hk'⟩ := dyadic_band hX
  have hlog2 : 693/1000 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogM : log M = (e:ℝ)*log 2 := Real.log_pow _ _
  have hlogX := Real.log_le_log (by positivity : 0 < (2:ℝ)^k.val*M) hk
  rw [Real.log_mul (by positivity) hM0.ne',Real.log_pow,hlogM] at hlogX
  have hden : 0 < (e:ℝ)+k.val := by positivity
  have hmain : C*X/log X ≤ (X/log M)*(C*e/(e+k.val)) := by
    rw [hlogM]; apply (div_le_iff₀ hXL).mpr
    field_simp
    have := mul_le_mul_of_nonneg_left hlogX (by norm_num [C] : 0 ≤ C)
    nlinarith only [this]
  have herror : C*(X-M)/(log M)^2 ≤ (X/log M)*(C/((693/1000)*e)) := by
    have hden' : (0:ℝ) < (693/1000)*e := by positivity
    have hsmall : (693/1000:ℝ)*e ≤ log M := by rw [hlogM]; nlinarith [mul_le_mul_of_nonneg_left hlog2 hep.le]
    calc
      _ ≤ C*X/(log M)^2 := by gcongr; linarith
      _ = (X/log M)*(C/log M) := by ring
      _ ≤ _ := by gcongr
  have hneg : (X/log M)*(if k.val=8 then 0 else β/2^(k.val+1)) ≤ β*M/log M := by
    split_ifs with hs
    · simp only [mul_zero]; dsimp [β]; positivity
    · have hlim := hk'.resolve_left hs
      have := mul_le_mul_of_nonneg_left hlim (by norm_num [β] : 0 ≤ β)
      field_simp; nlinarith only [this]
  have hco : bandCoefficient e k ≤ (1024/1000 : ℚ) := by
    rcases he with rfl | rfl; exact (band_coefficients k).1; exact (band_coefficients k).2
  have hc : C*e/(e+k.val) + C/((693/1000)*e) - (if k.val=8 then 0 else β/2^(k.val+1)) ≤ (1024/1000:ℝ) := by
    have hh : ((bandCoefficient e k:ℚ):ℝ) ≤ ((1024/1000:ℚ):ℝ) := by exact_mod_cast hco
    simpa [bandCoefficient,C,β,apply_ite] using hh
  rw [← hlogM]
  change _ ≤ C*X/log X-β*M/log M + C*(X-M)/(log M)^2 at H
  calc
    _ ≤ (X/log M)*(C*e/(e+k.val) + C/((693/1000)*e) - (if k.val=8 then 0 else β/2^(k.val+1))) := by
      rw [mul_sub, mul_add]; linarith only [H,hmain,herror,hneg]
    _ ≤ (X/log M)*(1024/1000) := mul_le_mul_of_nonneg_left hc (div_nonneg hX0.le hML.le)
    _ = _ := by ring

/-- Positive integers up to `X` whose prime factors all exceed `M`. -/
def roughUpTo (M X : ℕ) : Finset ℕ := (Finset.Icc 1 X).filter (fun n => ∀ p ∈ n.primeFactors, M < p)

/-- Up to `M²`, every rough integer other than one is prime. -/
theorem roughUpTo_card_le_primes {M X : ℕ} (hM : M ≤ X) (hX : X ≤ M^2) :
    (roughUpTo M X).card ≤ 1 + (Nat.primeCounting X - Nat.primeCounting M) := by
  have hsub : roughUpTo M X ⊆ insert 1 (Nat.primesLE X \ Nat.primesLE M) := by
    intro n hn
    obtain ⟨hb,hr⟩ := Finset.mem_filter.mp hn
    have hb' := Finset.mem_Icc.mp hb
    by_cases h : n = 1
    · exact Finset.mem_insert.mpr (.inl h)
    · have hfac := Nat.minFac_prime h
      have hm : M < n.minFac := hr _ (Nat.mem_primeFactors.mpr ⟨hfac,Nat.minFac_dvd n,by omega⟩)
      have hn' : n.Prime := by
        by_contra! hcomp
        have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hcomp
        exact (not_lt_of_ge ((hs.trans hb'.2).trans hX)) (Nat.pow_lt_pow_left hm (by decide : 2 ≠ 0))
      rw [hn'.minFac_eq] at hm
      exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hb'.2,hn'⟩,fun hc => hm.not_ge (Nat.mem_primesLE.mp hc).1⟩)
  have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hp : Nat.primesLE M ⊆ Nat.primesLE X := fun p hp => Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hM,(Nat.mem_primesLE.mp hp).2⟩
  rw [Finset.card_sdiff_of_subset hp,Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting] at hle
  omega

/-- R3's prime-range rough-density bound at both exponents used in its packing argument. -/
theorem rough_density_prime_range {e X : ℕ} (he : e = 53 ∨ e = 87) (hM : 2^e ≤ X) (hX : X ≤ (2^e)^2) :
    ((roughUpTo (2^e) X).card:ℝ) ≤ ((1024/1000)/((e:ℝ)*log 2) + 1/(2:ℝ)^e)*X := by
  have H := packing_prime_count (X := (X:ℝ)) he (by exact_mod_cast hM)
  rw [Nat.floor_natCast] at H
  have hc := roughUpTo_card_le_primes hM hX
  have hcount : ((roughUpTo (2^e) X).card : ℝ) ≤ 1 + ((Nat.primeCounting X:ℝ) - Nat.primeCounting (2^e)) := by
    exact_mod_cast (show ((roughUpTo (2^e) X).card : ℤ) ≤ 1 + ((Nat.primeCounting X:ℤ)-Nat.primeCounting (2^e)) by
      simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_sub (Nat.monotone_primeCounting hM)] using (Int.ofNat_le.mpr hc))
  have hunit : (1:ℝ) ≤ (X:ℝ)/2^e := (one_le_div (by positivity)).mpr (by exact_mod_cast hM)
  calc
    _ ≤ 1 + (1024/1000)*X/((e:ℝ)*log 2) := by linarith only [hcount,H]
    _ ≤ X/(2:ℝ)^e + (1024/1000)*X/((e:ℝ)*log 2) := by linarith only [hunit]
    _ = _ := by ring

end LonelyRunner
