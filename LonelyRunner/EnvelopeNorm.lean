module

public import LonelyRunner.Schur
public import LonelyRunner.NeighborKernel

@[expose] public section

namespace LonelyRunner

/-- Axis/interior coefficient of the separated adjacency estimate. -/
noncomputable def separatedNorm (R a b : ℝ) :=
  let j := b*boxKernel R
  let i := 2*a*(1+min 1 (Real.sqrt (R/1270)))
  min (4*a+j) ((i+j+Real.sqrt ((i-j)^2+16*a*j))/2)

theorem separatedNorm_nonneg {R a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ separatedNorm R a b := by
  have H := boxKernel_nonneg R
  have H' : 0 ≤ min 1 (Real.sqrt (R/1270)) := le_min (by norm_num) (Real.sqrt_nonneg _)
  unfold separatedNorm; apply le_min <;> positivity

/-- A rational upper bound on the positive eigenvalue is checked by one determinant. -/
theorem separatedNorm_upper {R a b K s d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hK : boxKernel R ≤ K) (hs : min 1 (Real.sqrt (R/1270)) ≤ s)
    (hd : 4*a+b*K ≤ d ∨ (2*a*(1+s) ≤ d ∧ b*K ≤ d ∧
      4*a*(b*K) ≤ (d-2*a*(1+s))*(d-b*K))) : separatedNorm R a b ≤ d := by
  let i := 2*a*(1+min 1 (Real.sqrt (R/1270)))
  let j := b*boxKernel R
  let I := 2*a*(1+s)
  let J := b*K
  have hI : i ≤ I := mul_le_mul_of_nonneg_left (add_le_add_right hs _) (by positivity)
  have hJ : j ≤ J := mul_le_mul_of_nonneg_left hK hb
  rcases hd with h|⟨hi,hj,he⟩
  · exact (min_le_left _ _).trans ((add_le_add_right hJ _).trans h)
  apply (min_le_right _ _).trans
  change (i+j+Real.sqrt ((i-j)^2+16*a*j))/2 ≤ d
  have hdI := hI.trans hi
  have hdJ := hJ.trans hj
  have H := mul_le_mul (sub_le_sub_left hI d) (sub_le_sub_left hJ d) (sub_nonneg.mpr hj) (sub_nonneg.mpr hdI)
  have H' := (mul_le_mul_of_nonneg_left hJ (by positivity : 0 ≤ 4*a)).trans (he.trans H)
  have hdisc : Real.sqrt ((i-j)^2+16*a*j) ≤ 2*d-i-j :=
    (Real.sqrt_le_left (by linarith)).mpr (by nlinarith only [H'])
  linarith only [hdisc]

/-- Short polynomial lower bound for the exponential, sufficient on a dyadic log mantissa. -/
def expLower (x : ℚ) : ℚ := 1+x+x^2/2+x^3/6+x^4/24+x^5/120+x^6/720

private theorem expLower_sound {x : ℚ} (hx : 0 ≤ x) : (expLower x:ℝ) ≤ Real.exp x := by
  have H := Real.sum_le_exp_of_nonneg (by exact_mod_cast hx : 0 ≤ (x:ℝ)) 7
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.factorial_succ,Nat.factorial_zero] at H
  push_cast at H
  unfold expLower; push_cast
  norm_num at H; linarith only [H]

/-- Check the square-root or logarithmic bound for the weighted rectangle kernel. -/
def kernelReceipt (r k u : ℚ) (m : ℕ) : Prop :=
  0 ≤ k ∧ (16*r ≤ k^2 ∨ (0 ≤ u ∧ max r (37/5) ≤ 2^m*expLower u ∧ 2+21/5*((m:ℚ)*(693148/10^6)+u) ≤ k))

instance (r k u : ℚ) (m : ℕ) : Decidable (kernelReceipt r k u m) := by unfold kernelReceipt; infer_instance

theorem kernelReceipt_sound {r k u : ℚ} {m : ℕ} (h : kernelReceipt r k u m) : boxKernel (r:ℝ) ≤ (k:ℝ) := by
  have hk : (0:ℝ) ≤ k := by exact_mod_cast h.1
  rcases h.2 with H|⟨hu,hr,hl⟩
  · apply (min_le_left _ _).trans
    have H' : 16*(r:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast H
    have HH : Real.sqrt (r:ℝ) ≤ (k:ℝ)/4 := (Real.sqrt_le_left (by positivity)).mpr (by nlinarith only [H'])
    linarith
  apply (min_le_right _ _).trans
  have hr' : max (r:ℝ) (37/5) ≤ 2^m*(expLower u:ℝ) := by
    simpa only [Rat.cast_max,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hr
  have H := hr'.trans (mul_le_mul_of_nonneg_left (expLower_sound hu) (by positivity))
  have hpos : (0:ℝ) < max (r:ℝ) (37/5) := (by norm_num : (0:ℝ) < 37/5).trans_le (le_max_right _ _)
  have H' := Real.log_le_log hpos H
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_pow,Real.log_exp] at H'
  have hlog : Real.log 2 ≤ 693148/10^6 := by linarith [Real.log_two_lt_d9]
  have hl' : 2+21/5*((m:ℝ)*(693148/10^6)+(u:ℝ)) ≤ k := by
    simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hl
  have hm := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) m)
  nlinarith only [H',hl',hm]

/-- Check the axis upper bound together with the axis/interior matrix norm. -/
def normReceipt (r a b k s d : ℚ) : Prop :=
  0 ≤ s ∧ (1 ≤ s ∨ r ≤ 1270*s^2) ∧ (4*a+b*k ≤ d ∨
    (2*a*(1+s) ≤ d ∧ b*k ≤ d ∧ 4*a*(b*k) ≤ (d-2*a*(1+s))*(d-b*k)))

instance (r a b k s d : ℚ) : Decidable (normReceipt r a b k s d) := by unfold normReceipt; infer_instance

theorem normReceipt_sound_of_le {R : ℝ} {r a b k s d : ℚ} (hR : R ≤ (r:ℝ)) (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : boxKernel R ≤ k)
    (h : normReceipt r a b k s d) : separatedNorm R a b ≤ d := by
  apply separatedNorm_upper (by exact_mod_cast ha) (by exact_mod_cast hb) hK (s := (s:ℝ))
  · rcases h.2.1 with h1|h1
    · exact (min_le_left _ _).trans (by exact_mod_cast h1)
    · apply (min_le_right _ _).trans
      apply (Real.sqrt_le_left (by exact_mod_cast h.1 : 0 ≤ (s:ℝ))).mpr
      have H : (r:ℝ) ≤ 1270*(s:ℝ)^2 := by exact_mod_cast h1
      linarith only [hR,H]
  · rcases h.2.2 with H|⟨H,J,K⟩
    · left; exact_mod_cast H
    · right; exact ⟨by exact_mod_cast H,by exact_mod_cast J,by exact_mod_cast K⟩

end LonelyRunner
