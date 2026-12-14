module

public import Height.Round2
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Numerical part of the halving argument. The deficit u is held fixed
over all three updates, even when intermediate stages gain speeds. -/
namespace Height.Halving
open Real MeasureTheory Finset

lemma exponential : exp 6000 < (2:ℝ)^9000 := by
  rw [← log_lt_log_iff (exp_pos _) (by positivity),log_exp,log_pow]
  norm_cast
  linarith [Real.log_two_gt_d9]

lemma error_budget {n A u : ℝ} (ha : 1 ≤ A) (hn : 100*A ≤ n) (hu : 1/(n+1) ≤ u) :
    (2*A+1)*(1/n^10) ≤ u^2/1000000 := by
  have h : 100 ≤ n := by linarith
  have np : 0 < n := by linarith
  have np' : 0 < n+1 := by linarith
  have large : 12000000 ≤ n^7 :=
    (by norm_num : (12000000:ℝ) ≤ 100^7).trans (pow_le_pow_left₀ (by norm_num) h _)
  apply le_trans _ (div_le_div_of_nonneg_right (pow_le_pow_left₀
    (by positivity : 0 ≤ 1/(n+1)) hu 2) (by norm_num : (0:ℝ) ≤ 1000000))
  field_simp
  have h1 : 2*A+1 ≤ 3*n := by linarith
  have h2 : n+1 ≤ 2*n := by linarith
  have h3 := mul_le_mul h1 (pow_le_pow_left₀ np'.le h2 2) (by positivity) (by positivity)
  linarith only [h3,mul_le_mul_of_nonneg_right large (by positivity : 0 ≤ n^3)]

lemma recurrence {n A u δ b s f b' : ℝ} (ha : 1 ≤ A) (hn : 100*A ≤ n)
    (hu : 1/(n+1) ≤ u) (hd : δ = 1/(1000000*A)) (he : exp 6000 ≤ A) (hs : 0 ≤ s)
    (lower : exp (-6000)*(f - 2*u^2/1000^2) - 18*δ*u^2 ≤ s)
    (upper : s ≤ 2*u*b + 2/n^10) (comp : b' ≤ f + 1/n^12) :
    b' ≤ 2*A*u*b + u^2/10000 := by
  have ap : 0 < A := by linarith
  have np : 1 ≤ n := by linarith
  have dp : 0 < δ := by rw [hd]; positivity
  have e : A*δ = 1/1000000 := by rw [hd]; field_simp
  have lo : f - 2*u^2/1000^2 ≤ exp 6000 * (s + 18*δ*u^2) := by
    rw [Real.exp_neg,sub_le_iff_le_add] at lower
    exact (inv_mul_le_iff₀ (exp_pos _)).mp lower
  have lo' := lo.trans (mul_le_mul_of_nonneg_right he (by positivity))
  have corr := congrArg (fun z : ℝ => z*u^2) e
  have err := error_budget ha hn hu
  have err' := one_div_le_one_div_of_le (by positivity : 0 < n^10)
    (pow_le_pow_right₀ np (by decide : 10 ≤ 12))
  rw [show 2/n^10 = 2*(1/n^10) by ring] at upper
  linarith only [comp,lo',mul_le_mul_of_nonneg_left upper ap.le,corr,err,err',sq_nonneg u]

lemma three {A u b₀ b₁ b₂ b₃ : ℝ} (ha : 1 ≤ A) (hu : 0 < u)
    (small : A^4*u ≤ 1/1000000) (h₀ : b₀ ≤ 1)
    (h₁ : b₁ ≤ 2*A*u*b₀ + u^2/10000)
    (h₂ : b₂ ≤ 2*A*u*b₁ + u^2/10000)
    (h₃ : b₃ ≤ 2*A*u*b₂ + u^2/10000) : b₃ < u^2/1000 := by
  have ap : 0 < A := by linarith
  have prod : A^3*u ≤ 1/1000000 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (by decide : 3 ≤ 4)) hu.le).trans small
  let r := 2*A*u
  have r0 : 0 ≤ r := by unfold r; positivity
  have r1 : r ≤ 1 := by
    have h : A ≤ A^4 := by simpa using pow_le_pow_right₀ ha (by decide : 1 ≤ 4)
    unfold r
    linarith [mul_le_mul_of_nonneg_right h hu.le]
  have cube : r^3 ≤ 8*u^2/1000000 := by
    unfold r
    linarith only [mul_le_mul_of_nonneg_right prod (sq_nonneg u)]
  have unfold3 : b₃ ≤ r^3 + u^2/10000*(1+r+r^2) := by
    change b₁ ≤ r*b₀ + _ at h₁
    change b₂ ≤ r*b₁ + _ at h₂
    change b₃ ≤ r*b₂ + _ at h₃
    linarith only [h₃,mul_le_mul_of_nonneg_left h₂ r0,
      mul_le_mul_of_nonneg_left h₁ (sq_nonneg r),
      mul_le_mul_of_nonneg_left h₀ (show 0 ≤ r^3 by positivity)]
  have sum : 1+r+r^2 ≤ 3 := by nlinarith
  linarith only [cube,unfold3,mul_le_mul_of_nonneg_left sum (sq_nonneg u),pow_pos hu 2]

theorem contradiction (strip : StripGoal) {d m : ℕ} (R : Fin m → Row d) {u θ b : ℝ}
    (hu : 0 < u) (small : 10*u ≤ θ)
    (hq : ∀ i, (R i).q = 1)
    (hp : ∀ i j, i ≠ j → transverse (R i).a (R j).a)
    (cls : ∀ i, volume.real (R i).forbid ≤ 1-θ+6*u/1000)
    (total : (∑ i, volume.real (R i).forbid) ≤ 2-u+6*u/1000)
    (comp : volume.real (formalSet 1 R) ≤ b + u^2/100)
    (low : b < u^2/1000) : False := by
  have h := strip R ((1/2-3/1000)*u) hq hp (by linarith)
    (fun i => by linarith [cls i]) (by linarith)
  linarith only [comp,low,h,pow_pos hu 2]

end Height.Halving
