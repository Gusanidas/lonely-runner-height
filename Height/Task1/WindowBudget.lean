module

public import Height.Task1.Side
public import Height.Task1.Large

@[expose] public section

namespace Height.Work1
open Real Finset MeasureTheory
noncomputable section

def spanFactor (σ N : ℝ) := exp (16/σ * log N)
def stepFactor (σ N : ℝ) := N^3 * spanFactor σ N

variable {σ N k m X a b : ℝ}

lemma large_N (hs : 0 < σ) (hs' : σ < 1) (hl : (1000/σ)^2 ≤ N) : 16 ≤ N := by
  have h : 1000 ≤ 1000/σ := by rw [le_div_iff₀ hs]; linarith
  nlinarith

lemma large_log (hn : 16 ≤ N) : 2 ≤ log N := by
  have h := log_le_log (by norm_num : (0:ℝ) < 2^4) (by norm_num; exact hn : (2:ℝ)^4 ≤ N)
  rw [log_pow] at h
  norm_num at h
  linarith [log_half]

lemma span_gt (hs : 0 < σ) (hn : 16 ≤ N) : 1 < spanFactor σ N :=
  one_lt_exp_iff.mpr (mul_pos (by positivity) (log_pos (by linarith)))

lemma step_gt (hs : 0 < σ) (hn : 16 ≤ N) : 1 < stepFactor σ N := by
  have h := span_gt hs hn
  exact lt_of_lt_of_le h (le_mul_of_one_le_left (by linarith)
    (one_le_pow₀ (by linarith : 1 ≤ N)))

lemma log_step (hs : 0 < σ) (hs' : σ < 1) (hn : 16 ≤ N) :
    log (stepFactor σ N) ≤ 20/σ * log N := by
  have np : 0 < N := by linarith
  have q : 3+16/σ ≤ 20/σ := by field_simp; linarith
  unfold stepFactor spanFactor
  rw [log_mul (by positivity) (by positivity),log_pow,log_exp]
  norm_num
  linarith only [mul_le_mul_of_nonneg_right q (log_nonneg (by linarith : 1 ≤ N))]

lemma window_budget (hs : 0 < σ) (hs' : σ < 1) (hl : (1000/σ)^2 ≤ N)
    (hk : 0 < k) (km : k ≤ (1-σ)*N/2) (hm : 0 ≤ m) (mc : 2*m^2 ≤ k) :
    8*(1+log N) + m*(2/N*log (stepFactor σ N*(2*N))) +
      k*(2/N * log (spanFactor σ N) + 16/(N^2*k)) < log (spanFactor σ N) := by
  have hn := large_N hs hs' hl
  have np : 0 < N := by linarith
  have ln := large_log hn
  have lp : 0 < log N := by linarith
  have rp := step_gt hs hn
  have mn : m^2 ≤ N := by nlinarith [mul_pos hs np]
  have sz : m * (2/N) ≤ σ/500 := by
    have h : 1000*m ≤ N*σ := by
      apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
      rw [div_pow, div_le_iff₀ (by positivity)] at hl
      nlinarith only [mul_le_mul_of_nonneg_left hl np.le,
        mul_le_mul_of_nonneg_left mn (by norm_num : (0:ℝ) ≤ 1000^2)]
    field_simp
    linarith
  have logR : log (stepFactor σ N*(2*N)) ≤ 22/σ*log N := by
    rw [log_mul (by linarith) (by positivity),log_mul (by norm_num) np.ne']
    have h : 20/σ + 2 ≤ 22/σ := by field_simp; linarith
    linarith [log_step hs hs' hn,log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : 2 ≤ N),
      mul_le_mul_of_nonneg_right h lp.le]
  have mid : m*(2/N*log (stepFactor σ N*(2*N))) ≤ log N := by
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left logR (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right sz (by positivity)).trans ?_
    field_simp
    norm_num
  have fast : k*(2/N*log (spanFactor σ N)) ≤ (1-σ)*log (spanFactor σ N) := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (log_nonneg (span_gt hs hn).le)
    field_simp
    linarith
  have tail : k * (16/(N^2*k)) ≤ 1 := by field_simp; nlinarith
  have gap : σ * log (spanFactor σ N) = 16*log N := by
    rw [spanFactor, log_exp]
    field_simp
  rw [mul_add k]
  linarith only [gap,mid,fast,tail,ln]

/-- The discrepancy contribution after the cutoff RX. -/
lemma beyond_window (hn : 16 ≤ N) (hs : 0 < σ) (hk : 0 < k) (hX : 0 < X)
    (eb : b = k/(4*N^2*X)) (ea : a = b/spanFactor σ N)
    {v : ℕ} (hv : stepFactor σ N * X < v) (t : ℝ) :
    volume.real (window a b N t v) ≤ 2/N*log (spanFactor σ N) + 16/(N^2*k) := by
  have np : 0 < N := by linarith
  have ht := span_gt hs hn
  have tp : 0 < spanFactor σ N := by linarith
  have bp : 0 < b := by rw [eb]; positivity
  have ap : 0 < a := by rw [ea]; positivity
  have ab : a ≤ b := by rw [ea]; exact div_le_self bp.le ht.le
  have vp : (0:ℝ) < v := (mul_pos (lt_trans zero_lt_one (step_gt hs hn)) hX).trans hv
  refine (fast_window (by linarith : 2 < N) (Nat.cast_pos.mp vp) ap ab t).trans ?_
  rw [ea, log_div bp.ne' tp.ne', sub_sub_cancel, mul_add,add_comm]
  apply add_le_add le_rfl
  rw [eb]
  unfold stepFactor at hv
  field_simp
  linarith

end
end Height.Work1
