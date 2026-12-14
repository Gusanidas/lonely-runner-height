module

public import LonelyRunner.RatioFactors
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace LonelyRunner

/-- Select the largest admissible divisor. Multiplying it by even the smallest prime of
the remainder would exceed the budget. This gives the same stopping guarantee in either orientation. -/
theorem divisor_stopping {n m cap : ℕ} (hmC : m ≤ cap) (hlarge : cap < m*n) :
    ∃ d r, n=d*r ∧ 0 < d ∧ 1 < r ∧ m*d ≤ cap ∧ cap < m*d*r.minFac := by
  classical
  have hn : 0 < n := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hlarge
  let S := n.divisors.filter (fun d => m*d ≤ cap)
  have hS : S.Nonempty := ⟨1,Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩,by simpa using hmC⟩⟩
  let d := S.max' hS
  have hi := Finset.mem_filter.mp (S.max'_mem hS)
  have hd := Nat.dvd_of_mem_divisors hi.1
  obtain ⟨r,hr⟩ := hd
  have hd0 := Nat.pos_of_mem_divisors hi.1
  have hr0 : 0 < r := Nat.pos_of_mul_pos_left (hr ▸ hn)
  have hr1 : r ≠ 1 := by intro h; rw [h,mul_one] at hr; exact hlarge.not_ge (hr ▸ hi.2)
  have hp := Nat.minFac_prime hr1
  refine ⟨d,r,hr,hd0,by omega,hi.2,?_⟩
  by_contra! hsmall
  have hf : d*r.minFac ∈ S := Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨hr ▸ Nat.mul_dvd_mul_left d (Nat.minFac_dvd r),hn.ne'⟩,by simpa [mul_assoc] using hsmall⟩
  have hle : d*r.minFac ≤ d := S.le_max' _ hf
  exact (by simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt hd0 : d < d*r.minFac).not_ge hle

/-- If the joint small-prime part overflows, the residual charge is in exactly one of
the two orientations used in the per-edge estimate. -/
theorem small_ratio_overflow {a b C : ℕ} (hC : 0 < C) (h : C < a*b) :
    (∃ d r, a=d*r ∧ 0 < d ∧ 1 < r ∧ d ≤ C ∧ C < d*r.minFac) ∨
    (a ≤ C ∧ ∃ d r, b=d*r ∧ 0 < d ∧ 1 < r ∧ a*d ≤ C ∧ C < a*d*r.minFac) := by
  by_cases hsmall : a ≤ C
  · exact .inr ⟨hsmall,divisor_stopping hsmall h⟩
  · exact .inl (by simpa using divisor_stopping (m := 1) (n := a) hC (by simpa using lt_of_not_ge hsmall))

/-- Within a dyadic numerator band, cross products increase the common product cap by less than two. -/
theorem dyadic_ratio_height {i a b c d C : ℕ} (ha : 2^i ≤ a) (ha' : a < 2^(i+1))
    (hc : 2^i ≤ c) (hc' : c < 2^(i+1)) (hb : 0 < b) (hd : 0 < d) (hab : a*b ≤ C) (hcd : c*d ≤ C) :
    quotientHeight (a,b) (c,d) < 2*C := by
  have H1 : a < 2*c := by rw [pow_succ] at ha'; omega
  have H2 : c < 2*a := by rw [pow_succ] at hc'; omega
  apply (ratioHeight_le (a*d) (c*b)).trans_lt (max_lt _ _)
  · exact (Nat.mul_lt_mul_of_pos_right H1 hd).trans_le (by simpa [mul_assoc] using Nat.mul_le_mul_left 2 hcd)
  · exact (Nat.mul_lt_mul_of_pos_right H2 hb).trans_le (by simpa [mul_assoc] using Nat.mul_le_mul_left 2 hab)

/-- A fixed rational remainder cancels when comparing two neighbors in the same star. -/
theorem quotientHeight_common {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (x y : ℕ × ℕ) :
    quotientHeight (a*x.1,b*x.2) (a*y.1,b*y.2) = quotientHeight x y := by
  unfold quotientHeight
  change ratioHeight (a*x.1*(b*y.2)) (a*y.1*(b*x.2)) = _
  rw [show a*x.1*(b*y.2)=a*b*(x.1*y.2) by ring, show a*y.1*(b*x.2)=a*b*(y.1*x.2) by ring,
    ratioHeight_cancel (Nat.mul_pos ha hb)]

/-- Factoring out a part of bounded height preserves the remaining separation exponent. -/
theorem star_remaining_height {S U V e k : ℕ} (hk : k ≤ e) (hsep : 2^e < S) (hsmall : U ≤ 2^k)
    (hprod : S ≤ U*V) : 2^(e-k) < V := by
  by_contra! h
  exact hsep.not_ge (hprod.trans ((Nat.mul_le_mul hsmall h).trans_eq (by rw [← pow_add]; congr 1; omega)))

end LonelyRunner
