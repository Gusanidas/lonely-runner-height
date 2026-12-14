module

public import LonelyRunner.DenseGeometry

@[expose] public section

namespace LonelyRunner

def varianceQ (t : ℚ) := Int.fract t*(1-Int.fract t)

/-- Rational evaluation of the same circle correction used in the dense estimate. -/
def denseDeviationQ (t : ℚ) : ℚ :=
  (denseTable.rows.map (fun r => denseTable.weight r*(denseTable.base r/denseTable.top r*varianceQ (denseTable.top r*t)
    -varianceQ (denseTable.base r*t)))).sum

theorem denseDeviationQ_cast (t : ℚ) : (denseDeviationQ t:ℝ)=denseDeviation t := by
  let f (r : RadiusRow) := denseTable.weight r*(denseTable.base r/denseTable.top r*varianceQ (denseTable.top r*t)
      -varianceQ (denseTable.base r*t))
  have J := congrArg (fun q : ℚ => (q:ℝ)) (Fin.sum_univ_fun_getElem denseTable.rows f).symm
  simpa only [denseDeviationQ,denseDeviation,mixtureDeviation,RadiusTable.W,RadiusTable.A,RadiusTable.B,RadiusTable.row,
    f,varianceQ,sawtoothVariance,Rat.cast_sum,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_one,Rat.cast_fract] using J

def inRangeAt (a b : ℚ) : Bool :=
  let center := denseDeviationQ ((a+b)/2)
  let err := (1194600/10^6)*(b-a)/2
  decide (-181966/10^6 ≤ center-err ∧ center+err ≤ 158624/10^6)

def rangeCheck : ℕ → ℚ → ℚ → Bool
  | 0,a,b => inRangeAt a b
  | k+1,a,b => inRangeAt a b || (rangeCheck k a ((a+b)/2) && rangeCheck k ((a+b)/2) b)

private theorem local_range {a b : ℚ} (ha : 0 ≤ a) (hc : inRangeAt a b=true) {t : ℝ} (ht : (a:ℝ) ≤ t) (ht' : t ≤ b) :
    -181966/10^6 ≤ denseDeviation t ∧ denseDeviation t ≤ 158624/10^6 := by
  let m := (a+b)/2
  have H := of_decide_eq_true hc
  change -181966/10^6 ≤ denseDeviationQ m-(1194600/10^6)*(b-a)/2 ∧
    denseDeviationQ m+(1194600/10^6)*(b-a)/2 ≤ 158624/10^6 at H
  have HL := (Rat.cast_le (K := ℝ)).mpr H.1
  have HR := (Rat.cast_le (K := ℝ)).mpr H.2
  simp only [Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_add,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_neg,denseDeviationQ_cast] at HL HR
  have ha' : 0 ≤ (a:ℝ) := by exact_mod_cast ha
  have hm : (m:ℝ)=((a:ℝ)+(b:ℝ))/2 := by simp [m]
  have hm0 : 0 ≤ (m:ℝ) := by linarith
  by_cases h : (m:ℝ) ≤ t
  · have H := abs_le.mp (dense_deviation_lipschitz hm0 h)
    constructor <;> linarith only [H.1,H.2,HL,HR,hm,ht,ht']
  · have H := abs_le.mp (dense_deviation_lipschitz (ha'.trans ht) (le_of_not_ge h))
    constructor <;> linarith only [H.1,H.2,HL,HR,hm,ht,ht']

theorem range_sound (depth : ℕ) (a b : ℚ) (ha : 0 ≤ a) (hab : a ≤ b) (h : rangeCheck depth a b=true)
    {t : ℝ} (ht : (a:ℝ) ≤ t) (ht' : t ≤ b) : -181966/10^6 ≤ denseDeviation t ∧ denseDeviation t ≤ 158624/10^6 := by
  induction depth generalizing a b with
  | zero => exact local_range ha h ht ht'
  | succ k ih =>
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact local_range ha h ht ht'
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    by_cases H : t ≤ (((a+b)/2:ℚ):ℝ)
    · exact ih a _ ha (by linarith) hl ht H
    · exact ih _ b (by linarith) (by linarith) hr (le_of_not_ge H) ht'

end LonelyRunner
