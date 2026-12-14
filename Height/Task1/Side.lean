module

public import Height.Task1.Square
public import Height.Task1.LogWindows

@[expose] public section

namespace Height.Work1
open Real Finset MeasureTheory
noncomputable section

variable {N t t' a b X R : ℝ} {v : ℕ}

lemma reflected (e : t' = t ∨ t' = -t) (v : ℕ) (m : ℤ) :
    ∃ n : ℤ, |v*t'-m| = |v*t-n| := by
  rcases e with rfl|rfl
  · exact ⟨m,rfl⟩
  · exact ⟨-m,by rw [mul_neg,Int.cast_neg,← abs_neg]; congr 1; ring⟩

/-- At most one tested speed can have error below two. Reflect the time
if necessary so that this speed moves away from its nearest integer. -/
lemma choose_side {W : Speeds} (hn : 8 ≤ N) (sep : Separated W (error N t)) :
    ∃ t' : ℝ, (t' = t ∨ t' = -t) ∧ ∀ v ∈ W, ∀ u : ℝ, 0 < u →
      Hit N (v*t'+u) → error N t v / (2*N) ≤ u := by
  have np : 0 < N := by linarith
  have side : ∃ t' : ℝ, (t' = t ∨ t' = -t) ∧ ∀ v ∈ W, error N t v < 2 →
      ∃ m : ℤ, 1/N < v*t'-m ∧ v*t'-m ≤ 1/2 := by
    by_cases h : ∃ v ∈ W, error N t v < 2
    · obtain ⟨v,hv,small⟩ := h
      have uniq (w) (hw : w ∈ W) (e : error N t w < 2) : w = v := by
        by_contra ne
        have a := sep.gap w hw v hv ne
        rw [lt_abs] at a
        rcases a with a|a <;> linarith [sep.gt v hv,sep.gt w hw]
      let m := round ((v:ℝ)*t)
      have dist : 1/N < |v*t-m| := by
        rw [div_lt_iff₀ np,mul_comm]
        exact sep.gt v hv
      have d : |v*t-m| ≤ 1/2 := abs_sub_round _
      rcases lt_abs.mp dist with h1|h1
      · refine ⟨t, Or.inl rfl,fun w hw e => ?_⟩
        rw [uniq w hw e]
        exact ⟨m,h1,(abs_le.mp d).2⟩
      · refine ⟨-t, Or.inr rfl,fun w hw e => ?_⟩
        rw [uniq w hw e]
        exact ⟨-m,by rw [mul_neg,Int.cast_neg]; constructor <;> linarith [(abs_le.mp d).1]⟩
    · exact ⟨t,Or.inl rfl,fun v hv e => (h ⟨v,hv,e⟩).elim⟩
  obtain ⟨s,sign,good⟩ := side
  refine ⟨s,sign,?_⟩
  rintro w hw u hu ⟨n,near⟩
  have hl := abs_le.mp near
  rw [div_le_iff₀ (by positivity : 0 < 2*N)]
  by_cases h : error N t w < 2
  · obtain ⟨m,lo,hi⟩ := good w hw h
    have gt : (m:ℝ) < n := by linarith
    have step : (m:ℝ)+1 ≤ n := by exact_mod_cast (show m+1 ≤ n by
      have : m < n := by exact_mod_cast gt
      omega)
    have eps : 1/N ≤ 1/8 := one_div_le_one_div_of_le (by norm_num) hn
    nlinarith [mul_le_mul_of_nonneg_right hn hu.le]
  · obtain ⟨m,eq⟩ := reflected sign w n
    have d : |w*t-m| ≤ 1/N + u := by rw [← eq,abs_le]; constructor <;> linarith
    have a := mul_le_mul_of_nonneg_left ((round_le _ m).trans d) np.le
    rw [mul_add, mul_one_div_cancel np.ne'] at a
    unfold error at *
    linarith

def window (a b N t : ℝ) (v : ℕ) : Set ℝ :=
  {y | y ∈ Set.Icc (log a) (log b) ∧ Hit N (v*t + v*exp y)}

lemma window_finite (a b N t : ℝ) (v : ℕ) : volume (window a b N t v) ≠ ⊤ :=
  ((measure_mono (show window a b N t v ⊆ Set.Icc (log a) (log b)
    from fun _ h => h.1)).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne

lemma error_upper (hn : 0 < N) (t : ℝ) (v : ℕ) : error N t v ≤ N := by
  unfold error
  exact mul_le_of_le_one_right hn.le ((abs_sub_round _).trans (by norm_num))

lemma middle_window (hn : 8 ≤ N) (hv : 0 < v) (hb : 0 < b)
    (hR : 1 ≤ R) (vb : v*b ≤ R) (hx : 1 < error N t v)
    (good : ∀ u : ℝ, 0 < u → Hit N (v*t'+u) → error N t v / (2*N) ≤ u) :
    volume.real (window a b N t' v) ≤
      8*(1/error N t v) + 2/N * log (R*(2*N)) := by
  let x := error N t v
  have np : 0 < N := by linarith
  have rp : 0 < R := by linarith
  have xp : 0 < x := lt_trans zero_lt_one hx
  have lh : x/(2*N) ≤ R := by
    apply le_trans _ hR
    rw [div_le_iff₀ (by positivity)]
    unfold x
    linarith [error_upper np t v]
  have vp : (0:ℝ) < v := by exact_mod_cast hv
  refine (log_window (E := window a b N t' v) (c := v*t') (by linarith : 2 < N)
    vp (by positivity : 0 < x/(2*N)) lh ?_).trans ?_
  · rintro y ⟨hy,hit⟩
    exact ⟨good _ (by positivity) hit, (mul_le_mul_of_nonneg_left
      ((le_log_iff_exp_le hb).mp hy.2) vp.le).trans vb,hit⟩
  · rw [mul_add, show 2/N*(2/(x/(2*N))) = 8*(1/error N t v) by
          change _ = 8*(1/x)
          field_simp; norm_num]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [log_div xp.ne' (by positivity),log_mul rp.ne' (by positivity)]
    linarith [log_nonneg (show 1 ≤ x from hx.le)]

lemma fast_window (hn : 2 < N) (hv : 0 < v) (ha : 0 < a) (hab : a ≤ b) (t : ℝ) :
    volume.real (window a b N t v) ≤ 2/N * (2/(v*a) + (log b - log a)) := by
  have vp : (0:ℝ) < v := by exact_mod_cast hv
  have hb := ha.trans_le hab
  have lh := mul_le_mul_of_nonneg_left hab vp.le
  have h := log_window (E := window a b N t v) (c := v*t) hn vp (mul_pos vp ha) lh (by
    rintro y ⟨hy,hit⟩
    exact ⟨mul_le_mul_of_nonneg_left ((log_le_iff_le_exp ha).mp hy.1) vp.le,
      mul_le_mul_of_nonneg_left ((le_log_iff_exp_le hb).mp hy.2) vp.le,hit⟩)
  rwa [log_mul vp.ne' hb.ne', log_mul vp.ne' ha.ne', add_sub_add_left_eq_sub] at h

end
end Height.Work1
