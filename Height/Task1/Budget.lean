module

public import Height.Core

@[expose] public section

namespace Height.Work1
open Real
noncomputable section

/-- Inequality (key). Cubing the load cancels exactly the one logarithm
in the row budget. The bound retains k, even if k is far below s. -/
theorem test_budget {k Y Z C B : ℝ} (hk : 0 ≤ k) (hy : 0 < Y) (hz : 0 < Z)
    (hc : 1 ≤ C) (hb : 0 ≤ B) (hbc : 2000*B ≤ C) (hky : k ≤ Y^6) :
    let m := 2*√(2*k)/(C*Y*Z)
    m ≤ 3*Y^2/(C*Z) ∧ 24*B*m^3*Z^3 ≤ k/2 := by
  have cp : 0 < C := by linarith
  have a : 2*√(2*k) ≤ 3*√k := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt hk]
    linarith
  have b : √k ≤ Y^3 := (sqrt_le_left (by positivity)).mpr (by rwa [← pow_mul])
  dsimp only
  constructor
  · field_simp
    linarith
  have e : 24*B*(2*√(2*k)/(C*Y*Z))^3*Z^3 ≤
      24*B*(3*√k/(C*Y*Z))^3*Z^3 := by gcongr
  refine e.trans ?_
  have cc : 1296*B ≤ C^3 := by
    have : C ≤ C^3 := by simpa using pow_le_pow_right₀ hc (by decide : 1 ≤ 3)
    linarith
  have sq : (√k)^3 = k * √k := by rw [pow_succ, sq_sqrt hk]
  field_simp
  nlinarith only [congrArg (fun x => 1296*B*x) sq,
    mul_le_mul_of_nonneg_left (mul_le_mul cc b (sqrt_nonneg _) (by positivity)) hk]

theorem numerical_load {N Y Z C m η : ℝ}
    (he : 0 < η) (hY : 1 ≤ Y) (hN : Y^2 ≤ N) (hy : 3 ≤ η*Y)
    (hz : 1 ≤ Z) (hc : 24 ≤ C*η) (hc' : 0 < C)
    (hm : 0 ≤ m) (hm' : m ≤ 3*Y^2/(C*Z)) :
    4*m/N ≤ η/2 ∧ 2/N + 1/Y^2 ≤ η ∧ m*(2/N + 1/Y^2) ≤ η/2 := by
  have yp : 0 < Y := by linarith
  have np : 0 < N := by linarith [sq_pos_of_pos yp]
  have zp : 0 < Z := by linarith
  have mm : 24*m ≤ 3*Y^2*η := by
    have t := (le_div_iff₀ (by positivity : 0 < C*Z)).mp hm'
    have t' : m*C ≤ 3*Y^2 := by
      linarith only [t,mul_le_mul_of_nonneg_left hz (show 0 ≤ m*C by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hc hm,mul_le_mul_of_nonneg_right t' he.le]
  have est : 2/N + 1/Y^2 ≤ 3/Y^2 := by
    field_simp
    linarith
  refine ⟨?_, est.trans ?_, (mul_le_mul_of_nonneg_left est hm).trans ?_⟩
  · field_simp
    linarith [mul_le_mul_of_nonneg_right hN he.le]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith only [hy,mul_le_mul_of_nonneg_left (show Y ≤ Y^2 by nlinarith) he.le]
  · field_simp
    linarith [show 0 ≤ Y^2*η by positivity]

theorem long_budget {N σ s : ℝ} (hσ : 0 < σ) (hn : 0 < N) (hs : 0 < s)
    (margin : s ≤ (1-σ)*N/2) :
    s*(2/N + 1/(8/σ*s)) < 1 - 14*(σ/1000) := by
  rw [mul_add,show s*(1/(8/σ*s)) = σ/8 by field_simp]
  field_simp
  linarith [mul_pos hσ hn]

end
end Height.Work1
