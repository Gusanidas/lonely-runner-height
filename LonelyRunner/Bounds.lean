module

public import LonelyRunner.Fourier

@[expose] public section

open MeasureTheory Set Real

namespace LonelyRunner

/-- The baseline uncovered length is at least 1/(π n) for n positive speeds. -/
theorem baseline_fourier_measure {V : Finset ℕ} (hV : 2 ≤ V.card) (hpos : ∀ v ∈ V, 0 < v) :
    1 / (π * V.card) ≤ (volume (uncovered V (1/(2*V.card)))).toReal := by
  let n : ℝ := V.card
  have hn : 2 ≤ n := by dsimp [n]; exact_mod_cast hV
  have hn0 : 0 < n := by linarith
  have h := fourier_uncovered_bound (Finset.card_pos.mp (by omega : 0 < V.card)) hpos
    (d := 1/(2*n)) (by positivity) (by apply (div_lt_iff₀ (by positivity)).mpr; linarith)
  change 1 - 2*(1/(2*n))*n + sin (2*π*(1/(2*n))) / π ≤ _ at h
  rw [show 2*(1/(2*n))*n = 1 by field_simp, show 2*π*(1/(2*n)) = π/n by ring] at h
  have ha := mul_le_sin (x := π/n) (by positivity) (by gcongr)
  have he : (2/π)*(π/n) = 2/n := by field_simp
  rw [he] at ha
  have h' := div_le_div_of_nonneg_right ha pi_pos.le
  change 1/(π*n) ≤ _
  rw [show 1/(π*n) = (2/n/π)/2 by ring]
  linarith

/-- A rational lower bound on uncovered time valid throughout a range of cardinalities.
The two upper-end conditions also cover the decreasing side of the sine curve. -/
theorem finite_range_bound {V : Finset ℕ} (hV : 2 ≤ V.card) (hpos : ∀ v ∈ V, 0 < v)
    {N x : ℝ} (hN : (V.card : ℝ) ≤ N) (hx : 0 < x) (hx' : x < 2)
    (hside : x/N ≤ 1 - x/2) :
    1 - x + x/N - 16 * (x/N)^3 / 6 <
      2 * (volume (uncovered V (x / (2 * V.card)))).toReal := by
  let n : ℝ := V.card
  have hn : 2 ≤ n := by dsimp [n]; exact_mod_cast hV
  have hn0 : 0 < n := by linarith
  have hN0 : 0 < N := lt_of_lt_of_le hn0 hN
  let a := x/N
  let b := x/n
  have ha : 0 < a := div_pos hx hN0
  have hab : a ≤ b := div_le_div_of_nonneg_left hx.le hn0 hN
  have hb : b ≤ x/2 := div_le_div_of_nonneg_left hx.le (by norm_num) hn
  have hab' : a ≤ 1-b := by dsimp [a]; linarith
  have hsin : sin (π*a) ≤ sin (π*b) := by
    by_cases h : b ≤ 1/2
    · exact sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [pi_pos, mul_pos pi_pos ha])
        (by nlinarith [mul_le_mul_of_nonneg_left h pi_pos.le]) (by gcongr)
    · rw [← sin_pi_sub (π*b)]
      apply sin_le_sin_of_le_of_le_pi_div_two
      · nlinarith [pi_pos, mul_pos pi_pos ha]
      · nlinarith [mul_lt_mul_of_pos_left (lt_of_not_ge h) pi_pos]
      · nlinarith [mul_le_mul_of_nonneg_left hab' pi_pos.le]
  have hc : a - 16*a^3/6 < sin (π*b)/π := by
    apply (lt_div_iff₀ pi_pos).mpr
    have hcubic := sin_gt_sub_cube (mul_pos pi_pos ha)
    have hpi : π^2 < 16 := by nlinarith [mul_self_lt_mul_self pi_pos.le pi_lt_four]
    nlinarith [mul_pos (sub_pos.mpr hpi) (mul_pos pi_pos (pow_pos ha 3))]
  have hf := fourier_uncovered_bound
    (Finset.card_pos.mp (by omega : 0 < V.card)) hpos
    (d := x/(2*n)) (by positivity) (by apply (div_lt_iff₀ (by positivity)).mpr; linarith only [hx', hn])
  change 1 - 2 * (x / (2*n)) * n + sin (2*π*(x/(2*n))) / π ≤ _ at hf
  rw [show 2*(x/(2*n))*n = x by field_simp, show 2*π*(x/(2*n)) = π*b by dsimp [b]; ring] at hf
  change 1 - x + a - 16*a^3/6 < _
  linarith

theorem exists_time_of_positive_volume {V : Finset ℕ} {d : ℝ}
    (h : 0 < (volume (uncovered V d)).toReal) :
    ∃ t : ℝ, ∀ v ∈ V, d < distZ (v * t) := by
  have hn : volume (uncovered V d) ≠ 0 := by intro hz; simp [hz] at h
  obtain ⟨t, ht⟩ := MeasureTheory.nonempty_of_measure_ne_zero hn
  exact ⟨t, ht.2⟩

set_option maxRecDepth 4096 in
theorem uncovered_measure_below_two_pow_116 {V : Finset ℕ}
    (hV : 2 ≤ V.card) (hpos : ∀ v ∈ V, 0 < v) (hcap : V.card < 2^116) :
    (1 : ℝ) / 2^117 < (volume (uncovered V (1/(2*V.card)))).toReal := by
  have hN : (V.card : ℝ) ≤ (2:ℝ)^116 - 1 := by
    have : V.card + 1 ≤ 2^116 := hcap
    exact le_sub_iff_add_le.mpr (by exact_mod_cast this)
  have h := finite_range_bound hV hpos hN (x := 1) (by norm_num) (by norm_num) (by norm_num)
  linarith only [h, show (2:ℝ)/2^117 < 1-1+1/((2:ℝ)^116-1)-16*(1/((2:ℝ)^116-1))^3/6 by norm_num]

set_option maxRecDepth 4096 in
theorem universal_gap_below_two_pow_117 {V : Finset ℕ}
    (hV : 2 ≤ V.card) (hpos : ∀ v ∈ V, 0 < v) (hcap : V.card < 2^117) :
    ∃ t : ℝ, ∀ v ∈ V, (1 + 1/((2:ℝ)^117-1))/(2*V.card) < distZ (v*t) := by
  have hN : (V.card : ℝ) ≤ (2:ℝ)^117 - 1 := by
    have : V.card + 1 ≤ 2^117 := hcap
    exact le_sub_iff_add_le.mpr (by exact_mod_cast this)
  let x : ℝ := 1 + 1/((2:ℝ)^117-1)
  have h := finite_range_bound hV hpos hN (x := x) (by norm_num [x]) (by norm_num [x]) (by norm_num [x])
  apply exists_time_of_positive_volume
  linarith only [h, show 0 < 1-x+x/((2:ℝ)^117-1)-16*(x/((2:ℝ)^117-1))^3/6 by norm_num [x]]

theorem sparse_measure_card_le_seven {V : Finset ℕ}
    (hV : 2 ≤ V.card) (hpos : ∀ v ∈ V, 0 < v) (hcap : V.card ≤ 7) :
    (630289 : ℝ)/10^7 < (volume (uncovered V (1/(2*V.card)))).toReal := by
  have h := finite_range_bound hV hpos (N := 7) (by exact_mod_cast hcap) (x := 1)
    (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem sparse_gap_card_le_five {V : Finset ℕ}
    (hV : 2 ≤ V.card) (hpos : ∀ v ∈ V, 0 < v) (hcap : V.card ≤ 5) :
    ∃ t : ℝ, ∀ v ∈ V, (119018 : ℝ)/(100000*2*V.card) < distZ (v*t) := by
  have h := finite_range_bound hV hpos (N := 5) (by exact_mod_cast hcap) (x := 119018/100000)
    (by norm_num) (by norm_num) (by norm_num)
  have hex := exists_time_of_positive_volume (show 0 < (volume
    (uncovered V ((119018/100000)/(2*V.card)))).toReal by linarith)
  rwa [div_div, show (100000:ℝ)*(2*V.card) = 100000*2*V.card by ring] at hex

end LonelyRunner
