module

public import Height.Task1.Main

@[expose] public section

/-! Both descent statements of Theorem 1.1 from Proposition 1.3.
The minimization fixes the actual majority and ranges over all positive speed sets.
No avoidance estimate is transported to a different radius. -/
set_option maxRecDepth 4096
set_option maxHeartbeats 700000

namespace Height
open Finset Real

def margin : ℚ := 1 / 2^118
def growthStart : ℕ := (1000 * 2^118)^2
def coefficient : ℚ := 1 + 60 / margin + Work1.cg margin

namespace Descent

lemma margin_pos : 0 < margin := by norm_num [margin]
lemma margin_lt : margin < 1 := by norm_num [margin]
lemma large {N : ℕ} (h : growthStart ≤ N) : (1000/(margin:ℝ))^2 ≤ (N:ℝ) := by
  have h' : (growthStart : ℝ) ≤ N := by exact_mod_cast h
  convert h' using 1
  norm_num [growthStart, margin]

lemma min_two {N : ℕ} (h : growthStart ≤ N) : 2 ≤ N :=
  (show 2 ≤ growthStart by norm_num [growthStart]).trans h

lemma coef_pos : 0 < coefficient := by
  have hc := (Work1.result margin margin_pos margin_lt).1
  have := margin_pos
  unfold coefficient
  positivity

lemma phi_mono {m n : ℕ} (hm : 1 ≤ m) (h : m ≤ n) : phi m ≤ phi n := by
  have h' : (m:ℝ) ≤ n := by exact_mod_cast h
  have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hl := log_nonneg (by linarith : 1 ≤ 2*(m:ℝ))
  exact mul_le_mul (rpow_le_rpow (by positivity) h' (by norm_num))
    (rpow_le_rpow hl (log_le_log (by positivity) (by linarith)) (by norm_num))
    (by positivity) (by positivity)

lemma phi_bounds {n : ℕ} (hn : 2 ≤ n) :
    √(n:ℝ) ≤ phi n ∧ √(n:ℝ) * log n ≤ phi n := by
  have h : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have h1 := Work1.log_two_mul (s := n) (by linarith)
  have h2 : √(n:ℝ) ≤ (n:ℝ) ^ (2/3:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h3 : log n ≤ log (2*(n:ℝ)) := log_le_log (by positivity) (by linarith)
  have h4 : log (2*(n:ℝ)) ≤ log (2*(n:ℝ)) ^ (4/3:ℝ) := by
    simpa only [rpow_one] using
      (rpow_le_rpow_of_exponent_le h1 (by norm_num : (1:ℝ) ≤ 4/3))
  have hp : √(n:ℝ) * log (2*(n:ℝ)) ≤ phi n :=
    mul_le_mul h2 h4 (by linarith) (by positivity)
  exact ⟨(le_mul_of_one_le_right (sqrt_nonneg _) h1).trans hp,
    (mul_le_mul_of_nonneg_left h3 (sqrt_nonneg _)).trans hp⟩

lemma split_height {V S : Speeds} (hv : Positive V) (hs : S ⊆ V) (ne : S.Nonempty) :
    log (height V) = log (height S) + log ((topSpeed V:ℝ) / topSpeed S)
      + log ((divisor S:ℝ) / divisor V) := by
  have hp : Positive S := fun v h => hv v (hs h)
  have vp := Work1.top_positive hv (ne.mono hs)
  have sp := Work1.top_positive hp ne
  have vg := Work1.divisor_pos hv (ne.mono hs)
  have sg := Work1.divisor_pos hp ne
  unfold height
  rw [log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
      log_div (by positivity) (by positivity), log_div (by positivity) (by positivity)]
  ring

lemma majority_size {N : ℕ} {S : Speeds}
    (maj : (1/2 + 1/2^119 : ℝ) * N < S.card) :
    S.Nonempty ∧ N < 2*S.card := by
  have h : (N:ℝ) < 2 * (S.card:ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have h' : N < 2*S.card := by exact_mod_cast h
  exact ⟨card_pos.mp (by omega), h'⟩

/-- The excess over the logarithmic height of the fixed set. -/
lemma increment {N : ℕ} {V S : Speeds} (hn : growthStart ≤ N)
    (hv : Valid N V) (hw : WeakCover N V) (hs : S ⊆ V)
    (maj : (1/2 + 1/2^119 : ℝ) * N < S.card) (sm : Restricted V S) :
    log (height V) ≤ log (height S) + ((coefficient:ℝ) - 1) * phi N := by
  have h2 := min_two hn
  have h1 : 1 ≤ N := by omega
  have hc := hv.2
  obtain ⟨gp,hm,hg⟩ := Work1.result margin margin_pos margin_lt
  have cp : (0:ℝ) < Work1.cg margin := by exact_mod_cast gp
  have mp : (0:ℝ) < margin := by exact_mod_cast margin_pos
  have ne := (majority_size maj).1
  have me : missing V S = V.card - S.card := card_sdiff_of_subset hs
  have mn : missing V S ≤ N := by omega
  have cf : (coefficient:ℝ) - 1 = 60/(margin:ℝ) + (Work1.cg margin:ℝ) := by
    rw [coefficient, Rat.cast_add, Rat.cast_add, Rat.cast_one, Rat.cast_div, Rat.cast_ofNat]
    ring
  rw [cf]
  by_cases hd : 1 ≤ missing V S
  · have bound : (missing V S:ℝ) ≤ (1 - (margin:ℝ)) * N / 2 := by
      have eq : (missing V S:ℝ) + S.card + 1 = N := by
        exact_mod_cast (show missing V S + S.card + 1 = N by
          have := card_le_card hs
          omega)
      norm_num [margin]
      linarith only [eq,maj]
    have hi : GrowthInput margin N V S := ⟨large hn,hv,hw,hs,ne,hd,bound,sm⟩
    have a : log ((topSpeed V:ℝ) / topSpeed S) ≤ (60/(margin:ℝ)) * phi N := by
      apply (hm N V S hi).trans
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (Nat.cast_le.mpr mn))
        (log_nonneg (by exact_mod_cast h1))).trans (phi_bounds h2).2
    have b := (hg N V S hi).trans (mul_le_mul_of_nonneg_left (phi_mono hd mn) cp.le)
    rw [split_height hv.1 hs ne, add_mul, ← add_assoc]
    exact add_le_add (add_le_add_right a _) b
  · have h := eq_of_subset_of_card_le hs (by omega)
    rw [h]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (Work1.phi_positive h1).le)

lemma cover_of_failure {N : ℕ} {V : Speeds} (h : ¬ Safe N V) : WeakCover N V := by
  unfold Safe at h
  push Not at h
  intro t
  obtain ⟨v,hv,lt⟩ := h t
  exact ⟨v,hv,lt.le⟩

theorem minimize {N : ℕ} {V S : Speeds} (hv : Valid N V) (fail : ¬ Safe N V) (sub : S ⊆ V) :
    ∃ M U, M ≤ N ∧ Valid M U ∧ ¬ Safe M U ∧ S ⊆ U ∧ Restricted U S := by
  classical
  let P := fun m => ∃ U, Valid m U ∧ ¬ Safe m U ∧ S ⊆ U
  have ex : ∃ m, P m := ⟨N,V,hv,fail,sub⟩
  obtain ⟨U,hu,bad,su⟩ := Nat.find_spec ex
  refine ⟨_,U,Nat.find_min' ex ⟨V,hv,fail,sub⟩,hu,bad,su,?_⟩
  intro W hw sw cw
  by_contra h
  exact Nat.find_min ex (show W.card + 1 < Nat.find ex by rw [← hu.2]; omega)
    ⟨W,⟨hw,rfl⟩,h,sw⟩

end Descent

open Descent

/-- Height and descent from a majority at the original count only.
The growth proposition is supplied by Work1, including its explicit coefficient. -/
theorem of_majority {N₀ : ℕ} (start : growthStart ≤ N₀) (maj : MajorityGoal N₀) :
    HeightGoal coefficient N₀ := by
  refine ⟨coef_pos,min_two start,?_,?_⟩
  · intro N V hn hv ih hw
    obtain ⟨S,sub,big,low⟩ := maj N V hn hv hw
    have restr : Restricted V S := by
      intro W hW sw hw'
      have hp := card_pos.mpr ((majority_size big).1.mono sw)
      have hN := hv.2
      exact ih _ (by omega) (by omega) W ⟨hW,rfl⟩
    have h := start.trans hn
    have hs := low.trans (phi_bounds (min_two h)).1
    apply (increment h hv hw sub big restr).trans
    linarith only [hs]
  · intro N V hn hv fail
    have hn' : N₀ ≤ N := by omega
    obtain ⟨S,sub,big,low⟩ := maj N V hn' hv (cover_of_failure fail)
    obtain ⟨M,U,le,hu,bad,su,sm⟩ := minimize hv fail sub
    have hcard := (majority_size big).2
    have hs := card_le_card su
    have hm := hu.2
    have half : N < 2*M := by omega
    have hi := card_le_card (subset_inter sub su)
    refine ⟨M,U,half,le,hu,bad,by omega,?_⟩
    have hh : growthStart ≤ M := start.trans (by omega)
    have ms : (1/2 + 1/2^119 : ℝ) * M < S.card :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (by positivity)) big
    have sq : √(N:ℝ) ≤ 2 * √(M:ℝ) := by
      apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
      rw [sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity)]
      have nh : (N:ℝ) < 2*(M:ℝ) := by exact_mod_cast half
      linarith
    have hs' := low.trans (sq.trans
      (mul_le_mul_of_nonneg_left (phi_bounds (min_two hh)).1 (by norm_num)))
    apply (increment hh hu (cover_of_failure bad) su ms sm).trans
    linarith only [hs']

end Height
