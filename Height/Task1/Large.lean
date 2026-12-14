module

public import Height.Task1.Obstruction
public import Height.Task1.Coefficient
public import Height.Task1.Budget

@[expose] public section

namespace Height.Work1
open Real Finset LonelyRunner.FirstFailure.ThreeSpeed
noncomputable section

def root6 (s : ℕ) := (s:ℝ) ^ (1/6:ℝ)
def logRoot (s : ℕ) := log (2*(s:ℝ)) ^ (1/3:ℝ)

lemma root6_pow (s : ℕ) : root6 s ^ 6 = (s:ℝ) := by
  rw [root6, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

lemma log_half : 1/2 ≤ log 2 := by
  have h := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at h
  linarith

lemma log_two_mul {s : ℕ} (hs : 1 < (s:ℝ)) : 1 ≤ log (2*(s:ℝ)) := by
  have h : 2 ≤ s := by exact_mod_cast hs
  have h' : (2:ℝ) ≤ s := by exact_mod_cast h
  rw [log_mul (by norm_num) (by positivity)]
  linarith [log_half, log_le_log (by norm_num) h']

lemma logRoot_pow {s : ℕ} (hs : 1 ≤ s) : logRoot s ^ 3 = log (2*(s:ℝ)) := by
  have h : (1:ℝ) ≤ s := by exact_mod_cast hs
  rw [logRoot, ← Real.rpow_mul_natCast (log_nonneg (by linarith : 1 ≤ 2*(s:ℝ)))]
  norm_num

lemma phi_eq {s : ℕ} (hs : 1 ≤ s) :
    phi s = root6 s * √(s:ℝ) * logRoot s * log (2*(s:ℝ)) := by
  have h : (1:ℝ) ≤ s := by exact_mod_cast hs
  have sp : 0 < (s:ℝ) := by linarith
  have lp := log_pos (show 1 < 2*(s:ℝ) by linarith)
  unfold phi root6 logRoot
  rw [sqrt_eq_rpow, ← Real.rpow_add sp, mul_assoc, ← Real.rpow_add_one lp.ne']
  norm_num

private lemma potential_upper {s : ℕ} {C : ℝ} {V : Speeds} {G : ℕ}
    (hs : 1 < (s:ℝ)) (hc : 0 < C) (hg : 0 < G)
    (size : (moving V G).card ≤ s)
    (h : potential V s (C*root6 s*logRoot s) G ≤ 0) :
    log G ≤ 2*C*phi s := by
  let _ : NeZero G := ⟨hg.ne'⟩
  have hn : 1 < s := by exact_mod_cast hs
  have sp : (0:ℝ) < s := by linarith
  have yp : 0 < root6 s := by unfold root6; positivity
  have zp : 0 < logRoot s := by
    unfold logRoot
    have := log_pos (by linarith : 1 < 2*(s:ℝ))
    positivity
  have hl := log_pos hs
  have l : log s ≤ log (2*(s:ℝ)) := log_le_log sp (by linarith)
  have m : √(mass V s G) ≤ 2*√(s:ℝ) := by
    rw [sqrt_le_left (by positivity),mul_pow,sq_sqrt sp.le]
    linarith [mass_upper V s G,show ((moving V G).card:ℝ) ≤ s by exact_mod_cast size]
  unfold potential at h
  rw [sub_nonpos, div_le_iff₀ hl] at h
  refine h.trans ?_
  rw [phi_eq hn.le]
  calc
    _ ≤ C*root6 s*logRoot s*(2*√(s:ℝ))*log (2*(s:ℝ)) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 750000 in
/-- The full large-prime contribution with the manuscript's onset and
coefficient. This does not require the individual prime-power estimate. -/
theorem large_primes {σ : ℚ} (hσ : 0 < σ) (hσ' : σ < 1)
    {V S : Speeds} {N G : ℕ} (H : GrowthInput σ N V S) (prim : divisor V = 1)
    (hg : 0 < G) (hd : G ∣ divisor S) (on : onset σ ≤ missing V S)
    (big : ∀ p ∈ G.primeFactors, root6 (missing V S) ≤ p) :
    log G ≤ 2*(C₁ σ:ℝ)*phi (missing V S) := by
  let s := missing V S
  let Y := root6 s
  let Z := logRoot s
  let η := (σ:ℝ)/1000
  let T' := 8/(σ:ℝ)
  let C : ℝ := C₁ σ
  have sig : (0:ℝ) < σ := by exact_mod_cast hσ
  have sig' : (σ:ℝ) < 1 := by exact_mod_cast hσ'
  have he : 0 < η := by unfold η; positivity
  have ht : 8 < T' := (lt_div_iff₀ sig).mpr (by linarith)
  have hB := budget_pos (show 0 < η/2 by positivity)
  have hC : 1 + 8*(1+2*T')/η + 2000*budgetConstant (η/2) ≤ C := by
    unfold C
    rw [C₁_spec]
    exact Nat.le_ceil _
  have hM : 1000 ≤ 1000*(1+2*T') := by linarith
  have hq : 0 < 8*(1+2*T')/η := div_pos (by linarith) he
  have cp : 1 ≤ C := by linarith
  have cpos : 0 < C := by linarith
  have ceta : 24 ≤ C*η := by
    have h := (div_le_iff₀ he).mp (show 8*(1+2*T')/η ≤ C by linarith)
    linarith
  have hy6 : Y^6 = (s:ℝ) := root6_pow _
  have y0 : 0 ≤ Y := by unfold Y root6; positivity
  rw [onset_spec, Nat.ceil_le] at on
  have on' : 1000*(1+2*T')/η + (⌈12/(η/2)⌉₊:ℝ) + T' + 2 ≤ Y :=
    le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) y0 (by rw [hy6]; exact on)
  have q := Nat.cast_nonneg (α := ℝ) ⌈12/(η/2)⌉₊
  have pp := div_pos (by linarith : 0 < 1000*(1+2*T')) he
  have hy : 1 < Y := by linarith
  have hye : 3 ≤ η*Y := by
    have h := (div_le_iff₀ he).mp (show 1000*(1+2*T')/η ≤ Y by linarith)
    linarith
  have ys : Y ≤ s := by rw [← hy6]; simpa using pow_le_pow_right₀ hy.le (by decide : 1 ≤ 6)
  have hs := hy.trans_le ys
  have sp : 0 < (s:ℝ) := by linarith
  have hz3 : Z^3 = log (2*(s:ℝ)) := logRoot_pow H.deficit
  have hz : 1 ≤ Z := by
    have z0 : 0 ≤ Z := by
      unfold Z logRoot
      have := log_pos (by linarith : 1 < 2*(s:ℝ))
      positivity
    exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) z0 (by rw [one_pow,hz3]; exact log_two_mul hs)
  have zp : 0 < Z := by linarith
  have yp : 0 < Y := by linarith
  have npos : 0 < N := by have := H.valid.2; omega
  have np : (0:ℝ) < N := by exact_mod_cast npos
  have yn : Y^2 ≤ N := by
    have ss : (s:ℝ) ≤ N := by
      change (missing V S:ℝ) ≤ N
      nlinarith [H.margin,mul_pos sig np]
    exact (pow_le_pow_right₀ hy.le (by decide : 2 ≤ 6)).trans (hy6.le.trans ss)
  have xle : T'*s ≤ (s:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith : T' ≤ (s:ℝ)) sp.le
  have xlt : T'*s < Y^7 := by
    rw [pow_succ,hy6,mul_comm]
    gcongr
    linarith
  apply potential_upper (V := V) hs cpos hg (card_le_card (moving_subset hd))
  by_contra! pos
  obtain ⟨D,dg,hd',load⟩ := select_divisor hg hs xle (by positivity) pos
  let k : ℝ := (moving V D).card
  have ds := dg.trans hd
  have ks : k ≤ (s:ℝ) := Nat.cast_le.mpr (card_le_card (moving_subset ds))
  have kp : 0 ≤ k := Nat.cast_nonneg _
  let m := 2*√(2*k)/(C*Y*Z)
  have mp : 0 ≤ m := by unfold m; positivity
  obtain ⟨ml,cost⟩ := test_budget kp yp zp cp hB.le (by linarith) (ks.trans hy6.ge)
  rw [hz3] at cost
  obtain ⟨small,cb,cl⟩ := numerical_load he hy.le yn hye hz ceta cpos mp ml
  exact light_impossible H prim ds hd' hy (by nlinarith : 1 < T'*s) xlt he
    (by unfold η; linarith) (by linarith)
    (fun p hp => big p (Nat.primeFactors_mono dg hg.ne' hp))
    mp load small cb cl (long_budget sig np sp H.margin) cost

end
end Height.Work1
