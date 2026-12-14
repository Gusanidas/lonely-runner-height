module

public import Height.Task1.Step

@[expose] public section

namespace Height.Work1
open Finset Real
noncomputable section

private lemma sqrt_decrease {k j : ℝ} (hj : 0 ≤ j) (lt : j < k)
    (step : k < 2*(k-j)^2) : 1 ≤ 3*(√k-√j) := by
  have hk := hj.trans lt.le
  have m : 2*√k ≤ 3*(k-j) := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by linarith)
    rw [mul_pow, sq_sqrt hk]
    nlinarith [sq_nonneg (k-j)]
  have diff := sqrt_le_sqrt lt.le
  have add : √k + √j ≤ 3*(k-j) := by linarith
  apply le_of_mul_le_mul_right _ (sub_pos.mpr lt)
  linarith only [mul_le_mul_of_nonneg_right add (sub_nonneg.mpr diff),sq_sqrt hk,sq_sqrt hj]

lemma top_positive {V : Speeds} (h : Positive V) (ne : V.Nonempty) : 0 < topSpeed V := by
  obtain ⟨v,hv,e⟩ := V.exists_mem_eq_sup ne id
  rw [topSpeed,e]
  exact h v hv

private lemma growth_from {σ : ℝ} {N : ℕ} {V S : Speeds} (H : GrowthInput σ N V S)
    (hs : 0 < σ) (hs' : σ < 1) (X : ℝ) (hx : 0 < X) (start : (topSpeed S:ℝ) ≤ X) :
    log (topSpeed V) ≤ log X + 3*√((faster V X).card:ℝ)*log (stepFactor σ N) := by
  let R := stepFactor σ N
  have hr : 1 < R := step_gt hs (large_N hs hs' H.large)
  have rp : 0 < R := by linarith
  have lr := log_pos hr
  generalize eq : (faster V X).card = k
  induction k using Nat.strong_induction_on generalizing X with
  | _ k ih =>
    by_cases pos : 0 < k
    · let A := faster V X
      let B := faster V (R*X)
      have up : X ≤ R*X := le_mul_of_one_le_left hx.le hr.le
      have sub : B ⊆ A := faster_mono up
      have step : A.card < 2*(A \ B).card^2 :=
        step_count H hs hs' hx start (by rwa [eq])
      have lt : B.card < A.card := by
        by_contra! h
        rw [card_sdiff_of_subset sub,Nat.sub_eq_zero_of_le h] at step
        simp at step
      have lt' : B.card < k := lt.trans_eq eq
      have rr := ih _ lt' (R*X) (mul_pos rp hx) (start.trans up) rfl
      rw [log_mul rp.ne' hx.ne'] at rr
      have dec : 1 ≤ 3*(√(k:ℝ) - √(B.card:ℝ)) := by
        apply sqrt_decrease (by positivity) (by exact_mod_cast lt')
        rw [card_sdiff_of_subset sub,show A.card = k from eq] at step
        rw [← Nat.cast_sub lt'.le]
        exact_mod_cast step
      change log (topSpeed V) ≤ log X + 3*√(k:ℝ)*log R
      change log (topSpeed V) ≤ log R + log X + 3*√(B.card:ℝ)*log R at rr
      linarith only [rr,mul_le_mul_of_nonneg_right dec lr.le]
    · have e := Nat.eq_zero_of_not_pos pos
      obtain ⟨v,hv,ev⟩ := V.exists_mem_eq_sup (H.nonempty.mono H.subset) id
      have le : (v:ℝ) ≤ X := by
        by_contra! h
        have ne := card_pos.mpr (show (faster V X).Nonempty from ⟨v,mem_faster.mpr ⟨hv,h⟩⟩)
        omega
      have same : topSpeed V = v := ev
      have vp := H.valid.1 _ hv
      simpa only [e,Nat.cast_zero,sqrt_zero,mul_zero,zero_mul,add_zero,same]
        using log_le_log (Nat.cast_pos.mpr vp) le

theorem max_goal {σ : ℝ} (hs : 0 < σ) (hs' : σ < 1) : MaxGoal σ := by
  intro N V S H
  have vs := top_positive H.valid.1 (H.nonempty.mono H.subset)
  have ss := top_positive (V := S) (fun v hv => H.valid.1 v (H.subset hv)) H.nonempty
  have sp : (0:ℝ) < topSpeed S := by exact_mod_cast ss
  have hn := large_N hs hs' H.large
  have r := log_pos (step_gt hs hn)
  have cnt : ((faster V (topSpeed S)).card:ℝ) ≤ missing V S :=
    Nat.cast_le.mpr (card_le_card (faster_subset le_rfl))
  rw [log_div (by positivity) sp.ne']
  have h := growth_from H hs hs' _ sp le_rfl
  calc
    _ ≤ 3*√((faster V (topSpeed S)).card:ℝ)*log (stepFactor σ N) := by linarith only [h]
    _ ≤ 3*√(missing V S:ℝ)*(20/σ*log N) := by
      have := log_step hs hs' hn
      gcongr
    _ = _ := by ring

end
end Height.Work1
