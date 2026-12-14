module

public import Height.Task6.GridSum
public import Height.Task6.AverageProfile
public import Height.Task6.Rounds

/-! Two retained speeds tested at times separated by an independent
symmetric uniform shift. -/
@[expose] public section
noncomputable section
namespace Height.Work6

open MeasureTheory Finset
open scoped ENNReal Classical
local notation "𝕋" => UnitAddCircle

def pairShift (n : ℕ) (U : Speeds) (u v : ℕ) (h : ℝ) : Set 𝕋 :=
  retained n U u ∩ (fun t : 𝕋 => t+(h:𝕋)) ⁻¹' retained n U v

theorem pairShift_measurable (n : ℕ) (U : Speeds) (u v : ℕ) :
    Measurable (fun h => volume (pairShift n U u v h)) := by
  let E := {p : ℝ × 𝕋 | p.2 ∈ retained n U u ∧ p.2+(p.1:𝕋) ∈ retained n U v}
  have hE : MeasurableSet E := (measurable_retained ..).preimage measurable_snd |>.inter
    ((measurable_retained ..).preimage (by fun_prop))
  exact measurable_measure_prodMk_left hE

theorem circle_pair_profile {a b x : ℝ} {c d : 𝕋} (ha : a < 1/2)
    (hx : d - c = (x:𝕋)) :
    volume (Metric.closedBall c a ∩ Metric.closedBall d b) ≤
      ∑' j : ℤ, ENNReal.ofReal (intervalProfile a b (x+j)) := by
  have he : Metric.closedBall c a ∩ Metric.closedBall d b =
      (fun t : 𝕋 => t + -c) ⁻¹'
        (Metric.closedBall 0 a ∩ Metric.closedBall (x:𝕋) b) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm,
      sub_zero, ← hx, ← sub_eq_add_neg, sub_sub_sub_cancel_right]
  have hm : MeasurableSet (Metric.closedBall (0:𝕋) a ∩ Metric.closedBall (x:𝕋) b) :=
    Metric.isClosed_closedBall.measurableSet.inter Metric.isClosed_closedBall.measurableSet
  rw [he, (measurePreserving_add_right (volume : Measure 𝕋) (-c)).measure_preimage
    hm.nullMeasurableSet]
  exact circle_overlap_profile ha

theorem grid_sum_diff {u v : ℕ} [NeZero u] [NeZero v] [NeZero (v.lcm u)]
    (f : ZMod (v.lcm u) → ℝ≥0∞) :
    (∑ p : ZMod v × ZMod u, f (gridDifference v u p)) =
      (u.gcd v : ℝ≥0∞) * ∑ i, f i := by
  let G := gridDifference v u
  calc
    _ = ∑ j : ZMod (v.lcm u), ∑ _p : {p // G p = j}, f j := by
      let k (p : Σ j : ZMod (v.lcm u), {p // G p = j}) := f p.1
      calc
        _ = ∑ p, k p := (Fintype.sum_equiv (Equiv.sigmaFiberEquiv G) k
          (fun p => f (G p)) (fun p => congrArg f p.2.property.symm)).symm
        _ = _ := Fintype.sum_sigma k
    _ = _ := by
      have hc (j : ZMod (v.lcm u)) : Fintype.card {p // G p = j} = u.gcd v :=
        (gridDifference_card (u := v) (v := u) j).trans (Nat.gcd_comm v u)
      simp only [sum_const, card_univ, nsmul_eq_mul, hc, mul_sum]

theorem pairShift_grid {n u v : ℕ} {U : Speeds} [NeZero u] [NeZero v] [NeZero (v.lcm u)]
    (hn : 2 ≤ n) (huU : u ∈ U) (huv : u < v) (h : ℝ) :
    let a := radius (n+1) / (u:ℝ)
    let b := radius (n+1) / (v:ℝ)
    let l := v.lcm u
    volume (pairShift n U u v h) ≤
      (u.gcd v : ℝ≥0∞) * ∑' j : ℤ,
        if deletionDivisor u v ≤ n^2 ∧ j = 0 then 0 else
          ENNReal.ofReal (intervalProfile a b ((j:ℝ)/l-h)) := by
  let a := radius (n+1) / (u:ℝ)
  let b := radius (n+1) / (v:ℝ)
  let l := v.lcm u
  let small := deletionDivisor u v ≤ n^2
  let G := gridDifference v u
  let F (j : ℤ) := if small ∧ j = 0 then 0 else ENNReal.ofReal (intervalProfile a b ((j:ℝ)/l-h))
  let arc (p : ZMod v × ZMod u) :=
    if small ∧ G p = 0 then ∅ else
      centreBall (n+1) p.2 ∩ (fun t : 𝕋 => t+(h:𝕋)) ⁻¹' centreBall (n+1) p.1
  have ha : a < 1/2 := by
    have huR : (1:ℝ) ≤ u := by exact_mod_cast (NeZero.pos u)
    have hnR : (3:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (show 3 ≤ n+1 by omega)
    dsimp [a, radius]
    rw [div_div, div_lt_iff₀ (by positivity)]
    push_cast
    nlinarith only [mul_nonneg (sub_nonneg.mpr hnR) (sub_nonneg.mpr huR), huR, hnR]
  have hsub : pairShift n U u v h ⊆ ⋃ p, arc p := by
    rintro t ⟨htu, htv⟩
    change t+(h:𝕋) ∈ retained n U v at htv
    obtain ⟨j,hj⟩ := blocked_has_centre (retained_subset_blocked _ _ _ htu)
    obtain ⟨k,hk⟩ := blocked_has_centre (retained_subset_blocked _ _ _ htv)
    refine Set.mem_iUnion.mpr ⟨(k,j), ?_⟩
    by_cases hd : small ∧ G (k,j) = 0
    · have he := gridDifference_centre k j
      have hG : gridDifference v u (k,j) = 0 := hd.2
      rw [hG, map_zero, eq_comm, sub_eq_zero] at he
      exact False.elim
        (centre_deleted (mem_filter.mpr ⟨huU, huv, hd.1⟩) he.symm hk htv)
    · exact by simp only [arc, ite_eq_right hd]; exact ⟨hj, hk⟩
  have hterm (p : ZMod v × ZMod u) :
      volume (arc p) ≤ ∑' j : ℤ, F (((G p).val : ℤ)+j*l) := by
    by_cases hh : small ∧ G p = 0
    · simp [arc, hh]
    have hnot (j : ℤ) : ¬ (small ∧ ((G p).val : ℤ)+j*l = 0) := by
      rintro ⟨hs,hj⟩
      apply hh
      refine ⟨hs, ?_⟩
      have he := congrArg (fun j : ℤ => (j : ZMod l)) hj
      simpa [l, ZMod.natCast_self] using he
    simp only [arc, ite_eq_right hh, F, hnot]
    have harc : centreBall (n+1) p.2 ∩
        (fun t : 𝕋 => t+(h:𝕋)) ⁻¹' centreBall (n+1) p.1 =
      Metric.closedBall (ZMod.toAddCircle p.2) a ∩
        Metric.closedBall (ZMod.toAddCircle p.1-(h:𝕋)) b := by
      ext t
      simp [centreBall, a, b, Metric.mem_closedBall, dist_eq_norm]
    rw [harc]
    have he : ZMod.toAddCircle p.1 - (h:𝕋) - ZMod.toAddCircle p.2 =
        (((G p).val/(l:ℝ)-h : ℝ) : 𝕋) := by
      rw [AddCircle.coe_sub, ← ZMod.toAddCircle_apply, gridDifference_centre]
      abel
    refine (circle_pair_profile ha he).trans_eq ?_
    apply tsum_congr
    intro j
    congr 2
    have hl : (l:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne l
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    field_simp
    ring
  calc
    _ ≤ ∑ p, volume (arc p) :=
      (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ p, ∑' j : ℤ, F (((G p).val : ℤ)+j*l) := sum_le_sum fun p _ => hterm p
    _ = (u.gcd v : ℝ≥0∞) * ∑' j : ℤ, F j := by
      have he := grid_sum_diff (u := u) (v := v)
        (fun r => ∑' j : ℤ, F ((r.val : ℤ)+j*l))
      rw [periodized_grid_sum] at he
      exact he

theorem pairShift_average {n u v : ℕ} {U : Speeds} (hn : 2 ≤ n)
    (hu : 0 < u) (hv : 0 < v) (huU : u ∈ U) (huv : u < v)
    {H : ℝ} (hH : 0 ≤ H) :
    (∫⁻ h, volume (pairShift n U u v h) ∂shiftMeasure H) ≤
      ENNReal.ofReal ((2/(n+1:ℝ))^2 + (2/(n+1:ℝ))/(n:ℝ)^2) := by
  let _ : NeZero u := ⟨hu.ne'⟩
  let _ : NeZero v := ⟨hv.ne'⟩
  let l := v.lcm u
  have hl : 0 < l := Nat.lcm_pos hv hu
  let _ : NeZero l := ⟨hl.ne'⟩
  let a := radius (n+1) / (u:ℝ)
  let b := radius (n+1) / (v:ℝ)
  let w : ℝ := 2/(n+1:ℝ)
  let g := u.gcd v
  let small := deletionDivisor u v ≤ n^2
  let f (x : ℝ) := ENNReal.ofReal (intervalAverage (intervalProfile a b) H x)
  let F (j : ℤ) (h : ℝ) :=
    if small ∧ j = 0 then 0 else ENNReal.ofReal (intervalProfile a b ((j:ℝ)/l-h))
  let z := if small then (0:ℝ≥0∞) else f 0
  let T (j : ℤ) := if j = 0 then (0:ℝ≥0∞) else f ((j:ℝ)/l)
  have ha : 0 ≤ a := by dsimp [a, radius]; positivity
  have hb : 0 ≤ b := by dsimp [b, radius]; positivity
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hlR : 0 < (l:ℝ) := by exact_mod_cast hl
  have hlR' : 0 < 1/(l:ℝ) := by positivity
  have hF (j : ℤ) : Measurable (F j) := by
    by_cases hj : small ∧ j = 0
    · simp only [F, ite_eq_left hj]
      exact measurable_const
    · simp only [F, ite_eq_right hj]
      exact ((intervalProfile_continuous a b).comp
        (continuous_const.sub continuous_id)).measurable.ennreal_ofReal
  have hFi (j : ℤ) : (∫⁻ h, F j h ∂shiftMeasure H) =
      (if j = 0 then z else 0)+T j := by
    by_cases hj : j = 0
    · subst j
      by_cases hs : small
      · simp [F, T, z, hs]
      · simpa [F, T, z, f, hs] using
          (intervalAverage_eq_lintegral (intervalProfile_continuous a b)
            (intervalProfile_nonneg a b) hH 0).symm
    · simpa [F, T, hj, f] using
        (intervalAverage_eq_lintegral (intervalProfile_continuous a b)
          (intervalProfile_nonneg a b) hH ((j:ℝ)/l)).symm
  have hE : Function.Even f := fun x => congrArg ENNReal.ofReal
    (intervalAverage_even (intervalProfile_even a b) H x)
  have hAnti : AntitoneOn f (Set.Ici 0) := fun x hx y hy hxy => ENNReal.ofReal_le_ofReal
    (intervalAverage_antitone (intervalProfile_continuous a b) (intervalProfile_even a b)
      (intervalProfile_antitone a b) hH hx hy hxy)
  have hsum : (∑' j : ℤ, T j) ≤ (l:ℝ≥0∞) * (ENNReal.ofReal (2*a) * ENNReal.ofReal (2*b)) := by
    have h := noncentral_grid_le hAnti hE hlR'
    simp_rw [← div_eq_mul_one_div] at h
    change (∑' j : ℤ, T j * ENNReal.ofReal (1/(l:ℝ))) ≤ ∫⁻ x, f x at h
    rw [ENNReal.tsum_mul_right, lintegral_averageProfile hH] at h
    have he : ENNReal.ofReal (1/(l:ℝ)) * (l:ℝ≥0∞) = 1 := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        one_div_mul_cancel hlR.ne', ENNReal.ofReal_one]
    have hm : ((∑' j : ℤ, T j) * ENNReal.ofReal (1/(l:ℝ))) * (l:ℝ≥0∞) ≤
        (ENNReal.ofReal (2*a) * ENNReal.ofReal (2*b)) * (l:ℝ≥0∞) := by gcongr
    rwa [mul_assoc, he, mul_one, mul_comm _ (l:ℝ≥0∞)] at hm
  have hz : (g:ℝ≥0∞)*z ≤ ENNReal.ofReal (w/(n:ℝ)^2) := by
    by_cases hs : small
    · simp [z, hs]
    · have hpk := averageProfile_peak (x := 0) ha hb hH
      have hz' : z ≤ ENNReal.ofReal (2*b) :=
        (by simpa [z, hs, f] using hpk : z ≤ ENNReal.ofReal (min (2*a) (2*b))).trans
          (ENNReal.ofReal_le_ofReal (min_le_right ..))
      have hgv := gcd_mul_deletionDivisor u v
      have hdiv : n^2 ≤ deletionDivisor u v := Nat.le_of_lt (lt_of_not_ge hs)
      have hgn : (g:ℝ)*(n:ℝ)^2 ≤ (v:ℝ) := by
        exact_mod_cast ((Nat.mul_le_mul_left g hdiv).trans hgv.le)
      have hr : (0:ℝ) < v := by exact_mod_cast hv
      calc
        _ ≤ (g:ℝ≥0∞)*ENNReal.ofReal (2*b) := by gcongr
        _ = ENNReal.ofReal ((g:ℝ)*(2*b)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have hb' : 2*b = w/(v:ℝ) := by
            dsimp [b, w, radius]; push_cast; ring
          rw [hb', ← mul_div_assoc, div_le_div_iff₀ hr (by positivity)]
          nlinarith only [mul_le_mul_of_nonneg_left hgn hw]
  have hlcm : (g:ℝ≥0∞)*((l:ℝ≥0∞)*(ENNReal.ofReal (2*a)*ENNReal.ofReal (2*b))) =
      ENNReal.ofReal (w^2) := by
    have hgl : (g:ℝ)*(l:ℝ) = (v:ℝ)*(u:ℝ) := by
      exact_mod_cast (by dsimp [l, g]; rw [Nat.gcd_comm u v, Nat.gcd_mul_lcm])
    rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hgl]
    dsimp [a, b, w, radius]
    push_cast
    have huR : (u:ℝ) ≠ 0 := by exact_mod_cast hu.ne'
    have hvR : (v:ℝ) ≠ 0 := by exact_mod_cast hv.ne'
    field_simp
  calc
    _ ≤ ∫⁻ h, (g:ℝ≥0∞)*∑' j : ℤ, F j h ∂shiftMeasure H :=
      lintegral_mono fun h => pairShift_grid hn huU huv h
    _ = (g:ℝ≥0∞)*∑' j : ℤ, ∫⁻ h, F j h ∂shiftMeasure H := by
      rw [lintegral_const_mul' _ _ (by simp), lintegral_tsum (fun j => (hF j).aemeasurable)]
    _ = (g:ℝ≥0∞)*z + (g:ℝ≥0∞)*(∑' j : ℤ, T j) := by
      simp_rw [hFi, tsum_add]
      rw [tsum_eq_single 0 (fun j h => by simp [h]), ite_eq_left rfl, mul_add]
    _ ≤ ENNReal.ofReal (w/(n:ℝ)^2) + ENNReal.ofReal (w^2) :=
      add_le_add hz (calc
        _ ≤ (g:ℝ≥0∞)*((l:ℝ≥0∞)*(ENNReal.ofReal (2*a)*ENNReal.ofReal (2*b))) := by gcongr
        _ = _ := hlcm)
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_comm]

theorem pairShift_average_le {n u v : ℕ} {U : Speeds} (hn : 2 ≤ n)
    (hu : 0 < u) (hv : 0 < v) (huU : u ∈ U) (huv : u < v)
    {H : ℝ} (hH : 0 ≤ H) :
    (∫⁻ h, volume (pairShift n U u v h) ∂shiftMeasure H) ≤
      ENNReal.ofReal (2*(2/(n+1:ℝ))^2) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : (2/(n+1:ℝ))/(n:ℝ)^2 ≤ (2/(n+1:ℝ))^2 := by
    have hinv : (1:ℝ)/(n:ℝ)^2 ≤ 2/(n+1:ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hn', sq_nonneg ((n:ℝ)-2)]
    calc
      _ = (2/(n+1:ℝ)) * (1/(n:ℝ)^2) := by ring
      _ ≤ (2/(n+1:ℝ)) * (2/(n+1:ℝ)) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = _ := by ring
  exact (pairShift_average hn hu hv huU huv hH).trans
    (ENNReal.ofReal_le_ofReal (by linarith only [hle]))

theorem zero_overlap : ZeroOverlap := by
  intro n U hn hU P hPU hcard
  obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp hcard
  have hsorted (u v : ℕ) (hP : {u,v} ⊆ U) (hlt : u < v) :
      volume.real (simultaneous n U {u,v}) ≤ 2*(2/(n+1:ℝ))^2 := by
    have hh := pairShift_average_le (n := n) ((by decide : 2 ≤ 2^32).trans hn)
      (hU u (hP (by simp))) (hU v (hP (by simp))) (hP (by simp)) hlt (H := 0) le_rfl
    rw [shiftMeasure, ite_eq_left rfl,
      lintegral_dirac' _ (pairShift_measurable n U u v)] at hh
    have he : pairShift n U u v 0 = simultaneous n U {u,v} := by
      ext t
      simp [pairShift, mem_simultaneous]
    rw [he] at hh
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  by_cases hlt : u < v
  · exact hsorted u v hPU hlt
  · rw [pair_comm]
    exact hsorted v u (by rwa [pair_comm]) (by omega)

end Height.Work6
