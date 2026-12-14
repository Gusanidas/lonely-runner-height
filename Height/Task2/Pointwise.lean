module

public import Height.Task2.Smooth

/-!
Pointwise bounds for masks, independently of the coupling proof. We control
the sum of shift distances, so a row of size A can move by at most Aκ.
The majorant admits the entire boundary neighbourhood. The minorant uses
the complementary event and excludes the same neighbourhood.
-/

@[expose] public section
noncomputable section
namespace Height.Work2
open MeasureTheory Finset Real
open scoped ComplexConjugate
local notation "𝕋" => UnitAddCircle

variable {d m M : ℕ} {R : Fin m → Row d} {μ : ℝ} {b : Vec d}

def radius (R : Fin m → Row d) (μ : ℝ) := μ / (100 * d * (cost R : ℝ))

lemma radius_pos (R : Fin m → Row d) (hd : 1 ≤ d) (hp : 0 < μ) : 0 < radius R μ := by
  have := cost_pos R
  unfold radius
  positivity

/-- Markov's bound also holds with the sum of coordinate distances in place of the
maximum. The degree on the unit torus is the physical cutoff times the period. -/
lemma tail_bound (hd : 1 ≤ d) (hM : 0 < M) (hp : 0 < μ)
    {A : Set (Torus d)} (ha : MeasurableSet A) (x : Torus d)
    (h : ∀ y ∈ A, radius R μ ≤ M * ∑ i, ‖(y - x) i‖) :
    (∫ y in A, box d (cutoff R μ * M) (y - x)) ≤ μ / 10 := by
  let D := cutoff R μ * M
  let g (z : Torus d) := (∑ i, ‖z i‖) * box d D z
  have hgi : Integrable (fun y => (M:ℝ) * g (y - x)) := cint (by unfold g; fun_prop)
  have hi : Integrable (fun y => box d D (y - x)) := cint (by fun_prop)
  have hh : radius R μ * (∫ y in A, box d D (y - x)) ≤ M * ∫ z, g z := by
    rw [← integral_const_mul, ← integral_sub_right_eq_self g x, ← integral_const_mul]
    refine (setIntegral_mono_on (hi.const_mul _).integrableOn hgi.integrableOn ha
      (fun y hy => ?_)).trans (setIntegral_le_integral hgi ?_)
    · unfold g
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h y hy) (box_pos _ _)
    · filter_upwards with y
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (box_pos _ _))
  apply le_of_mul_le_mul_left _ (radius_pos R hd hp)
  apply hh.trans
  apply le_of_mul_le_mul_left _ (show 0 < (D:ℝ) + 2 by positivity)
  have htot : ((D:ℝ)+2) * (∫ z, g z) ≤ d := box_total d D
  have hc : 1000 * (d:ℝ)^2 * cost R ≤ cutoff R μ * μ^2 :=
    (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  calc
    _ = M * (((D:ℝ)+2) * (∫ z, g z)) := by ring
    _ ≤ (M:ℝ) * d := mul_le_mul_of_nonneg_left htot (by positivity)
    _ ≤ (D:ℝ) * (radius R μ * (μ/10)) := by
      have := cost_pos R
      unfold radius D
      push_cast
      field_simp
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg
      (radius_pos R hd hp).le (by positivity))

lemma exceptional_shift (R : Fin m → Row d) (hd : 1 ≤ d) (hM : 0 < M) (hp : 0 < μ) :
    (∫ z in {z : Torus d | ∃ i, radius R μ < M * ‖z i‖}, box d (cutoff R μ * M) z) ≤ μ/10 := by
  let A := {z : Torus d | ∃ i, radius R μ < M * ‖z i‖}
  have ha : MeasurableSet A := by
    unfold A
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun _ => measurableSet_lt measurable_const (by fun_prop)
  have h (y : Torus d) (hy : y ∈ A) : radius R μ ≤ M * ∑ i, ‖(y - 0) i‖ := by
    obtain ⟨i, hi⟩ := hy
    rw [sub_zero]
    exact hi.le.trans (mul_le_mul_of_nonneg_left (single_le_sum (f := fun i => ‖y i‖)
      (fun j _ => norm_nonneg _) (mem_univ i)) (by positivity))
  simpa [A] using tail_bound hd hM hp ha 0 h

def fringe (R : Fin m → Row d) (μ : ℝ) : Set (Torus d) :=
  ⋃ j, ⋃ y ∈ (R j).ends, phase 1 (R j) ⁻¹'
    Metric.closedBall y (size (R j).a * radius R μ)

lemma fringe_meas (R : Fin m → Row d) (μ : ℝ) : MeasurableSet (fringe R μ) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.biUnion (Finset.countable_toSet _) fun _ _ =>
    measurableSet_closedBall.preimage (phase_cont _ _).measurable

lemma formal_uniform (r : Row d) (hq : r.q = 1) :
    MeasurePreserving (phase 1 r) volume volume := by
  let f : Torus d →+ 𝕋 := { toFun := phase 1 r
                            map_zero' := by simp [phase]
                            map_add' := phase_add 1 r }
  refine AddMonoidHom.measurePreserving (f := f) (phase_cont _ _) ?_ (by simp)
  intro t
  obtain ⟨j, hj⟩ := Function.ne_iff.mp r.nz
  change r.a j ≠ 0 at hj
  obtain ⟨w, hw⟩ := DivisibleBy.surjective_smul 𝕋 ℤ hj t
  refine ⟨Pi.single j w, ?_⟩
  change phase 1 r (Pi.single j w) = t
  rw [phase, hq, Nat.div_one, one_smul, sum_eq_single j]
  · rw [Pi.single_eq_same]; exact hw
  · intro i _ hi; simp [hi]
  · simp

lemma fringe_bound (hd : 1 ≤ d) (hp : 0 < μ) (hq : ∀ j, (R j).q = 1) :
    volume.real (fringe R μ) ≤ μ/10 := by
  have hk := radius_pos R hd hp
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc
    _ ≤ ∑ j, (↑((R j).ends.card * size (R j).a) : ℝ) * (2 * radius R μ) := by
      refine sum_le_sum fun j _ => (measureReal_biUnion_finset_le _ _).trans ?_
      calc
        _ ≤ ∑ _y ∈ (R j).ends, 2 * (size (R j).a * radius R μ) := by
          refine sum_le_sum fun y _ => ?_
          rw [(formal_uniform _ (hq j)).measureReal_preimage measurableSet_closedBall.nullMeasurableSet]
          exact ball_bound _ (by positivity)
        _ = _ := by rw [sum_const, nsmul_eq_mul]; push_cast; ring
    _ ≤ (cost R : ℝ) * (2 * radius R μ) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum]
      gcongr
      exact Nat.le_add_left _ _
    _ ≤ _ := by
      have := cost_pos R
      have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
      unfold radius
      field_simp
      linarith


lemma stable {x y : Torus d} (hy : y ∉ fringe R μ)
    (hdist : (∑ i, ‖(y-x) i‖) ≤ radius R μ) :
    y ∈ formalSet 1 R ↔ x ∈ formalSet 1 R := by
  refine forall_congr' fun j => not_congr ?_
  have he : phase 1 (R j) x = phase 1 (R j) y + phase 1 (R j) (x - y) := by
    rw [← phase_add, add_sub_cancel]
  rw [he]
  by_contra hn
  obtain ⟨z, hz, h⟩ := crosses hn
  apply hy
  refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion₂.mpr ⟨z, (R j).boundary hz, ?_⟩⟩
  refine h.trans ((phase_bound _ _ _).trans ?_)
  rw [Nat.cast_one, one_mul, ← neg_sub y x]
  simp only [Pi.neg_apply, norm_neg]
  exact mul_le_mul_of_nonneg_left hdist (by positivity)

/-- Smooth the relaxed event and pay for the exceptional shifts. -/
def major (R : Fin m → Row d) (μ : ℝ) (S : Set (Torus d)) (x : Torus d) :=
  (∫ y in S ∪ fringe R μ, box d (cutoff R μ) (y - x)) + μ/10

lemma major_range (R : Fin m → Row d) (hp : 0 < μ) (S : Set (Torus d)) (x : Torus d) :
    major R μ S x ∈ Set.Icc 0 (1 + μ/10) := by
  refine ⟨add_nonneg (integral_nonneg fun _ => box_pos _ _) (by positivity), ?_⟩
  unfold major
  apply add_le_add_left
  refine (setIntegral_le_integral (cint (by fun_prop))
    (Filter.Eventually.of_forall fun _ => box_pos _ _)).trans ?_
  rw [integral_sub_right_eq_self (box d _), box_mass]

lemma major_ge (hd : 1 ≤ d) (hp : 0 < μ) {S : Set (Torus d)} (hS : MeasurableSet S)
    {x : Torus d} (hx : x ∈ S)
    (hs : ∀ y ∉ fringe R μ, (∑ i, ‖(y-x) i‖) ≤ radius R μ → (y ∈ S ↔ x ∈ S)) :
    1 ≤ major R μ S x := by
  let T := S ∪ fringe R μ
  have ht : MeasurableSet T := hS.union (fringe_meas _ _)
  have hi : Integrable (fun y => box d (cutoff R μ) (y - x)) := cint (by fun_prop)
  have h : ∀ y ∈ Tᶜ, radius R μ ≤ (1:ℕ) * ∑ i, ‖(y-x) i‖ := by
    intro y hy
    rw [Nat.cast_one, one_mul]
    by_contra! he
    exact hy (Or.inl ((hs y (fun h => hy (Or.inr h)) he.le).mpr hx))
  have hh := tail_bound hd one_pos hp ht.compl x h
  rw [mul_one, setIntegral_compl ht hi, integral_sub_right_eq_self (box d _), box_mass] at hh
  exact sub_le_iff_le_add'.mp hh

lemma pointwise (R : Fin m → Row d) (hd : 1 ≤ d) (hp : 0 < μ) (x : Torus d) :
    1 - major R μ (formalSet 1 R)ᶜ x ≤ (formalSet 1 R).indicator (1 : Torus d → ℝ) x ∧
      (formalSet 1 R).indicator (1 : Torus d → ℝ) x ≤ major R μ (formalSet 1 R) x := by
  by_cases h : x ∈ formalSet 1 R
  · rw [Set.indicator_of_mem h, Pi.one_apply]
    exact ⟨sub_le_self _ (major_range R hp _ _).1,
      major_ge hd hp (formal_meas _ _) h fun _ hy hdist => stable hy hdist⟩
  rw [Set.indicator_of_notMem h]
  exact ⟨sub_nonpos.mpr (major_ge hd hp (formal_meas _ _).compl h
    fun _ hy hdist => not_congr (stable hy hdist)), (major_range R hp _ _).1⟩


lemma major_mean (hd : 1 ≤ d) (hp : 0 < μ) (hu : μ ≤ 1)
    (hq : ∀ j, (R j).q = 1) (hf : FreeTo b (cutoff R μ)) :
    (∫ t, major R μ (formalSet 1 R) (orbit b t)) ≤ volume.real (actualSet b 1 R) + μ := by
  let T := formalSet 1 R ∪ fringe R μ
  let f (t : 𝕋) (y : Torus d) := box d (cutoff R μ) (y - orbit b t)
  have hi : Integrable (Function.uncurry f) (volume.prod (volume.restrict T)) :=
    Continuous.integrable_of_hasCompactSupport (by unfold Function.uncurry f; fun_prop)
      (HasCompactSupport.of_compactSpace _)
  have hi' : Integrable (fun t => ∫ y in T, f t y) := hi.integral_prod_left
  change (∫ t, (∫ y in T, f t y) + μ/10) ≤ _
  rw [integral_add hi' (integrable_const _), integral_integral_swap hi]
  have he (y) : (∫ t, f t y) = 1 := density_one hf y
  simp_rw [he]
  rw [setIntegral_const, smul_eq_mul, mul_one, integral_const, probReal_univ, one_smul]
  have h := basic_error hd (M := 1) one_pos (fun j => (hq j).symm ▸ dvd_refl 1) hp hu
    (D := cutoff R μ) (by simp) hf
  simp only [density_one hf, setIntegral_const, smul_eq_mul, mul_one] at h
  unfold T
  linarith only [measureReal_union_le (μ := volume) (formalSet 1 R) (fringe R μ),
    (abs_le.mp h).1, fringe_bound hd hp hq, hp]

end Height.Work2
