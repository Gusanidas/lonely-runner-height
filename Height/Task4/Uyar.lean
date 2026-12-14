module

public import Height.Core
public import LonelyRunner.Universal
public import LonelyRunner.Periodization

@[expose] public section

/-! The circle argument from structured_subset/first_failure/UyarMajority.lean,
specialized to the shared goal. Compile in integration/Task4. -/
open LonelyRunner MeasureTheory Set
namespace Height.Work4

/-- A union bound for the two small cardinalities outside Uyar's theorem. -/
private theorem small_set (V : Finset ℕ) (hp : ∀ v ∈ V, 0 < v)
    (hc : V.card ≤ 1) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1/4) :
    1/2 ≤ volume.real (safeCircle V d) := by
  have cover : (safeCircle V d)ᶜ ⊆ ⋃ v ∈ V, badArc v d := by
    intro t ht
    change ¬∀ v ∈ V, d < ‖v • t‖ at ht
    push Not at ht
    obtain ⟨v,hv,hle⟩ := ht
    exact mem_iUnion₂.mpr ⟨v, hv, hle⟩
  have bound := (measureReal_mono (μ := (volume : Measure UnitAddCircle))
    cover (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le V (fun v => badArc v d))
  have arc : ∀ v ∈ V, volume.real (badArc v d) = 2*d := by
    intro v hv
    rw [Measure.real, volume_badArc (hp _ hv), min_eq_right (by linarith),
      ENNReal.toReal_ofReal (by linarith)]
  have one : (volume : Measure UnitAddCircle).real univ = 1 := by simp [Measure.real]
  rw [measureReal_compl (measurableSet_safeCircle V d), one, Finset.sum_congr rfl arc,
      Finset.sum_const, nsmul_eq_mul] at bound
  have hc' : (V.card : ℝ) ≤ 1 := by exact_mod_cast hc
  linarith [mul_le_mul_of_nonneg_right hc' hd]

/-- Apply dilation at the fixed factor 1 + κ/2. Monotonicity then covers
both possible orders of 1/N and 1/(2m), with m the subset cardinality. -/
private theorem majority_of_measure (V : Finset ℕ) (hp : ∀ v ∈ V, 0 < v)
    {N : ℕ} (hN : 4 ≤ N) {κ : ℝ} (hk : 0 < κ) (hk' : κ ≤ 1/4)
    (baseline : 2 ≤ V.card → κ < volume.real (uncovered V (1/(2*V.card))))
    (avoid : volume.real (safeCircle V (1/(N:ℝ))) ≤ κ/4) :
    (1/2 + κ/4) * (N : ℝ) < V.card := by
  have hn : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := by linarith
  have hc : 2 ≤ V.card := by
    by_contra! h
    have hsmall := small_set V hp (by omega) (d := 1/(N:ℝ)) (by positivity)
      (by rw [div_le_iff₀ hn0]; linarith)
    linarith
  have hm : (2 : ℝ) ≤ V.card := by exact_mod_cast hc
  have hm0 : (0 : ℝ) < V.card := by linarith
  let d : ℝ := 1 / (2*V.card)
  let s : ℝ := 1 + κ/2
  have hd : d ≤ 1 := by
    unfold d
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hs : 1 ≤ s := by unfold s; linarith
  have hbase : κ < (volume (uncovered V d)).toReal := baseline hc
  have dil := covered_dilation V hp hd hs
  have loss := mul_lt_mul_of_pos_left hbase (show 0 < s by linarith)
  have gain : κ/2 < (volume (uncovered V (s*d))).toReal := by
    unfold s at dil loss ⊢
    nlinarith only [dil, loss, sq_nonneg κ]
  rw [volume_uncovered] at gain
  by_contra! h
  have hrad : 1/(N:ℝ) ≤ s*d := by
    unfold s d
    rw [← mul_div_assoc, div_le_div_iff₀ hn0 (by positivity)]
    linarith
  have hsub : safeCircle V (s*d) ⊆ safeCircle V (1/(N:ℝ)) :=
    fun _ ht v hv => hrad.trans_lt (ht v hv)
  exact (not_lt_of_ge ((measureReal_mono hsub).trans avoid)) (lt_of_lt_of_le
    (show κ/4 < κ/2 by linarith) gain.le)

set_option maxRecDepth 16384 in
/-- The measure gain gives a strict majority, also for sets with fewer than two speeds. -/
theorem uyar : Height.UyarGoal := by
  intro V hp N hN avoid
  have h := majority_of_measure V hp hN (κ := 1/2^117) (by norm_num) (by norm_num)
    (fun hc => lonely_runner_uncovered_measure V hc hp)
  rw [show (1:ℝ)/2^117/4 = 1/2^119 by norm_num] at h
  exact h avoid

end Height.Work4
