module

public import LonelyRunner.Periodization

@[expose] public section

open MeasureTheory Set

namespace LonelyRunner

private theorem shared_arc {u v M : ℕ} (huv : u ≤ v)
    (hM : 0 < M) (hh : v / Nat.gcd u v ≤ M) {d : ℝ} :
    badArc (Nat.gcd u v) (d/M) ⊆ badArc u d ∩ badArc v d := by
  let g := Nat.gcd u v
  have hMu : u/g ≤ M := (Nat.div_le_div_right huv).trans hh
  have hp : (0:ℝ) < M := by exact_mod_cast hM
  intro t ht
  have hdist : ‖g • t‖ ≤ d/M := ht
  have hbound (a : ℕ) (ha : g ∣ a) (hle : a/g ≤ M) : t ∈ badArc a d := by
    change ‖a • t‖ ≤ d
    calc
      _ = ‖(a/g) • (g • t)‖ := by rw [← mul_smul, Nat.div_mul_cancel ha]
      _ ≤ (a/g : ℕ) * ‖g • t‖ := norm_nsmul_le
      _ ≤ (M:ℝ)*(d/M) := mul_le_mul (by exact_mod_cast hle) hdist (norm_nonneg _) hp.le
      _ = d := by field_simp
  exact ⟨hbound u (Nat.gcd_dvd_left _ _) hMu, hbound v (Nat.gcd_dvd_right _ _) hh⟩

/-- At each selected speed discard the arc about the centers it shares with one
slower speed. Taking the least covering speed proves that this preserves the union. -/
theorem removed_centers_measure {V A : Finset ℕ} (hV : 2 ≤ V.card)
    (hp : ∀ v ∈ V, 0 < v) (hA : A ⊆ V) (f : ℕ → ℕ) {M : ℕ} (hM : 0 < M)
    (hpred : ∀ v ∈ A, f v ∈ V ∧ f v < v ∧ v / Nat.gcd (f v) v ≤ M) :
    (A.card : ℝ) / ((M:ℝ)*V.card) ≤
      (volume (uncovered V (1/(2*V.card)))).toReal := by
  classical
  let n : ℝ := V.card
  let d := 1/(2*n)
  have hn : 2 ≤ n := by dsimp [n]; exact_mod_cast hV
  have hn0 : 0 < n := by linarith
  have hMp : (0:ℝ) < M := by exact_mod_cast hM
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hd : 0 < d := by dsimp [d]; positivity
  have h2d : 2*d ≤ 1 := by dsimp [d]; rw [mul_one_div]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  let B (v : ℕ) := badArc v d
  let C (v : ℕ) := badArc (Nat.gcd (f v) v) (d/M)
  let keep (v : ℕ) := if v ∈ A then B v \ C v else B v
  have hsub (v : ℕ) (hv : v ∈ A) : C v ⊆ B (f v) ∩ B v := by
    obtain ⟨h₁,h₂,h₃⟩ := hpred v hv
    exact shared_arc h₂.le hM h₃
  have hcover : (safeCircle V d)ᶜ ⊆ ⋃ v ∈ V, keep v := by
    intro t ht
    let W := V.filter (fun v => t ∈ B v)
    have hW : W.Nonempty := by
      change ¬∀ v ∈ V, d < ‖v • t‖ at ht
      push Not at ht
      obtain ⟨v,hv,hh⟩ := ht
      exact ⟨v,Finset.mem_filter.mpr ⟨hv,hh⟩⟩
    let v := W.min' hW
    have hv := Finset.mem_filter.mp (W.min'_mem hW)
    apply mem_iUnion₂.mpr ⟨v,hv.1,?_⟩
    by_cases h : v ∈ A
    · simp only [keep, h, ↓reduceIte, mem_sdiff]
      refine ⟨hv.2, fun hc => ?_⟩
      have hw : f v ∈ W := Finset.mem_filter.mpr ⟨(hpred v h).1,(hsub v h hc).1⟩
      exact (not_lt_of_ge (W.min'_le _ hw)) (hpred v h).2.1
    · simpa only [keep,h,↓reduceIte] using hv.2
  have hB (v : ℕ) (hv : v ∈ V) : volume.real (B v) = 2*d := by
    simp [Measure.real,B,volume_badArc (hp _ hv),min_eq_right h2d, hd.le]
  have hC (v : ℕ) (hv : v ∈ A) : volume.real (C v) = 2*(d/M) := by
    have hg := Nat.gcd_pos_of_pos_left v (hp _ (hpred v hv).1)
    have hu : 2*(d/M) ≤ 1 := by
      have h := div_le_self hd.le hM1; linarith
    simp [Measure.real, C, volume_badArc hg, min_eq_right hu, div_nonneg hd.le hMp.le]
  have hvalue (v : ℕ) (hv : v ∈ V) :
      volume.real (keep v) = 2*d - (if v ∈ A then 2*(d/M) else 0) := by
    by_cases h : v ∈ A
    · simp only [keep,h,↓reduceIte,measureReal_sdiff (μ := (volume : Measure UnitAddCircle)) ((hsub v h).trans inter_subset_right)
        (measurableSet_badArc _ _) (measure_ne_top _ _),hB _ hv,hC _ h]
    · simp [keep,h,hB _ hv]
  have hmass := (measureReal_mono (μ := (volume : Measure UnitAddCircle)) hcover (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le V keep)
  rw [measureReal_compl (measurableSet_safeCircle V d), Finset.sum_congr rfl hvalue,
      Finset.sum_sub_distrib] at hmass
  have hsum : (∑ v ∈ V, if v ∈ A then 2*(d/M) else 0) = A.card*(2*(d/M)) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hA]
    simp
  rw [hsum] at hmass
  have hu : (volume : Measure UnitAddCircle).real univ = 1 := by simp [Measure.real]
  simp only [hu, Finset.sum_const, nsmul_eq_mul] at hmass
  change 1-volume.real (safeCircle V d) ≤ n*(2*d)-A.card*(2*(d/M)) at hmass
  rw [show n*(2*d)=1 by dsimp [d]; field_simp] at hmass
  rw [volume_uncovered]; change (A.card:ℝ)/(M*n) ≤ volume.real (safeCircle V d)
  rw [show (A.card:ℝ)/(M*n) = A.card*(2*(d/M)) by dsimp [d]; ring]
  linarith

/-- The speeds with a smaller partner of bounded reduced height. -/
noncomputable def hasClosePredecessor (V : Finset ℕ) (M : ℕ) : Finset ℕ := by
  classical
  exact V.filter (fun v => ∃ u ∈ V, u < v ∧ v / Nat.gcd u v ≤ M)

theorem close_predecessors_measure {V : Finset ℕ} (hV : 2 ≤ V.card)
    (hp : ∀ v ∈ V, 0 < v) {M : ℕ} (hM : 0 < M) :
    ((hasClosePredecessor V M).card : ℝ) / ((M:ℝ)*V.card) ≤
      (volume (uncovered V (1/(2*V.card)))).toReal := by
  classical
  let A := hasClosePredecessor V M
  have ha (v : ℕ) (hv : v ∈ A) := (Finset.mem_filter.mp hv).2
  let f (v : ℕ) := if h : v ∈ A then Classical.choose (ha v h) else 0
  apply removed_centers_measure (A := A) hV hp (Finset.filter_subset _ _) f hM
  intro v hv
  have he : f v = Classical.choose (ha v hv) := by
    dsimp only [f]; split <;> rfl
  rw [he]; exact Classical.choose_spec (ha v hv)

theorem remaining_heights_exceed (V : Finset ℕ) (M : ℕ) {u v : ℕ}
    (hu : u ∈ V) (hv : v ∈ V \ hasClosePredecessor V M) (huv : u < v) :
    M < v / Nat.gcd u v := by
  classical
  obtain ⟨hvin,hvout⟩ := Finset.mem_sdiff.mp hv
  by_contra! h
  exact hvout (Finset.mem_filter.mpr ⟨hvin,u,hu,huv,h⟩)

/-- The graph-selection deletion budget at the exact R3 parameters. -/
theorem r3_deletion_budget {V : Finset ℕ} (hV : 2 ≤ V.card) (hp : ∀ v ∈ V, 0 < v)
    (hm : (volume (uncovered V (1/(2*V.card)))).toReal ≤ 1/(2:ℝ)^117) :
    256 * (hasClosePredecessor V (2^109)).card ≤ V.card := by
  have h := (close_predecessors_measure hV hp (M := 2^109) (by norm_num)).trans hm
  have hn : (0:ℝ) < V.card := by exact_mod_cast (show 0 < V.card by omega)
  rw [div_le_iff₀ (by positivity)] at h
  push_cast at h
  exact_mod_cast (show (256:ℝ)*(hasClosePredecessor V (2^109)).card ≤ V.card by norm_num1; linarith only [h])

set_option maxRecDepth 4096 in
theorem r3_bounds_of_many_close_predecessors {V : Finset ℕ} (hV : 2 ≤ V.card)
    (hp : ∀ v ∈ V, 0 < v) (hm : V.card < 256 * (hasClosePredecessor V (2^109)).card) :
    1/(2:ℝ)^117 < (volume (uncovered V (1/(2*V.card)))).toReal ∧
      ∃ t : ℝ, ∀ v ∈ V, (1+1/((2:ℝ)^117-1))/(2*V.card) < distZ (v*t) := by
  have hg : 1/(2:ℝ)^117 < (volume (uncovered V (1/(2*V.card)))).toReal := by
    by_contra! h
    exact (not_lt_of_ge (r3_deletion_budget hV hp h)) hm
  exact ⟨hg, gap_of_uncovered_measure hV hp (by norm_num) hg⟩

end LonelyRunner
