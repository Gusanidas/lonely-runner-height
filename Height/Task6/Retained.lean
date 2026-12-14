module

public import Height.Round2
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Retained components and their description by rational row tests. -/
@[expose] public section
noncomputable section
namespace Height.Work6

open MeasureTheory Finset
local notation "𝕋" => UnitAddCircle

def radius (N : ℕ) : ℝ := 1 / (N : ℝ)

def blocked (N v : ℕ) : Set 𝕋 := {t | ‖v • t‖ ≤ radius N}

def deletionDivisor (u v : ℕ) : ℕ := v / u.gcd v

def earlier (n : ℕ) (U : Speeds) (v : ℕ) : Speeds :=
  U.filter fun u => u < v ∧ deletionDivisor u v ≤ n^2

def deletes (N u v : ℕ) : Set 𝕋 :=
  {t | ‖u.gcd v • t‖ ≤ radius N / deletionDivisor u v}

def retained (n : ℕ) (U : Speeds) (v : ℕ) : Set 𝕋 :=
  blocked (n+1) v ∩ ⋂ u : ↥(earlier n U v), (deletes (n+1) u v)ᶜ

theorem mem_retained {n v : ℕ} {U : Speeds} {t : 𝕋} :
    t ∈ retained n U v ↔ t ∈ blocked (n+1) v ∧
      ∀ u ∈ earlier n U v, t ∉ deletes (n+1) u v := by
  simp [retained]

theorem measurable_blocked (N v : ℕ) : MeasurableSet (blocked N v) :=
  (isClosed_le (show Continuous (fun t : 𝕋 => ‖v • t‖) by fun_prop) continuous_const).measurableSet

theorem measurable_deletes (N u v : ℕ) : MeasurableSet (deletes N u v) :=
  (isClosed_le (show Continuous (fun t : 𝕋 => ‖u.gcd v • t‖) by fun_prop) continuous_const).measurableSet

theorem measurable_retained (n : ℕ) (U : Speeds) (v : ℕ) :
    MeasurableSet (retained n U v) :=
  (measurable_blocked _ _).inter
    (MeasurableSet.iInter fun _ => (measurable_deletes _ _ _).compl)

theorem retained_subset_blocked (n : ℕ) (U : Speeds) (v : ℕ) :
    retained n U v ⊆ blocked (n+1) v := Set.inter_subset_left

theorem gcd_mul_deletionDivisor (u v : ℕ) : u.gcd v * deletionDivisor u v = v :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)

theorem deletionDivisor_pos {u v : ℕ} (hv : 0 < v) : 0 < deletionDivisor u v := by
  have h := gcd_mul_deletionDivisor u v
  by_contra! hz
  simp [show deletionDivisor u v = 0 by omega] at h
  omega

theorem deletes_subset_earlier_block {N u v : ℕ} (hv : 0 < v) (huv : u ≤ v) :
    deletes N u v ⊆ blocked N u := by
  intro t ht
  let k := u / u.gcd v
  have hku : k * u.gcd v = u := Nat.div_mul_cancel (Nat.gcd_dvd_left u v)
  have hv' : deletionDivisor u v * u.gcd v = v := by
    rw [Nat.mul_comm, gcd_mul_deletionDivisor]
  have hg := Nat.gcd_pos_of_pos_right u hv
  have hk : k ≤ deletionDivisor u v := by
    exact Nat.le_of_mul_le_mul_right (by rwa [hku, hv']) hg
  change ‖u.gcd v • t‖ ≤ radius N / (deletionDivisor u v : ℝ) at ht
  change ‖u • t‖ ≤ radius N
  rw [← hku, mul_smul]
  refine norm_nsmul_le.trans ?_
  calc
    _ ≤ (deletionDivisor u v : ℝ) * ‖u.gcd v • t‖ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (norm_nonneg _)
    _ ≤ (deletionDivisor u v : ℝ) * (radius N / (deletionDivisor u v : ℝ)) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := mul_div_cancel₀ _ (by exact_mod_cast (deletionDivisor_pos (u := u) hv).ne')

/-- Follow each deleted component to a wider component at a smaller speed. -/
theorem retained_union {n : ℕ} {U : Speeds} (hU : Positive U) (t : 𝕋) :
    (∃ v ∈ U, t ∈ retained n U v) ↔ ∃ v ∈ U, t ∈ blocked (n+1) v := by
  refine ⟨fun ⟨v, hv, ht⟩ => ⟨v, hv, retained_subset_blocked n U v ht⟩, ?_⟩
  rintro ⟨v, hv, ht⟩
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    by_cases hr : t ∈ retained n U v
    · exact ⟨v, hv, hr⟩
    · have hn : ∃ u ∈ earlier n U v, t ∈ deletes (n+1) u v := by
        simpa [mem_retained, ht] using hr
      obtain ⟨u, hu, hd⟩ := hn
      obtain ⟨huU, huv, _⟩ := mem_filter.mp hu
      exact ih u huv huU (deletes_subset_earlier_block (hU v hv) huv.le hd)

theorem norm_nat_coe (v : ℕ) (t : ℝ) :
    ‖v • (t : 𝕋)‖ = |(v:ℝ)*t - (round ((v:ℝ)*t) : ℝ)| := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, UnitAddCircle.norm_eq]

/-- Within a blocked component, the row test is precisely divisibility of the
unique numerator of that component. This is valid on any real lift. -/
theorem mem_deletes_iff_dvd_round {N u v : ℕ} {t : ℝ} (hv : 0 < v)
    (hN : 2 < N) (ht : (t : 𝕋) ∈ blocked N v) :
    (t : 𝕋) ∈ deletes N u v ↔
      (deletionDivisor u v : ℤ) ∣ round ((v:ℝ)*t) := by
  let g := u.gcd v
  let k := deletionDivisor u v
  have hk : (0 : ℝ) < k := by
    exact_mod_cast deletionDivisor_pos (u := u) hv
  have hgv : (g : ℝ) * k = v := by
    exact_mod_cast gcd_mul_deletionDivisor u v
  have hhalf : radius N < 1/2 := by
    unfold radius
    have h : (2 : ℝ) < N := by exact_mod_cast hN
    exact (div_lt_div_iff_of_pos_left one_pos (by positivity) (by positivity)).2 h
  change ‖g • (t : 𝕋)‖ ≤ radius N / (k : ℝ) ↔
    (k : ℤ) ∣ round ((v:ℝ)*t)
  change ‖v • (t : 𝕋)‖ ≤ radius N at ht
  rw [norm_nat_coe] at ht ⊢
  constructor
  · intro hd
    let j := round ((g:ℝ)*t)
    have hnear : |(v:ℝ)*t - ((k:ℤ)*j : ℤ)| ≤ radius N := by
      push_cast
      rw [← hgv, show (g:ℝ)*(k:ℝ)*t - (k:ℝ)*(j:ℝ) =
        (k:ℝ)*((g:ℝ)*t - (j:ℝ)) by ring, abs_mul, abs_of_pos hk]
      exact (le_div_iff₀' hk).mp hd
    have he := abs_lt.mp (hnear.trans_lt hhalf)
    have hround : round ((v:ℝ)*t) = (k:ℤ)*j :=
      round_eq_iff.mpr ⟨by linarith [he.1], by linarith [he.2]⟩
    exact ⟨j, hround⟩
  · rintro ⟨j, hj⟩
    apply (round_le ((g:ℝ)*t) j).trans
    apply (le_div_iff₀' hk).mpr
    rw [hj] at ht
    push_cast at ht
    rw [← hgv, show (g:ℝ)*(k:ℝ)*t - (k:ℝ)*(j:ℝ) =
      (k:ℝ)*((g:ℝ)*t - (j:ℝ)) by ring, abs_mul, abs_of_pos hk] at ht
    exact ht

theorem blocked_mass {N v : ℕ} (hN : 2 ≤ N) (hv : 0 < v) :
    volume.real (blocked N v) = 2 / (N : ℝ) := by
  have h :
      blocked N v = (fun t : 𝕋 => (v:ℤ) • t) ⁻¹' Metric.closedBall 0 (radius N) := by
    ext t
    simp [blocked, Metric.mem_closedBall, dist_zero_right]
  have hmp := Measure.measurePreserving_zsmul (volume : Measure 𝕋)
    (by exact_mod_cast hv.ne' : (v:ℤ) ≠ 0)
  rw [h, hmp.measureReal_preimage Metric.isClosed_closedBall.measurableSet.nullMeasurableSet]
  have hr : 0 ≤ radius N := by unfold radius; positivity
  rw [measureReal_def, AddCircle.volume_closedBall]
  change (ENNReal.ofReal (min 1 (2 * radius N))).toReal = _
  rw [ENNReal.toReal_ofReal (le_min zero_le_one (mul_nonneg (by norm_num) hr))]
  unfold radius
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hle : 2 * (1 / (N:ℝ)) ≤ 1 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    simpa using hn
  rw [min_eq_right hle, mul_one_div]

theorem retained_mass_le {n v : ℕ} {U : Speeds} (hn : 1 ≤ n) (hv : 0 < v) :
    volume.real (retained n U v) ≤ 2 / ((n+1 : ℕ) : ℝ) := by
  rw [← blocked_mass (by omega) hv]
  exact measureReal_mono (retained_subset_blocked n U v)

end Height.Work6
