module

public import Height.Task6.Grid
public import Height.Task6.Profile

/-! Circle intervals around the rational blocking centres. -/
@[expose] public section
noncomputable section
namespace Height.Work6

open MeasureTheory Finset
open scoped ENNReal
local notation "𝕋" => UnitAddCircle

def centreBall (N : ℕ) {v : ℕ} [NeZero v] (j : ZMod v) : Set 𝕋 :=
  Metric.closedBall (ZMod.toAddCircle j) (radius N / v)

theorem nsmul_centre {v : ℕ} [NeZero v] (j : ZMod v) :
    v • ZMod.toAddCircle j = 0 := by
  rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]

theorem blocked_has_centre {N v : ℕ} [NeZero v] {t : 𝕋} (ht : t ∈ blocked N v) :
    ∃ j : ZMod v, t ∈ centreBall N j := by
  induction t using QuotientAddGroup.induction_on with
  | _ y =>
    let j := round ((v:ℝ)*y)
    refine ⟨(j : ZMod v), ?_⟩
    change ‖v • (y : 𝕋)‖ ≤ radius N at ht
    rw [norm_nat_coe] at ht
    have hv : (0:ℝ) < v := by exact_mod_cast NeZero.pos v
    change dist (y : 𝕋) (ZMod.toAddCircle (j : ZMod v)) ≤ radius N / v
    rw [ZMod.toAddCircle_intCast, dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
    apply (round_le _ 0).trans
    rw [Int.cast_zero, sub_zero, le_div_iff₀ hv]
    have he : (y-(j:ℝ)/v)*(v:ℝ) = (v:ℝ)*y-(j:ℝ) := by field_simp
    calc
      _ = |(y-(j:ℝ)/v)*(v:ℝ)| := by rw [abs_mul, abs_of_pos hv]
      _ ≤ _ := by rw [he]; exact ht

theorem centre_deleted {n u v : ℕ} {U : Speeds} [NeZero u] [NeZero v]
    (hu : u ∈ earlier n U v) {j : ZMod u} {k : ZMod v}
    (he : ZMod.toAddCircle j = ZMod.toAddCircle k)
    {t : 𝕋} (ht : t ∈ centreBall (n+1) k) :
    t ∉ retained n U v := by
  let c := ZMod.toAddCircle k
  have huc : u • c = 0 := by dsimp [c]; rw [← he]; exact nsmul_centre j
  have hvc : v • c = 0 := nsmul_centre k
  have hgc : u.gcd v • c = 0 := by
    rw [← natCast_zsmul (n := u.gcd v), Nat.gcd_eq_gcd_ab, add_smul,
      mul_smul, mul_smul, smul_comm (u:ℤ), smul_comm (v:ℤ)]
    simp [natCast_zsmul, huc, hvc]
  have ht' : ‖t-c‖ ≤ radius (n+1) / (v:ℝ) := by
    simpa [centreBall, c, Metric.mem_closedBall, dist_eq_norm] using ht
  have hk : (0:ℝ) < deletionDivisor u v := by exact_mod_cast deletionDivisor_pos (u := u) (NeZero.pos v)
  have hv : (0:ℝ) < v := by exact_mod_cast NeZero.pos v
  have hgv : (u.gcd v : ℝ) * (deletionDivisor u v : ℝ) = v := by
    exact_mod_cast gcd_mul_deletionDivisor u v
  have hdel : t ∈ deletes (n+1) u v := by
    change ‖u.gcd v • t‖ ≤ radius (n+1) / (deletionDivisor u v : ℝ)
    rw [← sub_zero (u.gcd v • t), ← hgc, ← smul_sub]
    refine norm_nsmul_le.trans ?_
    calc
      _ ≤ (u.gcd v : ℝ) * (radius (n+1) / v) :=
        mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg _)
      _ = _ := by field_simp [hk.ne', hv.ne']; rw [← hgv]; ring
  exact fun hr => (mem_retained.mp hr).2 u hu hdel

/-- Periodizing the real interval profile bounds a circle overlap, including
arcs that cross the endpoint of a chosen fundamental interval. -/
theorem circle_overlap_profile {a b x : ℝ} (ha : a < 1/2) :
    volume (Metric.closedBall (0:𝕋) a ∩ Metric.closedBall (x:𝕋) b) ≤
      ∑' j : ℤ, ENNReal.ofReal (intervalProfile a b (x+j)) := by
  let E := Metric.closedBall (0:𝕋) a ∩ Metric.closedBall (x:𝕋) b
  have hE : MeasurableSet E :=
    Metric.isClosed_closedBall.measurableSet.inter Metric.isClosed_closedBall.measurableSet
  have hI : Set.Ioc (-(1/2):ℝ) (1/2) ⊆ Metric.closedBall (0:ℝ) (|1|/2) := by
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add, abs_one]
    exact Set.Ioc_subset_Icc_self
  have hproj := AddCircle.add_projection_respects_measure (T := (1:ℝ)) (-(1/2)) hE
  have hfund : -(1/2:ℝ)+1 = 1/2 := by ring
  rw [hfund] at hproj
  rw [show volume E = _ from hproj]
  have hb0 : (↑) ⁻¹' Metric.closedBall (0:𝕋) a ∩ Set.Ioc (-(1/2):ℝ) (1/2) =
      Metric.closedBall (0:ℝ) a := by
    have he := AddCircle.coe_real_preimage_closedBall_inter_eq (p := (1:ℝ)) _ hI (ε := a)
    have hsub : Metric.closedBall (0:ℝ) a ⊆ Set.Ioc (-(1/2):ℝ) (1/2) := by
      rw [Real.closedBall_eq_Icc, zero_sub, zero_add]
      intro t ⟨h₁, h₂⟩
      exact ⟨by linarith, by linarith⟩
    rw [abs_one, ite_eq_left ha, Set.inter_eq_left.mpr hsub] at he
    simpa only [AddCircle.coe_zero] using he
  have hpre :
      QuotientAddGroup.mk ⁻¹' E ∩ Set.Ioc (-(1/2):ℝ) (1/2) =
        ⋃ j : ℤ, Set.Icc (-a) a ∩ Set.Icc (x+j-b) (x+j+b) := by
    change ((↑) ⁻¹' Metric.closedBall (0:𝕋) a ∩
        (↑) ⁻¹' Metric.closedBall (x:𝕋) b) ∩ Set.Ioc (-(1/2):ℝ) (1/2) = _
    rw [Set.inter_right_comm, hb0, AddCircle.coe_real_preimage_closedBall_eq_iUnion,
      Set.inter_iUnion, Real.closedBall_eq_Icc, zero_sub, zero_add]
    simp only [Real.closedBall_eq_Icc, zsmul_eq_mul, mul_one]
  rw [hpre]
  exact (measure_iUnion_le _).trans_eq (tsum_congr fun j => intervalProfile_mass a b (x+j))

end Height.Work6
