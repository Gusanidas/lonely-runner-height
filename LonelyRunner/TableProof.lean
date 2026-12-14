module

public import LonelyRunner.SlopeKnots
public import LonelyRunner.KnotTable
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

open Set

namespace LonelyRunner.RadiusTable

abbrev Id (D : RadiusTable) := Fin D.rows.length

def row (D : RadiusTable) (i : D.Id) := D.rows[i.val]
noncomputable def W (D : RadiusTable) (i : D.Id) : ℝ := D.weight (D.row i)
noncomputable def A (D : RadiusTable) (i : D.Id) : ℝ := D.base (D.row i)
noncomputable def B (D : RadiusTable) (i : D.Id) : ℝ := D.top (D.row i)

structure Valid (D : RadiusTable) : Prop where
  weightPos : 0 < D.weightDen
  lowerPos : 0 < D.lowerDen
  upperPos : 0 < D.upperDen
  one_le : ∀ i : D.Id, 1 ≤ D.base (D.row i)
  base_le : ∀ i : D.Id, D.base (D.row i) ≤ D.top (D.row i)

theorem weight_nonneg (D : RadiusTable) (i : D.Id) : 0 ≤ D.W i := by
  dsimp [W,weight]; positivity

theorem base_ge_one {D : RadiusTable} (h : D.Valid) (i : D.Id) : 1 ≤ D.A i := by unfold A; exact_mod_cast h.one_le i

theorem base_le_top {D : RadiusTable} (h : D.Valid) (i : D.Id) : D.A i ≤ D.B i := by unfold A B; exact_mod_cast h.base_le i

private theorem floor_scaled (a b n d : ℕ) :
    ⌊(a:ℚ)/b * (n/d)⌋ = ((a*n/(b*d) : ℕ) : ℤ) := by
  rw [div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul, Rat.floor_natCast_div_natCast]
  norm_cast

theorem slope_at_fraction (D : RadiusTable) (h : D.Valid) (n d : ℕ) :
    mixtureSlope Finset.univ D.W D.A D.B ((n:ℝ)/d) =
      (D.floorSum n d : ℝ)/(D.weightDen*D.lowerDen) - (D.mean : ℝ)*((n:ℝ)/d) := by
  let t : ℚ := (n:ℚ)/d
  let term (r : RadiusRow) := r.wt*r.lower *
    (r.upper*n / (D.upperDen*d) - r.lower*n / (D.lowerDen*d))
  have he (r : RadiusRow) (hab : D.base r ≤ D.top r) :
      D.weight r * D.base r * (Int.fract (D.base r*t) - Int.fract (D.top r*t)) =
        (term r : ℚ)/(D.weightDen*D.lowerDen) - D.weight r*(D.base r*(D.top r-D.base r))*t := by
    have hl := floor_scaled r.lower D.lowerDen n d
    have hu := floor_scaled r.upper D.upperDen n d
    change ⌊D.base r*t⌋ = _ at hl
    change ⌊D.top r*t⌋ = _ at hu
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hle := Int.floor_mono (mul_le_mul_of_nonneg_right hab ht)
    rw [hl,hu] at hle
    have hle' : r.lower*n / (D.lowerDen*d) ≤ r.upper*n / (D.upperDen*d) := by exact_mod_cast hle
    have hlq : (⌊D.base r*t⌋ : ℚ) = ((r.lower*n / (D.lowerDen*d) : ℕ) : ℚ) := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℚ)) hl
    have huq : (⌊D.top r*t⌋ : ℚ) = ((r.upper*n / (D.upperDen*d) : ℕ) : ℚ) := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℚ)) hu
    rw [Int.fract,Int.fract,hlq,huq]
    simp only [term,base,weight,top,Nat.cast_mul,Nat.cast_sub hle']; ring
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun (i : D.Id) _ => he (D.row i) (h.base_le i))
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul] at hsum
  have hterm : ∑ i : D.Id, (term (D.row i) : ℚ) = (D.floorSum n d : ℚ) := by
    rw [← Nat.cast_sum]; exact congrArg (fun m : ℕ => (m:ℚ)) (Fin.sum_univ_fun_getElem D.rows term)
  have hmean : ∑ i : D.Id, D.weight (D.row i)*(D.base (D.row i)*(D.top (D.row i)-D.base (D.row i))) = D.mean :=
    Fin.sum_univ_fun_getElem D.rows (fun r => D.weight r*(D.base r*(D.top r-D.base r)))
  rw [hterm,hmean] at hsum
  have hc := congrArg (fun q : ℚ => (q : ℝ)) hsum
  simpa only [mixtureSlope, W,A,B, Rat.cast_sum,Rat.cast_mul,Rat.cast_sub,Rat.cast_fract,
    Rat.cast_div,Rat.cast_natCast, t] using hc

private theorem slope_check (D : RadiusTable) (h : D.Valid) {p q n d : ℕ} (hq : 0 < q) (hd : 0 < d)
    (hcheck : D.checkAt p q n d = true) {c : ℚ} (hm : (p:ℚ)/q ≤ c+D.mean) :
    mixtureSlope Finset.univ D.W D.A D.B ((n:ℝ)/d) ≤ c*((n:ℝ)/d) := by
  rw [slope_at_fraction D h]
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hw : (0:ℝ) < D.weightDen := by exact_mod_cast h.weightPos
  have ha : (0:ℝ) < D.lowerDen := by exact_mod_cast h.lowerPos
  have hraw := of_decide_eq_true hcheck
  have hcast : ((D.floorSum n d:ℕ):ℝ)*d*q ≤ D.weightDen*D.lowerDen*p*(n:ℝ) := by exact_mod_cast hraw
  have hmain : (D.floorSum n d : ℝ)/(D.weightDen*D.lowerDen) ≤ ((p:ℝ)/q)*((n:ℝ)/d) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hw ha) (mul_pos hq' hd')]; nlinarith only [hcast]
  have hm' : (p:ℝ)/q ≤ (c:ℝ)+(D.mean:ℝ) := by
    have he : (((p:ℚ)/q : ℚ) : ℝ) ≤ ((c+D.mean : ℚ):ℝ) := by exact_mod_cast hm
    simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_add] using he
  nlinarith only [hmain, mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ (n:ℝ)/d)]

/-- An integer table for one bounded band, followed by the uniform large-argument estimate. -/
theorem slope_band (D : RadiusTable) (h : D.Valid) {p q l hden Z : ℕ} {c : ℚ}
    (hq : 0 < q) (hh : 0 < hden) (hc : 0 ≤ c)
    (hm : (p:ℚ)/q ≤ c+D.mean) (hcheck : D.checkBand p q l hden Z = true)
    (htail : (D.rows.map (fun r => D.weight r * D.base r)).sum ≤ c*Z)
    (t : ℝ) (ht : (l:ℝ)/hden ≤ t) : mixtureSlope Finset.univ D.W D.A D.B t ≤ c*t := by
  have hw (i : D.Id) (_ : i ∈ (Finset.univ : Finset D.Id)) := D.weight_nonneg i
  have hA (i : D.Id) (_ : i ∈ (Finset.univ : Finset D.Id)) := zero_lt_one.trans_le (base_ge_one h i)
  have hAB (i : D.Id) (_ : i ∈ (Finset.univ : Finset D.Id)) := base_le_top h i
  have hcr : (0:ℝ) ≤ c := by exact_mod_cast hc
  by_cases hZ : t ≤ Z
  · obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hcheck
    apply slope_bound_of_knots _ D.W D.A D.B hw hA hAB (by positivity : 0 ≤ (l:ℝ)/hden) hcr
      (slope_check D h hq hh hl hm) _ ⟨ht,hZ⟩
    intro i _ k hk
    let r := D.row i
    have hb' : (0:ℝ) < D.upperDen := by exact_mod_cast h.upperPos
    have hbr : D.B i = (r.upper:ℝ)/D.upperDen := by simp [B,top,r]
    have hb : (0:ℝ) < r.upper := by
      have hb := (hA i (Finset.mem_univ _)).trans_le (base_le_top h i)
      rw [hbr] at hb; exact (div_pos_iff_of_pos_right hb').mp hb
    have hh' : (0:ℝ) < hden := by exact_mod_cast hh
    have harg : (k:ℝ) / D.B i = ((k*D.upperDen : ℕ):ℝ)/r.upper := by rw [hbr,Nat.cast_mul,div_div_eq_mul_div]
    rw [harg] at hk ⊢
    have hk' : k < r.upper*Z /D.upperDen + 1 := by
      apply Nat.lt_add_one_of_le
      apply (Nat.le_div_iff_mul_le h.upperPos).mpr
      have := (div_le_iff₀ hb).mp hk.2
      exact_mod_cast (by simpa only [Nat.cast_mul,mul_comm (Z:ℝ)] using this : (k:ℝ)*D.upperDen ≤ r.upper*Z)
    have hklo : ¬ k*D.upperDen*hden < l*r.upper := by
      have H := (div_le_div_iff₀ hh' hb).mp hk.1
      exact not_lt_of_ge (by exact_mod_cast H)
    have hrmem : r ∈ D.rows := List.getElem_mem ..
    have htest := List.all_eq_true.mp (List.all_eq_true.mp hr r hrmem) k (List.mem_range.mpr hk')
    simp only [decide_eq_false hklo, Bool.false_or] at htest
    exact slope_check D h hq (by exact_mod_cast hb) htest hm
  · have hs := slope_le_total Finset.univ D.W D.A D.B hw (fun i hi => (hA i hi).le) t
    have he : (∑ i : D.Id, D.W i*D.A i) = ((D.rows.map (fun r => D.weight r * D.base r)).sum : ℚ) := by
      have eq := Fin.sum_univ_fun_getElem D.rows (fun r => D.weight r * D.base r)
      simpa only [Rat.cast_sum,Rat.cast_mul,W,A,row] using congrArg (fun q : ℚ => (q : ℝ)) eq
    rw [he] at hs
    exact hs.trans ((by exact_mod_cast htail : _ ≤ (c:ℝ)*Z).trans (mul_le_mul_of_nonneg_left (le_of_not_ge hZ) hcr))

end LonelyRunner.RadiusTable
