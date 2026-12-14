module

public import Height.Round3
public import Height.Removal.Divisor
public import Height.Task8.Primitive

@[expose] public section

namespace Height.Work9

open Finset Translation
open scoped Classical

noncomputable section

variable {d : ℕ}

def scaled (k : ℕ) (a : Vec d) : Vec d := fun i => (k : ℤ) * a i

lemma scaled_ne_zero {a : Vec d} (ha : a ≠ 0) {k : ℕ} (hk : 0 < k) :
    scaled k a ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  intro hz
  have he : (k : ℤ) * a i = 0 := congrFun hz i
  exact hi (mul_eq_zero.mp he |>.resolve_left (by exact_mod_cast hk.ne'))

private lemma scaled_dot (k : ℕ) (a b : Vec d) :
    dot (scaled k a) b = (k : ℤ) * dot a b := by
  simp [dot, scaled, mul_sum, mul_assoc]

private lemma scaled_size (k : ℕ) (a : Vec d) :
    size (scaled k a) ≤ k * size a := by
  apply Work2.size_le.mpr
  intro i
  simpa only [scaled, Int.natAbs_mul, Int.natAbs_natCast] using
    Nat.mul_le_mul_left k (Work2.size_le.mp le_rfl i : (a i).natAbs ≤ size a)

private lemma direction_scaled (k : ℕ) (a : Vec d) (x : Torus d) :
    direction (scaled k a) x = k • direction a x := by
  simp only [direction, scaled, mul_smul, natCast_zsmul, smul_sum]

def replace (r : Row d) (a : Vec d) (ha : a ≠ 0) (q : ℕ) (hq : 0 < q) : Row d :=
  {r with a := a, nz := ha, q := q, pos := hq}

def common (r : Row d) : ℕ :=
  r.q.gcd (univ.gcd fun i => (r.a i).natAbs)

private lemma common_pos (r : Row d) : 0 < common r :=
  Nat.gcd_pos_of_pos_left _ r.pos

def quotientVec (r : Row d) : Vec d := fun i => r.a i / (common r : ℤ)

private lemma quotientVec_factor (r : Row d) : scaled (common r) (quotientVec r) = r.a := by
  funext i
  apply Int.mul_ediv_cancel'
  apply Int.natCast_dvd.mpr
  exact (Nat.gcd_dvd_right _ _).trans (gcd_dvd (mem_univ i))

lemma quotientVec_ne_zero (r : Row d) : quotientVec r ≠ 0 := by
  intro h
  apply r.nz
  rw [← quotientVec_factor r, h]
  funext i
  exact mul_zero (common r : ℤ)

/-- Cancel the gcd of the numerator entries and the denominator. -/
def normalize (r : Row d) : Row d :=
  replace r (quotientVec r) (quotientVec_ne_zero r) (r.q / common r)
    (residual_pos _ r.pos)

private lemma normalize_factor (r : Row d) : common r * (normalize r).q = r.q :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

lemma normalize_reduced (r : Row d) : reduced (normalize r) := by
  change (normalize r).q.gcd (univ.gcd fun i => (quotientVec r i).natAbs) = 1
  apply Nat.eq_of_mul_eq_mul_left (common_pos r)
  have h := Work8.gcd_scale (common r : ℤ) (quotientVec r)
  rw [Int.natAbs_natCast] at h
  change (univ.gcd fun i => (scaled (common r) (quotientVec r) i).natAbs) = _ at h
  rw [quotientVec_factor r] at h
  rw [← Nat.gcd_mul_left, normalize_factor, ← h, mul_one]
  rfl

lemma normalize_dvd (r : Row d) : (normalize r).q ∣ r.q :=
  ⟨common r, by rw [mul_comm, normalize_factor]⟩

lemma normalize_size (r : Row d) : size (normalize r).a ≤ size r.a := by
  apply Work2.size_le.mpr
  intro i
  have h := congrArg (fun x : Vec d => (x i).natAbs) (quotientVec_factor r)
  change (((common r : ℤ) * quotientVec r i).natAbs) = (r.a i).natAbs at h
  rw [Int.natAbs_mul, Int.natAbs_natCast] at h
  exact (Nat.le_mul_of_pos_left _ (common_pos r)).trans (h.le.trans (Work2.size_le.mp le_rfl i))

lemma normalize_eqn (r : Row d) (b : Vec d) {v : ℤ} (h : (r.q : ℤ) * v = dot r.a b) :
    ((normalize r).q : ℤ) * v = dot (normalize r).a b := by
  have hg : (common r : ℤ) ≠ 0 := by exact_mod_cast (common_pos r).ne'
  apply mul_left_cancel₀ hg
  rw [← mul_assoc, ← Nat.cast_mul, normalize_factor]
  change (r.q : ℤ) * v = (common r : ℤ) * dot (quotientVec r) b
  rw [← scaled_dot, quotientVec_factor, h]

/-- Cancellation leaves the phase unchanged at every point of the original torus. -/
lemma normalize_phase (r : Row d) {M : ℕ} (hr : r.q ∣ M) (x : Torus d) :
    phase M (normalize r) x = phase M r x := by
  obtain ⟨t, ht⟩ := hr
  have h : M = (normalize r).q * (common r * t) := by
    rw [ht, ← mul_assoc, mul_comm (normalize r).q, normalize_factor]
  have he : M / (normalize r).q = common r * t := by
    rw [h, Nat.mul_div_cancel_left _ (normalize r).pos]
  have he' : M / r.q = t := by rw [ht, Nat.mul_div_cancel_left _ r.pos]
  change (M / (normalize r).q) • direction (quotientVec r) x =
    (M / r.q) • direction r.a x
  rw [he, he', ← quotientVec_factor r, direction_scaled, smul_smul, mul_comm t]

/-- Clear the factor of the denominator shared with D. -/
def clearRow (r : Row d) {D : ℕ} (hD : 0 < D) : Row d :=
  replace r (scaled (D / r.q.gcd D) r.a)
    (scaled_ne_zero r.nz
      (Nat.div_pos (Nat.le_of_dvd hD (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_left _ r.pos)))
    (residual D r.q) (residual_pos _ r.pos)

lemma clearRow_reduced (r : Row d) {D : ℕ} (hD : 0 < D) (hr : reduced r) :
    reduced (clearRow r hD) := by
  change (r.q / r.q.gcd D).Coprime (univ.gcd fun i => ((D / r.q.gcd D : ℕ) * (r.a i : ℤ)).natAbs)
  rw [Work8.gcd_scale, Int.natAbs_natCast]
  exact (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ r.pos)).mul_right
    (hr.coprime_dvd_left ⟨r.q.gcd D, by
      rw [mul_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]⟩)

lemma clearRow_dvd (r : Row d) {D M : ℕ} (hD : 0 < D) (hd : D ∣ M) (hr : r.q ∣ M) :
    (clearRow r hD).q ∣ M/D := by
  have hl := Nat.lcm_dvd hr hd
  rw [← residual_lcm D r.pos] at hl
  exact (Nat.dvd_div_iff_mul_dvd hd).mpr (by rw [mul_comm]; exact hl)

lemma clearRow_size (r : Row d) {D : ℕ} (hD : 0 < D) :
    size (clearRow r hD).a ≤ D * size r.a :=
  (scaled_size _ _).trans (Nat.mul_le_mul_right _ (Nat.div_le_self _ _))

private lemma clearRow_mul (r : Row d) {D : ℕ} (hD : 0 < D) :
    (clearRow r hD).q * D = (D / r.q.gcd D) * r.q := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left D r.pos)
  change r.q.gcd D * (r.q / r.q.gcd D * D) = r.q.gcd D * (D / r.q.gcd D * r.q)
  rw [← mul_assoc, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _), mul_comm]

lemma clearRow_eqn (r : Row d) {D : ℕ} (hD : 0 < D) (b : Vec d) {v : ℤ}
    (h : (r.q : ℤ) * v = dot r.a b) :
    ((clearRow r hD).q : ℤ) * ((D : ℤ) * v) = dot (clearRow r hD).a b := by
  change _ = dot (scaled (D / r.q.gcd D) r.a) b
  rw [scaled_dot, ← h, ← mul_assoc, ← mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul, clearRow_mul]

lemma clearRow_phase (r : Row d) {D M : ℕ} (hD : 0 < D) (hd : D ∣ M) (hr : r.q ∣ M)
    (x : Torus d) : phase (M/D) (clearRow r hD) x = phase M r x := by
  have he : (M/D / (clearRow r hD).q) * (D / r.q.gcd D) = M/r.q := by
    apply Nat.eq_of_mul_eq_mul_right r.pos
    rw [mul_assoc, ← clearRow_mul r hD, ← mul_assoc,
      Nat.div_mul_cancel (clearRow_dvd r hD hd hr), Nat.div_mul_cancel hd, Nat.div_mul_cancel hr]
  change (M/D / (clearRow r hD).q) • direction (scaled (D / r.q.gcd D) r.a) x =
    (M / r.q) • direction r.a x
  rw [direction_scaled, smul_smul, he]

lemma phase_integral {r : Row d} (h : r.q = 1) (M : ℕ) (x : Torus d) :
    phase M r x = direction r.a (M • x) := by
  simp only [phase, h, Nat.div_one, direction, Pi.smul_apply, smul_sum]
  exact sum_congr rfl fun i _ => smul_comm _ _ _

end

end Height.Work9
