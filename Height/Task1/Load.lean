module

public import Height.Task1.Slack
public import Mathlib.NumberTheory.Divisors

@[expose] public section

/-! The maximizing divisor and the loss of saturated logarithms. -/
namespace Height.Work1
open Finset Real
noncomputable section
open scoped Classical

def slots (V : Speeds) (D : ℕ) (X : ℝ) (p : ℕ) :=
  V.filter fun v => p ∣ period D v ∧ (period D v : ℝ) ≤ X

def weight (s : ℝ) (D v : ℕ) := min 2 (log (period D v) / log s)
def mass (V : Speeds) (s : ℝ) (D : ℕ) := ∑ v ∈ V, weight s D v
def potential (V : Speeds) (s w : ℝ) (D : ℕ) := log D / log s - w * √(mass V s D)

variable {s X w : ℝ} {V : Speeds} {D d p G : ℕ}

lemma period_dvd_iff (hd : 0 < D) (v a : ℕ) : period D v ∣ a ↔ D ∣ v*a := by
  constructor
  · rintro ⟨c,rfl⟩
    rw [← mul_assoc, mul_comm v, period_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  · intro h
    have e : v*a ≡ v*0 [MOD D] := by rw [mul_zero]; exact h.modEq_zero_nat
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.cancel_left_div_gcd hd e)

lemma period_mono (hd : 0 < D) (hdv : d ∣ D) (v : ℕ) : period d v ∣ period D v := by
  rw [period_dvd_iff (Nat.pos_of_dvd_of_pos hdv hd)]
  exact hdv.trans ((period_dvd_iff hd _ _).mp (dvd_refl _))

lemma period_step (hd : 0 < D) (hp : p ∣ D) (v : ℕ) (h : p ∣ period D v) :
    p * period (D/p) v = period D v := by
  have pp := Nat.pos_of_dvd_of_pos hp hd
  have pos := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hp) hd
  have step (a) : period (D/p) v ∣ a ↔ period D v ∣ p*a := by
    rw [period_dvd_iff pos,period_dvd_iff hd,Nat.div_dvd_iff_dvd_mul hp pp, mul_left_comm]
  apply Nat.dvd_antisymm
  · have e := (step (period D v/p)).mpr (by rw [Nat.mul_div_cancel' h])
    exact (Nat.dvd_div_iff_mul_dvd h).mp e
  · exact (step _).mp (dvd_refl _)

lemma weight_nonneg (hs : 1 < s) (D v : ℕ) : 0 ≤ weight s D v :=
  le_min (by norm_num) (div_nonneg (log_natCast_nonneg _) (log_pos hs).le)

lemma mass_nonneg (hs : 1 < s) (V : Speeds) (D : ℕ) : 0 ≤ mass V s D :=
  sum_nonneg fun _ _ => weight_nonneg hs _ _

lemma mass_upper (V : Speeds) (s : ℝ) (D : ℕ) [NeZero D] :
    mass V s D ≤ 2 * (moving V D).card := by
  have sub : moving V D ⊆ V := filter_subset _ _
  have eq : ∑ v ∈ moving V D, weight s D v = mass V s D := by
    apply sum_subset sub
    intro v hv h
    have dv : D ∣ v := by_contra fun nd => h (mem_moving.mpr ⟨hv,nd⟩)
    simp [weight,(period_one v).mpr dv]
  rw [← eq,mul_comm,← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun _ _ => min_le_left ..

lemma mass_drop (hd : 0 < D) (hp : p ∣ D) (hs : 1 < s) (hx : X ≤ s^2) :
    ((slots V D X p).card:ℝ) * (log p / log s) ≤ mass V s D - mass V s (D/p) := by
  let _ : NeZero D := ⟨hd.ne'⟩
  have pp := Nat.pos_of_dvd_of_pos hp hd
  have dd := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hp) hd
  let _ : NeZero (D/p) := ⟨dd.ne'⟩
  have sl := log_pos hs
  have ss : 0 < s := by linarith
  unfold mass
  rw [← sum_sub_distrib, ← nsmul_eq_mul, ← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show slots V D X p ⊆ V from filter_subset _ _) ?_)
  · apply sum_le_sum
    intro v hv
    obtain ⟨hv',hvp,hx'⟩ := mem_filter.mp hv
    have hpos := period_pos (D := D) v
    have hpos' := period_pos (D := D/p) v
    have le : log (period D v) / log s ≤ 2 := by
      rw [div_le_iff₀ sl]
      have l := log_le_log (Nat.cast_pos.mpr hpos) (hx'.trans hx)
      rw [log_pow] at l
      simpa using l
    have eq : log (period D v) = log p + log (period (D/p) v) := by
      rw [← period_step hd hp v hvp,Nat.cast_mul, log_mul (by positivity) (by positivity)]
    unfold weight
    rw [min_eq_right le, eq, add_div]
    linarith [min_le_right (2:ℝ) (log (period (D/p) v) / log s)]
  · intro v _ _
    have dv := Nat.le_of_dvd (period_pos (D := D) v)
      (period_mono hd (Nat.div_dvd_of_dvd hp) v)
    exact sub_nonneg.mpr (min_le_min le_rfl (div_le_div_of_nonneg_right
      (log_le_log (Nat.cast_pos.mpr (period_pos v)) (Nat.cast_le.mpr dv)) sl.le))

private lemma sqrt_drop {a b l k n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hk : a ≤ 2*k) (hw : 0 < w) (hl : 0 < l) (hn : 0 ≤ n)
    (drop : n*l ≤ a-b) (comp : w*√a - w*√b ≤ l) :
    n ≤ 2*√(2*k)/w := by
  have ba : b ≤ a := by linarith [mul_nonneg hn hl.le]
  have sq : √a + √b ≤ 2*√(2*k) := by
    linarith [sqrt_le_sqrt hk, sqrt_le_sqrt ba]
  rw [le_div_iff₀ hw]
  apply le_of_mul_le_mul_right _ hl
  calc
    _ ≤ w*(a-b) := by linarith only [mul_le_mul_of_nonneg_left drop hw.le]
    _ = (w*√a-w*√b)*(√a+√b) := by
      linear_combination -w * sq_sqrt ha + w * sq_sqrt hb
    _ ≤ l*(2*√(2*k)) := mul_le_mul comp sq (by positivity) hl.le
    _ = _ := mul_comm ..

/-- A positive potential supplies a nontrivial divisor with every short
prime load bounded, including primes shared by several composite periods. -/
theorem select_divisor (hg : 0 < G) (hs : 1 < s) (hx : X ≤ s^2) (hw : 0 < w)
    (pos : 0 < potential V s w G) :
    ∃ D, D ∣ G ∧ 1 < D ∧ ∀ p ∈ D.primeFactors,
      ((slots V D X p).card:ℝ) ≤ 2*√(2*(moving V D).card)/w := by
  have mem := Nat.mem_divisors_self G hg.ne'
  obtain ⟨D,hD,maxD⟩ := G.divisors.exists_max_image (potential V s w) ⟨G,mem⟩
  have dg := (Nat.mem_divisors.mp hD).1
  have hd := Nat.pos_of_dvd_of_pos dg hg
  let _ : NeZero D := ⟨hd.ne'⟩
  have h1 : 1 < D := by
    have h := pos.trans_le (maxD G mem)
    by_contra! hle
    have eq : D = 1 := by omega
    unfold potential at h
    rw [eq,Nat.cast_one,log_one,zero_div] at h
    exact h.not_ge (sub_nonpos.mpr (by positivity))
  refine ⟨D,dg,h1,?_⟩
  intro p hp
  obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp hp
  have dp := Nat.div_dvd_of_dvd dv
  have cmp := maxD (D/p) (Nat.mem_divisors.mpr ⟨dp.trans dg,hg.ne'⟩)
  have dd := Nat.pos_of_dvd_of_pos dp hd
  have pl := log_pos (show (1:ℝ) < p by exact_mod_cast pp.one_lt)
  have eq : log D = log p + log (D/p : ℕ) := by
    have e : (D:ℝ) = p * ((D/p : ℕ):ℝ) := by exact_mod_cast (Nat.mul_div_cancel' dv).symm
    rw [e, log_mul (by exact_mod_cast pp.ne_zero) (by positivity)]
  apply sqrt_drop (mass_nonneg hs V D) (mass_nonneg hs V (D/p)) (mass_upper V s D) hw
    (div_pos pl (log_pos hs)) (Nat.cast_nonneg _) (mass_drop hd dv hs hx)
  unfold potential at cmp
  rw [eq,add_div] at cmp
  linarith

end
end Height.Work1
