module

public import Height.Round3
public import Height.Removal.Iteration
public import Height.Task12.Elimination

@[expose] public section

namespace Height.Work12

open Removal Schedule

/-- Bounds needed by a removal run, with the large numerical input isolated
from the recursion on stages. -/
structure Limits (n X D U : ℕ) (a : ℝ) : Prop where
  room : ∀ d ≤ D, Room n X d
  upos : 0 < U
  one : 1 ≤ a
  exponential : Real.exp 6000 ≤ a
  count : 100*a ≤ n
  scaleA : 1000000*a ≤ X
  thetaU : 10 * (1/(U:ℝ)) ≤ theta
  small : a^4 * (1/(U:ℝ)) ≤ 1/1000000
  zeroTheta : 1/((n:ℝ)+1) ≤ theta

private lemma limits_of_parameters {n K J U A₀ : ℕ} (adm : Admissible J K)
    (hn : K^4 ≤ n) (hU₁ : 10*2^119 ≤ U) (hU₂ : 10^6*A₀^4 ≤ U)
    (hexp : Real.exp 6000 ≤ (A₀:ℝ))
    (hAn : 10^6*A₀ ≤ K) (hθ : 2^119 ≤ K) :
    Limits n (scale K n) (dimension J) U (A₀:ℝ) := by
  have p := Schedule.params adm hn
  have hu : 0 < U := lt_of_lt_of_le (by positivity) hU₁
  have huR : 0 < (U:ℝ) := by exact_mod_cast hu
  have kn : K ≤ n := (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans hn
  have kx : K ≤ scale K n := Nat.le_add_right _ _
  have hone : 1 ≤ (A₀:ℝ) := (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 6000)).trans hexp
  refine ⟨?_, hu, hone, hexp, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    have hdK : d ≤ K := hd.trans ((Nat.le_add_right _ _).trans adm.room)
    have h2000 : 2000 ≤ K := (show 2000 ≤ 2^32 by decide).trans adm.floor
    refine ⟨p.large, p.scale, Nat.le_add_left _ _, hdK.trans kx, ?_⟩
    calc
      _ ≤ K*K^2 := Nat.mul_le_mul h2000 (Nat.pow_le_pow_left hdK _)
      _ = K^3 := by ring
      _ ≤ K^4 := Nat.pow_le_pow_right ((show 0 < 2^32 by decide).trans_le adm.floor) (by decide)
      _ ≤ _ := hn
  · have h100 : 100*A₀ ≤ 10^6*A₀ := Nat.mul_le_mul_right _ (by decide)
    exact_mod_cast h100.trans (hAn.trans kn)
  · exact_mod_cast hAn.trans kx
  · have hθU : (10:ℝ)*2^119 ≤ U := by exact_mod_cast hU₁
    unfold theta
    rw [mul_one_div]
    apply (div_le_div_iff₀ huR (by positivity)).mpr
    simpa using hθU
  · have hpow : (1000000:ℝ)*(A₀:ℝ)^4 ≤ U := by exact_mod_cast hU₂
    rw [mul_one_div]
    apply (div_le_div_iff₀ huR (by norm_num)).mpr
    simpa [mul_comm] using hpow
  · unfold theta
    have h : ((2:ℝ)^119) ≤ (n:ℝ)+1 := by
      exact_mod_cast (hθ.trans (kn.trans (Nat.le_succ n)))
    exact one_div_le_one_div_of_le (by positivity) h

private lemma base_bounds (a u : ℕ) : 10^6*a ≤ base a u ∧ 2^119 ≤ base a u := by
  unfold base
  exact ⟨le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))⟩

lemma production_limits {n : ℕ} (hn : K₀^4 ≤ n) :
    Limits n (scale K₀ n) (dimension J₀) (invU A) (A:ℝ) := by
  have hexp : Real.exp 6000 ≤ (A:ℝ) := by
    calc
      _ ≤ (2:ℝ)^9000 := Halving.exponential.le
      _ = (A:ℝ) := (Nat.cast_pow (α := ℝ) (2:ℕ) 9000).symm
  obtain ⟨hAn, hθ⟩ := base_bounds A (invU A)
  exact limits_of_parameters (K := K₀) (J := J₀) (U := invU A) (A₀ := A)
    standard hn (le_max_left _ _) (le_max_right _ _) hexp hAn hθ

open MeasureTheory

variable {n X D U h : ℕ} {a : ℝ} {V : Speeds}

lemma Limits.n1 (p : Limits n X D U a) : 1 ≤ n := by
  have := (p.room 0 (Nat.zero_le _)).large
  omega

lemma Limits.n3 (p : Limits n X D U a) : 3 ≤ n := by
  have := (p.room 0 (Nat.zero_le _)).large
  omega

lemma fraction_mono {k l : ℕ} (h : k ≤ l) : fraction n k ≤ fraction n l :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

lemma unit_le_fraction {k : ℕ} (hk : 1 ≤ k) : 1/((n:ℝ)+1) ≤ fraction n k := by
  simpa [fraction] using (fraction_mono (n := n) hk)

lemma Limits.comparison_error (p : Limits n X D U a) {u : ℝ}
    (hu : 1/((n:ℝ)+1) ≤ u) : 1/(n:ℝ)^12 ≤ u^2/100 := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast p.n1
  calc
    _ ≤ 1/(n:ℝ)^10 := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ hn (by decide))
    _ ≤ (2*a+1)*(1/(n:ℝ)^10) :=
      le_mul_of_one_le_left (by positivity) (by linarith [p.one])
    _ ≤ u^2/1000000 := Halving.error_budget p.one p.count hu
    _ ≤ _ := by linarith only [sq_nonneg u]

lemma ordinary_width (s : State n V) (hV : Valid (n+1) V) :
    2 * (s.B.card:ℝ) / ((n:ℝ)+1) =
      2 * (1 - (1/((n:ℝ)+1) + fraction n s.deficit)) := by
  have he : (s.deficit:ℝ) + (s.B.card:ℝ) = n := by exact_mod_cast deficit_card s hV
  unfold fraction
  field_simp
  linarith

/-- Without a successful class, the initial deficit lies strictly below the
prescribed fraction. The extraction test needs no short-relation hypothesis. -/
lemma initial_or_small (p : Limits n X D U a) (extract : ExtractionGoal)
    (hV : Valid (n+1) V) (s : State n V) (hcost : s.cost ≤ 2^h)
    (hmask : s.aux.m = 0) (hformal : s.formal ≤ (1/(U:ℝ))^2/8) :
    Found n V h ∨ fraction n s.deficit < 1/(U:ℝ) := by
  by_cases hsmall : fraction n s.deficit < 1/(U:ℝ)
  · exact Or.inr hsmall
  let u₀ : ℝ := 1/(U:ℝ)
  have hu : 0 < u₀ := by have := p.upos; positivity
  have hz : u₀/2 + s.aux.width ≤ theta := by
    rw [empty_width _ hmask]
    linarith [p.thetaU]
  have htotal : 2 * (s.B.card:ℝ) / ((n:ℝ)+1) + s.aux.width ≤ 2 * (1-u₀/2) := by
    rw [ordinary_width s hV, empty_width _ hmask]
    have hlarge : u₀ ≤ fraction n s.deficit := le_of_not_gt hsmall
    linarith [show 0 ≤ 1/((n:ℝ)+1) by positivity]
  rcases extract s (u₀/2) p.n3 hV hcost (by positivity) hz htotal with h | h
  · exact Or.inl h
  · exact False.elim (by linarith only [h, hformal, pow_pos hu 2])

lemma zero_found (p : Limits n X D U a) (extract : ExtractionGoal) (close : CloseGoal)
    (hV : Valid (n+1) V) (hw : WeakCover (n+1) V) (s : State n V)
    (hd : s.d ≤ D) (hc : s.cost ≤ 2^h) (hf : s.clean X h)
    (hm : s.aux.m = 0) (hz : s.deficit = 0) : Found n V h := by
  let z : ℝ := 1/((n:ℝ)+1)
  have hpz : 0 < z := by dsimp [z]; positivity
  have hwidth := empty_width _ hm
  have hθ : z + s.aux.width ≤ theta := by simpa [hwidth, z] using p.zeroTheta
  have htotal : 2 * (s.B.card:ℝ) / ((n:ℝ)+1) + s.aux.width ≤ 2*(1-z) := by
    rw [ordinary_width s hV, hwidth, hz]
    simp [fraction, z]
  rcases extract s z p.n3 hV hc hpz.le hθ htotal with h | h
  · exact h
  · have he := (abs_sub_le_iff.mp (close s (p.room _ hd) hc hf)).2
    rw [actual_zero s hw hz, sub_zero] at he
    have herror := p.comparison_error (u := z) le_rfl
    linarith only [h, he, herror, pow_pos hpz 2]

lemma three_found (p : Limits n X D U a) (extract : ExtractionGoal) (close : CloseGoal)
    (hV : Valid (n+1) V) (s : State n V) {k : ℕ}
    (hd : s.d ≤ D) (hc : s.cost ≤ 2^h) (hf : s.clean X h)
    (hk : 1 ≤ k) (hu : fraction n k ≤ 1/(U:ℝ)) (hmiss : k < 2*s.deficit)
    (hw : s.aux.width ≤ 6*fraction n k/1000)
    (hlow : s.actual < (fraction n k)^2/1000) : Found n V h := by
  let u := fraction n k
  let z := (1/2-3/1000 : ℝ)*u
  have hunit : 1/((n:ℝ)+1) ≤ u := unit_le_fraction hk
  have hpu : 0 < u := (by positivity : 0 < 1/((n:ℝ)+1)).trans_le hunit
  have hz : 0 ≤ z := by dsimp [z]; linarith only [hpu]
  have htheta : z + s.aux.width ≤ theta := by
    dsimp [z]
    linarith only [hw, hu, p.thetaU, hpu]
  have htotal : 2 * (s.B.card:ℝ) / ((n:ℝ)+1) + s.aux.width ≤ 2*(1-z) := by
    have hk' : (k:ℝ) ≤ 2*(s.deficit:ℝ) := by exact_mod_cast hmiss.le
    have hfrac : u ≤ 2*fraction n s.deficit := by
      unfold u fraction
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hk' (by positivity)
    rw [ordinary_width s hV]
    dsimp [z]
    change s.aux.width ≤ 6*u/1000 at hw
    linarith only [hw, hfrac, show 0 ≤ 1/((n:ℝ)+1) by positivity]
  rcases extract s z p.n3 hV hc hz htheta htotal with h | h
  · exact h
  · have he := (abs_sub_le_iff.mp (close s (p.room _ hd) hc hf)).2
    have herror := p.comparison_error hunit
    dsimp [z] at h
    linarith only [h, he, herror, hlow, pow_pos hpu 2]

end Height.Work12
