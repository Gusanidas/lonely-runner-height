module

public import Height.Task1.Block
public import Height.Task1.Gcd

@[expose] public section

namespace Height.Work1
open Real Finset
noncomputable section

private lemma cutoff_log {s σ : ℝ} (hs : 1 ≤ s) (sig : 0 < σ) (sig' : σ < 1) :
    log (2*s/σ)*√σ ≤ 5*log (2*s) := by
  have sp : 0 < s := by linarith
  have h := log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ 2*s by linarith)
  have l : 1/2 ≤ log (2*s) := log_half.trans h
  have sq := sqrt_pos.mpr sig
  have a := log_le_sub_one_of_pos (inv_pos.mpr sq)
  rw [log_inv,log_sqrt sig.le] at a
  have t := mul_le_mul_of_nonneg_right a sq.le
  rw [sub_mul,inv_mul_cancel₀ sq.ne'] at t
  have b : √σ ≤ 1 := by rw [sqrt_le_left (by norm_num)]; simpa using sig'.le
  rw [log_div (by positivity) sig.ne']
  nlinarith only [t,l,sq,mul_le_mul_of_nonneg_left b (show 0 ≤ log (2*s) by linarith)]

private lemma block_arithmetic {n r b s σ l : ℝ}
    (hs : 1 ≤ s) (sig : 0 < σ) (sig' : σ < 1) (hl : 1/2 ≤ l)
    (hr : 1 ≤ r) (hb : b ≤ 4*r/σ+1)
    (limit : r*l ≤ log (2*s/σ))
    (total : n ≤ (r+b)*(1+5*r*√s)) :
    n*l ≤ 10000/σ^2 * √s * log (2*s)^2 := by
  have sp : 0 < s := by linarith
  have rp : 0 < r := by linarith
  have lp : 0 < l := by linarith
  have ll := (mul_le_mul_of_nonneg_right limit (sqrt_nonneg σ)).trans
    (cutoff_log hs sig sig')
  have ll2 := pow_le_pow_left₀ (by positivity) ll 2
  rw [mul_pow, sq_sqrt sig.le] at ll2
  have key : r^2*l*σ ≤ 50*log (2*s)^2 := by
    nlinarith only [ll2,mul_le_mul_of_nonneg_left hl
      (show 0 ≤ r^2*l*σ by positivity)]
  have l1 : 1 ≤ √s := one_le_sqrt.mpr hs
  have w : r+b ≤ 6*r/σ := by
    have h : r ≤ r/σ := (le_div_iff₀ sig).mpr (by nlinarith)
    simp only [div_eq_mul_inv] at hb h ⊢
    linarith
  have g : 1 + 5*r*√s ≤ 6*r*√s := by nlinarith
  have nle := total.trans (mul_le_mul w g (by positivity) (by positivity))
  calc
    _ ≤ (6*r/σ*(6*r*√s))*l := mul_le_mul_of_nonneg_right nle lp.le
    _ = 36*(r^2*l*σ)*√s/σ^2 := by field_simp; ring
    _ ≤ 36*(50*log (2*s)^2)*√s/σ^2 := by gcongr
    _ = 1800/σ^2*√s*log (2*s)^2 := by ring
    _ ≤ _ := by gcongr; norm_num

/-- A block of r + ceil(4r/σ) levels forces a jump in the square root
of the moving count. Here r counts the possible short powers of p. -/
theorem prime_powers {σ : ℝ} (sig : 0 < σ) (sig' : σ < 1) : PrimePowerBound σ := by
  intro N V S H prim p hp
  let g := divisor S
  let n := g.factorization p
  let s : ℝ := missing V S
  let B := 2*s/σ
  let r := Nat.log p ⌊B⌋₊
  let b := ⌈4*(r:ℝ)/σ⌉₊
  obtain ⟨pr,dv,gn⟩ := Nat.mem_primeFactors.mp hp
  have hs : 1 ≤ s := by unfold s; exact_mod_cast H.deficit
  have sp : 0 < s := by linarith
  have pp := pr.pos
  have pe := prime_le H prim sig pr dv
  have ple : p ≤ ⌊B⌋₊ := Nat.le_floor (pe.trans (div_le_div_of_nonneg_right
    (show s ≤ 2*s by linarith) sig.le))
  have bn := (lt_of_lt_of_le pp ple).ne'
  have hr : 1 ≤ r := (Nat.le_log_iff_pow_le pr.one_lt bn).mpr (by rwa [pow_one])
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hb : (r:ℝ) < b*(σ/2) := by
    have h := (div_le_iff₀ sig).mp (Nat.le_ceil (4*(r:ℝ)/σ))
    unfold b
    linarith
  have cut : B < (p:ℝ)^(r+1) := by
    have eq : B < (↑(p^(r+1) : ℕ):ℝ) :=
      (Nat.lt_floor_add_one B).trans_le (by
        exact_mod_cast (Nat.lt_pow_succ_log_self pr.one_lt ⌊B⌋₊))
    rwa [Nat.cast_pow] at eq
  have limit : (r:ℝ)*log p ≤ log B := by
    rw [← log_pow]
    apply log_le_log (by positivity)
    rw [← Nat.cast_pow]
    exact (Nat.cast_le.mpr (Nat.pow_log_le_self p bn)).trans (Nat.floor_le (by unfold B; positivity))
  have nd : p^n ∣ divisor S := (pr.pow_dvd_iff_le_factorization gn).mpr le_rfl
  have sz : ((moving V (p^n)).card:ℝ) ≤ s :=
    Nat.cast_le.mpr (card_le_card (moving_subset nd))
  have cnt := count_levels (V := V) (p := p) (n := n) (r := r)
    (show 0 < r+b by omega) (fun a e he eq =>
      block_jump H sig prim pr hr cut hb eq ((pow_dvd_pow p he).trans nd))
  rw [Nat.cast_add] at cnt
  exact block_arithmetic hs sig sig' (log_half.trans (log_le_log (by norm_num)
      (show (2:ℝ) ≤ p by exact_mod_cast pr.two_le))) hr'
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*(r:ℝ)/σ)).le limit (cnt.trans (by gcongr))

theorem gcd_goal {σ : ℚ} (hσ : 0 < σ) (hσ' : σ < 1) : GcdGoal σ (cg σ) :=
  gcd_of_prime_powers hσ hσ' (prime_powers (by exact_mod_cast hσ) (by exact_mod_cast hσ'))

end
end Height.Work1
