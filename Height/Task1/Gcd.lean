module

public import Height.Task1.Large
public import Height.Task1.Normalize

@[expose] public section

namespace Height.Work1
open Real Finset
noncomputable section
open scoped Classical

/-- The individual prime-power estimate (pp). -/
def PrimePowerBound (σ : ℝ) : Prop :=
  ∀ N V S, GrowthInput σ N V S → divisor V = 1 →
    ∀ p ∈ (divisor S).primeFactors,
      ((divisor S).factorization p:ℝ) * log p ≤
        10000/σ^2 * √(missing V S:ℝ) * log (2*(missing V S:ℝ))^2

lemma log_upper {s : ℕ} (hs : 1 ≤ s) : log (2*(s:ℝ)) ≤ s := by
  have hp : 0 < (s:ℝ) := by positivity
  rw [log_mul (by norm_num) hp.ne']
  linarith [log_le_sub_one_of_pos hp,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

lemma phi_positive {s : ℕ} (hs : 1 ≤ s) : 0 < phi s := by
  have h : (1:ℝ) ≤ s := by exact_mod_cast hs
  have := log_pos (by linarith : 1 < 2*(s:ℝ))
  unfold phi
  positivity

private lemma small_case {s n : ℕ} (hs : 1 ≤ s) (hn : s ≤ n)
    {u σ : ℝ} (hu : 0 ≤ u) (hp : 0 < σ) :
    s/σ * (u * √(s:ℝ) * log (2*(s:ℝ))^2) ≤ (u*(n:ℝ)^2/σ)*phi s := by
  have h : (1:ℝ) ≤ s := by exact_mod_cast hs
  have sp : (0:ℝ) < s := by linarith
  have lp := log_pos (by linarith : 1 < 2*(s:ℝ))
  have hy : 1 ≤ root6 s := by
    unfold root6
    exact Real.one_le_rpow h (by norm_num)
  have hz : 0 ≤ logRoot s := by unfold logRoot; positivity
  have h2 : logRoot s ^ 2 ≤ (s:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) sp.le
    rw [← pow_mul, mul_comm 2 3, pow_mul, logRoot_pow hs]
    exact (pow_le_pow_left₀ lp.le (log_upper hs) 2).trans
      (pow_le_pow_right₀ h (by decide : 2 ≤ 3))
  have l : log (2*(s:ℝ)) ≤ s*logRoot s := by
    rw [← logRoot_pow hs, pow_succ]
    gcongr
  have key : s*log (2*(s:ℝ)) ≤ (n:ℝ)^2 * root6 s * logRoot s := by
    calc
      _ ≤ s*((s:ℝ)*logRoot s) := by gcongr
      _ = (s:ℝ)^2 * logRoot s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ sp.le (Nat.cast_le.mpr hn) 2).trans
          (le_mul_of_one_le_right (by positivity) hy)) hz
  rw [phi_eq hs]
  convert mul_le_mul_of_nonneg_right key
    (show 0 ≤ u * √(s:ℝ) * log (2*(s:ℝ)) / σ by positivity) using 1 <;> ring

private lemma first_range {s : ℕ} (hs : 1 ≤ s)
    {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime) (low : ∀ p ∈ P, (p:ℝ) ≤ root6 s)
    {u : ℝ} (hu : 0 ≤ u) :
    (P.card:ℝ) * (u * √(s:ℝ) * log (2*(s:ℝ))^2) ≤ 120*u*phi s := by
  rcases P.eq_empty_or_nonempty with h | ⟨p,hp⟩
  · rw [h,card_empty,Nat.cast_zero,zero_mul]
    have := phi_positive hs
    positivity
  have py : (2:ℝ) ≤ root6 s := (show (2:ℝ) ≤ p by exact_mod_cast (pr p hp).two_le).trans (low p hp)
  have hy : 1 < root6 s := by linarith
  have sl : 2 ≤ (s:ℝ) := py.trans (by
    have h := pow_le_pow_right₀ hy.le (by decide : 1 ≤ 6)
    rwa [pow_one,root6_pow] at h)
  have sp : 0 < (s:ℝ) := by linarith
  have lp := log_pos (by linarith : 1 < 2*(s:ℝ))
  have zl : 1 ≤ logRoot s := Real.one_le_rpow (log_two_mul (by linarith)) (by norm_num)
  have ll : log (2*(s:ℝ)) ≤ 12*log (root6 s) := by
    have l := log_pow (root6 s) 6
    rw [root6_pow] at l
    norm_num at l
    rw [log_mul (by norm_num) sp.ne']
    linarith [log_le_log (by norm_num) sl]
  have cnt := (le_div_iff₀ (log_pos hy)).mp (count_small_primes hy pr low)
  have key : (P.card:ℝ)*log (2*(s:ℝ)) ≤ 120*root6 s*logRoot s := by
    nlinarith only [cnt,mul_le_mul_of_nonneg_left ll (Nat.cast_nonneg (α := ℝ) P.card),
      mul_le_mul_of_nonneg_left zl (show 0 ≤ root6 s by linarith)]
  rw [phi_eq hs]
  linarith only [mul_le_mul_of_nonneg_right key
    (show 0 ≤ u * √(s:ℝ) * log (2*(s:ℝ)) by positivity)]

lemma log_part {g : ℕ} {P : Finset ℕ} (hp : P ⊆ g.primeFactors) :
    log (part g P) = ∑ p ∈ P, (g.factorization p:ℝ) * log p := by
  unfold part
  rw [Nat.cast_prod, log_prod]
  · simp only [Nat.cast_pow,log_pow]
  · intro p h
    have := (Nat.prime_of_mem_primeFactors (hp h)).pos
    positivity

theorem gcd_of_prime_powers {σ : ℚ} (hσ : 0 < σ) (hσ' : σ < 1)
    (pp : PrimePowerBound σ) : GcdGoal σ (cg σ) := by
  intro N V₀ S₀ H₀
  obtain ⟨V,S,H,prim,miss,ratio⟩ := normalize_input H₀
  rw [ratio,← miss,cg_cast]
  let s := missing V S
  let g := divisor S
  have gp : 0 < g := divisor_pos (fun v hv => H.valid.1 _ (H.subset hv)) H.nonempty
  have sig : (0:ℝ) < σ := by exact_mod_cast hσ
  have ph := phi_positive H.deficit
  have pr (p) (hp : p ∈ g.primeFactors) := Nat.prime_of_mem_primeFactors hp
  have bound (P : Finset ℕ) (hP : P ⊆ g.primeFactors) :
      ∑ p ∈ P, (g.factorization p:ℝ)*log p ≤
        (P.card:ℝ) * (10000/(σ:ℝ)^2 * √(s:ℝ) * log (2*(s:ℝ))^2) := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun p hp => pp N V S H prim p (hP hp)
  by_cases on : onset σ ≤ s
  · let P := g.primeFactors.filter fun p : ℕ => (p:ℝ) ≤ root6 s
    let Q := g.primeFactors.filter fun p : ℕ => ¬(p:ℝ) ≤ root6 s
    have sp : P ⊆ g.primeFactors := filter_subset _ _
    have sq : Q ⊆ g.primeFactors := filter_subset _ _
    have low := (bound P sp).trans (first_range H.deficit
      (fun p hp => pr p (sp hp)) (fun p hp => (mem_filter.mp hp).2) (by positivity))
    have high := large_primes hσ hσ' H prim
      (Nat.pos_of_dvd_of_pos (part_dvd gp sq) gp) (part_dvd gp sq) on (by
        rw [part_primes gp sq]
        exact fun _ hp => (lt_of_not_ge (mem_filter.mp hp).2).le)
    rw [log_part sq] at high
    have eq : log g = (∑ p ∈ P, (g.factorization p:ℝ)*log p) +
        ∑ p ∈ Q, (g.factorization p:ℝ)*log p := by
      rw [log_factorization]
      exact (sum_filter_add_sum_filter_not ..).symm
    rw [add_mul,add_mul]
    exact le_trans (eq.le.trans (add_le_add low high)) (le_add_of_nonneg_right (by positivity))
  · have sub : g.primeFactors ⊆ Icc 1 ⌊(s:ℝ)/σ⌋₊ := by
      intro p hp
      exact mem_Icc.mpr ⟨(pr p hp).pos, Nat.le_floor (prime_le H prim sig (pr p hp)
        (Nat.mem_primeFactors.mp hp).2.1)⟩
    have sz : (g.primeFactors.card:ℝ) ≤ (s:ℝ)/σ := by
      have h := card_le_card sub
      simp at h
      exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))
    have h := (bound _ (Subset.refl _)).trans
      (mul_le_mul_of_nonneg_right sz (by positivity))
    rw [← log_factorization] at h
    rw [add_mul]
    exact (h.trans (small_case H.deficit (not_le.mp on).le (by positivity) sig)).trans
      (le_add_of_nonneg_left (by positivity))

end
end Height.Work1
