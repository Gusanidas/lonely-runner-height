module

public import Supply

@[expose] public section

/-! The full three-speed test theorem, with the constants from
effective_height.md. The conclusion is uniform in all real times.
The integer p need not be prime. -/
namespace LonelyRunner.FirstFailure.ThreeSpeed
open Finset

noncomputable section
def ratioBase (δ : ℝ) := ⌊4/δ⌋₊ + 1
def levels (δ : ℝ) := ⌈4800000/δ⌉₊
def coeff (δ : ℝ) := ratioBase δ ^ (levels δ - 1)
def digits (δ : ℝ) := 2 + Nat.clog 2 ⌈66 * (coeff δ:ℝ) / δ⌉₊
def budgetConstant (δ : ℝ) : ℝ :=
  ((digits δ:ℝ)+1)*120000*coeff δ*(levels δ:ℝ)^2 / δ + 4/δ

variable {δ N t : ℝ} {l r p A D J : ℕ}

private lemma slot_cost (hd : 0 < δ) (hl : 0 < l) (hp : 0 < p)
    (ha : 0 < A) (dense : δ*p ≤ (l:ℝ)) :
    l*(64*A*p+1) ≤ (2*l)^(2 + Nat.clog 2 ⌈66*(A:ℝ)/δ⌉₊) := by
  let k := Nat.clog 2 ⌈66*(A:ℝ)/δ⌉₊
  have mul : 66*A*p ≤ 2^k*l := by
    have h : 66*(A:ℝ)/δ ≤ (↑(2^k:ℕ):ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_pow_clog (by decide : 1 < 2) _))
    have bound := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp h) (Nat.cast_nonneg p)
    have step := mul_le_mul_of_nonneg_left dense (Nat.cast_nonneg (2^k:ℕ) (α := ℝ))
    have hh : 66*(A:ℝ)*p ≤ (↑(2^k:ℕ):ℝ)*l := by linarith
    exact_mod_cast hh
  have ap := Nat.mul_pos ha hp
  have small : 64*A*p+1 ≤ 66*A*p := by nlinarith only [ap]
  rw [pow_add]
  calc
    _ ≤ l * (2^k * l) := Nat.mul_le_mul_left _ (small.trans mul)
    _ = l^2 * 2^k := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2)
      (Nat.pow_le_pow_left (by omega) k)

/-- Absorb the square budget and the rounding of the number of samples. -/
private lemma cost (hd : 0 < δ) (hl : 0 < l) (hp : 0 < p)
    (dense : δ*p ≤ (l:ℝ)) (β : ℝ) (hb : 0 ≤ β) :
    (↑(⌈β * ((l:ℝ)^3/p * Real.log (2*l))⌉₊ + l^2:ℕ):ℝ) ≤
      (β+4/δ) * ((l:ℝ)^3/p * Real.log (2*l)) := by
  have h : (1:ℝ) ≤ l := by exact_mod_cast hl
  have log : 1/2 ≤ Real.log (2*(l:ℝ)) := by
    have a := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    exact le_trans (by norm_num at a; linarith : (1:ℝ)/2 ≤ Real.log 2)
      (Real.log_le_log (by norm_num) (by linarith))
  have ht : 1 + (l:ℝ)^2 ≤ 4/δ * ((l:ℝ)^3/p * Real.log (2*l)) := by
    have t : 1 + (l:ℝ)^2 ≤ 2 * (l:ℝ)^2 := by nlinarith
    refine t.trans ?_
    field_simp
    nlinarith only [dense, mul_le_mul_of_nonneg_left log (Nat.cast_nonneg l)]
  have hlog : 0 ≤ Real.log (2*(l:ℝ)) := by linarith
  have step := Nat.ceil_lt_add_one (show 0 ≤ β * ((l:ℝ)^3/p * Real.log (2*l)) by positivity)
  rw [Nat.cast_add, Nat.cast_pow, add_mul]
  linarith only [ht, step]

/-- Under 2p < N a single speed has at most one nearby lift. -/
lemma distinct_slots {v : Fin l → ℕ} {f : Fin r → Fin l} {m : Fin r → ℤ}
    (hv : ∀ i, 0 < v i) (hn : 2*(p:ℝ) < N)
    (distinct : Function.Injective (fun i => (m i:ℚ) / v (f i)))
    (near : ∀ i, |(v (f i):ℝ)*t - m i| ≤ (p:ℝ)/N) : Centers v N t p f m := by
  have hN : 0 < N := by linarith [Nat.cast_nonneg (α := ℝ) p]
  have small := (div_lt_iff₀ hN).mpr (show (p:ℝ) < 1/2*N by linarith)
  refine ⟨?_, ?_, ?_⟩
  · intro i j eq
    have a := abs_le.mp (near i)
    rw [eq] at a
    have b := abs_le.mp (near j)
    have high : (m i:ℝ) < m j + 1 := by linarith
    have low : (m j:ℝ) < m i + 1 := by linarith
    have high' : m i < m j + 1 := by exact_mod_cast high
    have low' : m j < m i + 1 := by exact_mod_cast low
    apply distinct
    simp only [eq, show m i = m j by omega]
  · intro i j eq
    apply distinct
    have a := hv (f i)
    have b := hv (f j)
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    rw [mul_comm (m j:ℚ)]
    exact_mod_cast eq.symm
  · intro i
    rw [abs_mul, abs_of_pos hN, mul_comm]
    exact (le_div_iff₀ hN).mp (near i)

/-- No family of ceil(δp) different rational centers can occur when all
tests pass. Each positive test is the absolute value of a bounded signed
sum of three (possibly repeated) input speeds. -/
theorem three_speed_tests (hd : 0 < δ) (hd' : δ < 1)
    (hp : ⌈12/δ⌉₊ ≤ p) (hn : 2*(p:ℝ) < N)
    (v : Fin l → ℕ) (hv : ∀ i, 0 < v i) (inj : Function.Injective v)
    (dense : δ*p ≤ (l:ℝ)) :
    ∃ S : Finset ℕ,
      (S.card:ℝ) ≤ budgetConstant δ * ((l:ℝ)^3/p * Real.log (2*l)) ∧
      (∀ x ∈ S, Supported v (coeff δ) x) ∧
      ∀ t, Pass S N t → ∀ (f : Fin ⌈δ*p⌉₊ → Fin l) (m : Fin ⌈δ*p⌉₊ → ℤ),
        Function.Injective (fun i => (m i:ℚ) / v (f i)) →
        ¬ ∀ i, |(v (f i):ℝ)*t - m i| ≤ (p:ℝ)/N := by
  let r := ⌈δ*p⌉₊
  let q := ratioBase δ
  let J := levels δ
  let A := coeff δ
  let D := digits δ
  have big : 12 ≤ δ*(p:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp (Nat.ceil_le.mp hp)
  have dr : δ*(p:ℝ) ≤ (r:ℝ) := Nat.le_ceil _
  have rp : r ≤ p := Nat.ceil_le.mpr (mul_le_of_le_one_left (by positivity) hd'.le)
  have hr : 12 ≤ r := by exact_mod_cast big.trans dr
  have hl : 0 < l := by have := Nat.ceil_le.mpr dense; unfold r at hr; omega
  have pp : 0 < p := by omega
  have pn : (1:ℝ) ≤ p := by exact_mod_cast pp
  have hN : 1 ≤ N := by linarith
  have qb : 4 < (q:ℝ)*δ := (div_lt_iff₀ hd).mp (by
    simpa only [q, ratioBase, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (4/δ))
  have hq : 1 < q := by
    by_contra! h
    have : (q:ℝ) ≤ 1 := by exact_mod_cast h
    nlinarith
  have gap : 4*p < q*r := by
    have h : 4*(p:ℝ) < q*(r:ℝ) := by
      linarith only [mul_lt_mul_of_pos_right qb (by positivity : 0 < (p:ℝ)),
        mul_le_mul_of_nonneg_left dr (Nat.cast_nonneg q)]
    exact_mod_cast h
  have jb : 4800000 ≤ (J:ℝ)*δ := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  have enough : 4800000*p ≤ J*r := by
    have h : 4800000*(p:ℝ) ≤ J*(r:ℝ) := by
      linarith only [mul_le_mul_of_nonneg_right jb (Nat.cast_nonneg p),
        mul_le_mul_of_nonneg_left dr (Nat.cast_nonneg J)]
    exact_mod_cast h
  have ha : 0 < A := pow_pos (by omega : 0 < q) _
  have hj : 0 < J := Nat.ceil_pos.mpr (by positivity : 0 < 4800000/δ)
  let β := ((D:ℝ)+1)*120000*A*(J:ℝ)^2 / δ
  let B := ⌈β * ((l:ℝ)^3/p * Real.log (2*l))⌉₊
  have samples : ((D:ℝ)+1) * p * Real.log (2*l) /
      (δ * p^2 / (120000 * A * J^2 * (l:ℝ)^3)) ≤ (B:ℝ) := by
    refine le_trans (le_of_eq ?_) (Nat.le_ceil (β * ((l:ℝ)^3/p * Real.log (2*l))))
    unfold β
    field_simp
  obtain ⟨S,small,form,ok⟩ := tests_of_parameters hv inj hN hl pp hr rp hq gap enough
    (le_refl A) hd dr (slot_cost hd hl pp ha dense) samples
  exact ⟨S, (Nat.cast_le.mpr small).trans (cost hd hl pp dense β (by unfold β; positivity)),
    form, fun t pass f m diff near => ok t pass f m (distinct_slots hv hn diff near)⟩

#print axioms three_speed_tests
end
end LonelyRunner.FirstFailure.ThreeSpeed
