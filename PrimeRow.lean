module

public import ThreeSpeedTheorem
public import Mathlib.Data.Int.ModEq

@[expose] public section

/-! Apply the three-speed theorem to the actual translates t + z/D.
Speeds in one row satisfy p v_i = D c_i with c_i a unit modulo p.
The proof works for composite p as well. -/
namespace LonelyRunner.FirstFailure.ThreeSpeed
open Finset

private lemma same_residue {p D u v c d z w : ℕ} {a b : ℤ}
    (hD : 0 < D) (hu : 0 < u) (hv : 0 < v)
    (hc : u = D*c) (hd : v = D*d) (cp : p.Coprime c) (dp : p.Coprime d)
    (eq : ((p:ℤ)*a - c*z : ℤ)/(u:ℚ) = ((p:ℤ)*b - d*w : ℤ)/(v:ℚ)) :
    z % p = w % p := by
  have cross := (div_eq_div_iff (by positivity : (u:ℚ) ≠ 0)
    (by positivity : (v:ℚ) ≠ 0)).mp eq
  have intEq : ((p:ℤ)*a - c*z)*v = ((p:ℤ)*b - d*w)*u := by exact_mod_cast cross
  rw [hc,hd] at intEq
  push_cast at intEq
  have reduced : ((p:ℤ)*a - c*z)*d = ((p:ℤ)*b - d*w)*c := by
    apply mul_left_cancel₀ (by positivity : (D:ℤ) ≠ 0)
    linear_combination intEq
  have h : c*d*z ≡ c*d*w [MOD p] := by
    apply Int.natCast_modEq_iff.mp
    rw [Int.modEq_iff_dvd]
    push_cast
    refine ⟨b*c - a*d, ?_⟩
    linear_combination reduced
  exact Nat.ModEq.cancel_left_of_coprime (cp.mul_right dp) h

variable {p l D : ℕ} {N δ : ℝ}

open scoped Classical in
noncomputable def blocked (v : Fin l → ℕ) (N t : ℝ) (D p : ℕ) : Finset (Fin p) :=
  univ.filter fun r => ∃ (z : ℕ) (i : Fin l) (b : ℤ),
    z % p = r.val ∧ |(v i:ℝ)*(t + z/(D:ℝ)) - b| ≤ 1/N

/-- Even if each residue is witnessed by a different speed, fewer than
δp residues can block a passing time. z ranges over all natural lifts. -/
theorem prime_row_tests (hd : 0 < δ) (hd' : δ < 1)
    (hp : ⌈12/δ⌉₊ ≤ p) (hn : 2*(p:ℝ) < N) (hD : 0 < D)
    (v c : Fin l → ℕ) (hv : ∀ i, 0 < v i) (inj : Function.Injective v)
    (row : ∀ i, p*v i = D*c i) (units : ∀ i, p.Coprime (c i))
    (dense : δ*p ≤ (l:ℝ)) :
    ∃ S : Finset ℕ,
      (S.card:ℝ) ≤ budgetConstant δ * ((l:ℝ)^3/p * Real.log (2*l)) ∧
      (∀ x ∈ S, Supported (fun i => p*v i) (coeff δ) x) ∧
      ∀ t, Pass S N t → ((blocked v N t D p).card:ℝ) < δ*p := by
  classical
  have pp : 0 < p := lt_of_lt_of_le (Nat.ceil_pos.mpr (by positivity)) hp
  let u (i : Fin l) := p*v i
  have hu (i) : 0 < u i := Nat.mul_pos pp (hv _)
  have uniq : Function.Injective u := fun _ _ h => inj (Nat.eq_of_mul_eq_mul_left pp h)
  obtain ⟨S, bound, form, ok⟩ := three_speed_tests hd hd' hp hn u hu uniq dense
  refine ⟨S,bound,form,?_⟩
  intro t pass
  let B := blocked v N t D p
  let r := ⌈δ*p⌉₊
  by_contra! many
  have hr : r ≤ B.card := Nat.ceil_le.mpr many
  let pick (j : Fin r) := B.orderEmbOfFin rfl (j.castLE hr)
  have pickinj : Function.Injective pick := by
    intro i j h
    have eq : i.castLE hr = j.castLE hr := (B.orderEmbOfFin rfl).injective h
    exact Fin.ext (congrArg (fun x : Fin B.card => x.val) eq)
  have cover (j : Fin r) : ∃ (z : ℕ) (i : Fin l) (b : ℤ),
      z % p = (pick j).val ∧ |(v i:ℝ)*(t + z/(D:ℝ)) - b| ≤ 1/N := by
    have mem : pick j ∈ B := orderEmbOfFin_mem ..
    exact (mem_filter.mp mem).2
  choose z f b hres near using cover
  let m (j : Fin r) : ℤ := (p:ℤ)*b j - (c (f j):ℤ)*z j
  apply ok t pass f m
  · intro i j eq
    have hz := same_residue (z := z i) (w := z j) (a := b i) (b := b j) hD
      (hu (f i)) (hu (f j)) (row _) (row _) (units _) (units _) eq
    exact pickinj (Fin.ext (by rw [← hres, ← hres, hz]))
  · intro i
    have iden : (u (f i):ℝ)*t - m i = (p:ℝ)*((v (f i):ℝ)*(t + z i/(D:ℝ)) - b i) := by
      have eq : (p:ℝ)*v (f i) = (D:ℝ)*c (f i) := by exact_mod_cast row (f i)
      unfold u m
      push_cast
      field_simp
      linear_combination -(z i:ℝ) * eq
    rw [iden, abs_mul, abs_of_pos (by positivity : 0 < (p:ℝ))]
    exact (mul_le_mul_of_nonneg_left (near i) (Nat.cast_nonneg p)).trans (by rw [mul_one_div])

#print axioms prime_row_tests
end LonelyRunner.FirstFailure.ThreeSpeed
