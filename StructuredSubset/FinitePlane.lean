module

public import Mathlib

@[expose] public section

/-!
# A polynomial estimate on a finite plane

Formalizes the finite estimate of `structured_subset/wronskian.md`:
for `k < p` pairwise nonparallel nonzero linear forms on `𝔽_p²`, forbidding
`|E i|` values of form `i`, at least `(l+2).choose 2` points avoid every
forbidden value whenever `max |E i| + l < p` and `∑ |E i| + k + 2 l < 2 p`.
-/

namespace StructuredSubset

open Finset

/-- The points of the plane avoiding all forbidden values. -/
def avoiding {p k : ℕ} (a b : Fin k → ZMod p) (E : Fin k → Finset (ZMod p))
    [NeZero p] : Finset (ZMod p × ZMod p) :=
  univ.filter fun z => ∀ i, a i * z.1 + b i * z.2 ∉ E i

namespace FinitePlane

section Univariate

open Polynomial

/-! ### One-variable lemmas -/

section OneVar

variable {F : Type*} [Field F]

/-- `X * u'` has `n`-th coefficient `n * uₙ`. -/
lemma coeff_X_mul_derivative (u : F[X]) (n : ℕ) :
    (X * derivative u).coeff n = n * u.coeff n := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

lemma natDegree_X_mul_derivative_le (u : F[X]) :
    (X * derivative u).natDegree ≤ u.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_X_mul_derivative, coeff_eq_zero_of_natDegree_lt hN, mul_zero]

/-- The Wronskian of two nonzero polynomials whose degrees differ in `F` is nonzero. -/
lemma wronskian_ne_zero {u v : F[X]} (hu : u ≠ 0) (hv : v ≠ 0)
    (hne : (u.natDegree : F) ≠ v.natDegree) :
    derivative u * v - u * derivative v ≠ 0 := by
  intro h0
  have h1 : (X * derivative u) * v - u * (X * derivative v) = 0 := by
    linear_combination X * h0
  have h2 := congrArg (fun w => w.coeff (u.natDegree + v.natDegree)) h1
  simp only [coeff_sub, coeff_zero] at h2
  rw [coeff_mul_add_eq_of_natDegree_le (natDegree_X_mul_derivative_le u) le_rfl,
    coeff_mul_add_eq_of_natDegree_le le_rfl (natDegree_X_mul_derivative_le v),
    coeff_X_mul_derivative, coeff_X_mul_derivative] at h2
  have h3 : u.coeff u.natDegree * v.coeff v.natDegree
      * ((u.natDegree : F) - v.natDegree) = 0 := by
    linear_combination h2
  have hu' : u.coeff u.natDegree ≠ 0 := by simpa using hu
  have hv' : v.coeff v.natDegree ≠ 0 := by simpa using hv
  rcases mul_eq_zero.mp h3 with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact hu' h
    · exact hv' h
  · exact hne (sub_eq_zero.mp h)

end OneVar

/-- If the Wronskian of `g, h` vanishes and both have degree `< p`, then `g` is a
constant multiple of `h` (over `ZMod p`). -/
lemma proportional_of_wronskian_eq_zero {p : ℕ} [Fact p.Prime] {g h : (ZMod p)[X]}
    (hg : g.natDegree < p) (hh : h.natDegree < p) (h0 : h ≠ 0)
    (hW : derivative g * h - g * derivative h = 0) :
    ∃ c : ZMod p, g = C c * h := by
  set e := h.natDegree with he
  set gt : (ZMod p)[X] := C h.leadingCoeff * g - C (g.coeff e) * h with hgt
  have hlc : h.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr h0
  have hgt0 : gt = 0 := by
    by_contra hne
    have hdeg : gt.natDegree < p := by
      refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) hg
      · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) hh
    have hce : gt.coeff e = 0 := by
      simp only [hgt, coeff_sub, coeff_C_mul]
      rw [he, coeff_natDegree]; ring
    have hne' : gt.natDegree ≠ e := by
      intro heq
      have : gt.leadingCoeff = 0 := by
        rw [leadingCoeff, heq]; exact hce
      exact hne (leadingCoeff_eq_zero.mp this)
    have hcast : ((gt.natDegree : ℕ) : ZMod p) ≠ (h.natDegree : ℕ) := by
      rw [Ne, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hdeg, Nat.mod_eq_of_lt hh]
      exact hne'
    refine wronskian_ne_zero hne h0 hcast ?_
    simp only [hgt, derivative_sub, derivative_C_mul]
    linear_combination (C h.leadingCoeff) * hW
  refine ⟨g.coeff e / h.leadingCoeff, ?_⟩
  have h1 : C h.leadingCoeff * g = C (g.coeff e) * h := sub_eq_zero.mp hgt0
  have h2 : C (h.leadingCoeff)⁻¹ * (C h.leadingCoeff * g) = g := by
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hlc, C_1, one_mul]
  calc g = C (h.leadingCoeff)⁻¹ * (C h.leadingCoeff * g) := h2.symm
    _ = C (g.coeff e / h.leadingCoeff) * h := by
      rw [h1, ← mul_assoc, ← C_mul, div_eq_inv_mul]

/-- A linear polynomial not vanishing at `r` is coprime to `X - r`. -/
lemma isCoprime_X_sub_C_linear {F : Type*} [Field F] (r α β : F) (h : α * r + β ≠ 0) :
    IsCoprime (X - C r : F[X]) (C α * X + C β) := by
  refine ⟨-C (α * (α * r + β)⁻¹), C (α * r + β)⁻¹, ?_⟩
  have h1 : (C (α * r + β)⁻¹ : F[X]) * C (α * r + β) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ h, C_1]
  simp only [C_mul, C_add] at h1 ⊢
  linear_combination h1

/-- Two nonparallel linear polynomials are coprime. -/
lemma isCoprime_linear_linear {F : Type*} [Field F] (α β α' β' : F)
    (h : α * β' - α' * β ≠ 0) :
    IsCoprime (C α * X + C β : F[X]) (C α' * X + C β') := by
  refine ⟨-C (α' * (α * β' - α' * β)⁻¹), C (α * (α * β' - α' * β)⁻¹), ?_⟩
  have h1 : (C (α * β' - α' * β)⁻¹ : F[X]) * C (α * β' - α' * β) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ h, C_1]
  simp only [C_mul, C_sub] at h1 ⊢
  linear_combination h1

/-- No `p`-th power of a linear polynomial divides `q * ∏ (aᵢ X + bᵢ) ^ dᵢ`. -/
lemma not_pow_dvd {p : ℕ} {k : ℕ} (a b : Fin k → ZMod p)
    (ha : ∀ i, a i ≠ 0) (hpar : ∀ i j, i ≠ j → a i * b j - a j * b i ≠ 0)
    (dd : Fin k → ℕ) (l : ℕ) (hl : l < p) (h1 : ∀ i, dd i + l < p)
    (q : (ZMod p)[X]) (hq : q ≠ 0) (hqdeg : q.natDegree ≤ l) (r : ZMod p)
    [Fact p.Prime] :
    ¬ (X - C r) ^ p ∣ q * ∏ i, (C (a i) * X + C (b i)) ^ dd i := by
  intro hdvd
  have hXr : ((X - C r : (ZMod p)[X]) ^ p).natDegree = p := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hℓ0 : ∀ i, (C (a i) * X + C (b i) : (ZMod p)[X]) ≠ 0 := fun i h => by
    have := natDegree_linear (ha i) (b := b i)
    rw [h] at this; simp at this
  by_cases hex : ∃ i0, a i0 * r + b i0 = 0
  · obtain ⟨i0, hi0⟩ := hex
    have hcop : IsCoprime ((X - C r : (ZMod p)[X]) ^ p)
        (∏ i ∈ univ.erase i0, (C (a i) * X + C (b i)) ^ dd i) := by
      refine IsCoprime.prod_right fun i hi => ?_
      refine IsCoprime.pow (isCoprime_X_sub_C_linear r (a i) (b i) ?_)
      intro hi'
      have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
      apply hpar i i0 hne
      linear_combination (a i) * hi0 - (a i0) * hi'
    rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ i0), ← mul_assoc] at hdvd
    have h2 := hcop.dvd_of_dvd_mul_right hdvd
    have h3 := natDegree_le_of_dvd h2 (mul_ne_zero hq (pow_ne_zero _ (hℓ0 i0)))
    rw [hXr, natDegree_mul hq (pow_ne_zero _ (hℓ0 i0)), natDegree_pow,
      natDegree_linear (ha i0)] at h3
    have := h1 i0
    omega
  · have hcop : IsCoprime ((X - C r : (ZMod p)[X]) ^ p)
        (∏ i, (C (a i) * X + C (b i)) ^ dd i) := by
      refine IsCoprime.prod_right fun i _ => ?_
      exact IsCoprime.pow (isCoprime_X_sub_C_linear r (a i) (b i) fun h => hex ⟨i, h⟩)
    have h2 := hcop.dvd_of_dvd_mul_right hdvd
    have h3 := natDegree_le_of_dvd h2 hq
    rw [hXr] at h3
    omega

/-- **One-variable core.** A nonzero polynomial `f = q * ∏ (aᵢ X + bᵢ) ^ dᵢ` with
`deg q ≤ j ≤ l` cannot have all its coefficients in the window `D - p < n < p`
(`D = j + ∑ dᵢ`) equal to zero, under the numerical hypotheses of the estimate. -/
theorem core_sharp {p : ℕ} [Fact p.Prime] {k : ℕ} (a b : Fin k → ZMod p)
    (ha : ∀ i, a i ≠ 0) (hpar : ∀ i j, i ≠ j → a i * b j - a j * b i ≠ 0)
    (dd : Fin k → ℕ) (l j : ℕ) (hjl : j ≤ l) (h1 : ∀ i, dd i + l < p)
    (hsmall : ∑ i, dd i + 2 * l < 2 * p)
    (h2 : ∑ i, dd i + k + 2 * l ≤ 2 * p + 1)
    (q : (ZMod p)[X]) (hq : q ≠ 0) (hqdeg : q.natDegree ≤ j)
    (hcoef : ∀ n, n < p → j + ∑ i, dd i < n + p →
      (q * ∏ i, (C (a i) * X + C (b i)) ^ dd i).coeff n = 0) : False := by
  set ℓ : Fin k → (ZMod p)[X] := fun i => C (a i) * X + C (b i) with hℓ
  have hℓdeg : ∀ i, (ℓ i).natDegree = 1 := fun i => natDegree_linear (ha i)
  have hℓ0 : ∀ i, ℓ i ≠ 0 := fun i h => by
    have := hℓdeg i
    rw [h] at this; simp at this
  set H : (ZMod p)[X] := ∏ i, ℓ i ^ dd i with hH
  set d := ∑ i, dd i with hd
  have hH0 : H ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hℓ0 i)
  have hHdeg : H.natDegree = d := by
    rw [hH, natDegree_prod _ _ (fun i _ => pow_ne_zero _ (hℓ0 i))]
    simp [natDegree_pow, hℓdeg, hd]
  set f : (ZMod p)[X] := q * H with hf
  have hf0 : f ≠ 0 := mul_ne_zero hq hH0
  have hfdeg : f.natDegree = q.natDegree + d := by rw [hf, natDegree_mul hq hH0, hHdeg]
  have hlp : l < p := by omega
  have hDp : p ≤ j + d := by
    by_contra hlt
    have := hcoef f.natDegree (by omega) (by omega)
    exact hf0 (leadingCoeff_eq_zero.mp this)
  set m := j + d - p with hm
  have hmon : (X ^ p : (ZMod p)[X]).Monic := monic_X_pow p
  set g : (ZMod p)[X] := f %ₘ (X ^ p) with hg
  set h : (ZMod p)[X] := f /ₘ (X ^ p) with hh
  have hfgh : g + X ^ p * h = f := modByMonic_add_div f _
  have hhdeg : h.natDegree ≤ m := by
    rw [hh, natDegree_divByMonic f hmon, natDegree_X_pow]; omega
  have hgcoef : ∀ n, n < p → g.coeff n = f.coeff n := by
    intro n hn
    conv_rhs => rw [← hfgh]
    rw [coeff_add, coeff_X_pow_mul']
    simp [show ¬ p ≤ n by omega]
  have hgdeg : g.natDegree ≤ m := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    by_cases hNp : N < p
    · rw [hgcoef N hNp]; exact hcoef N hNp (by omega)
    · apply coeff_eq_zero_of_degree_lt
      refine lt_of_lt_of_le (degree_modByMonic_lt f hmon) ?_
      rw [degree_X_pow]; exact_mod_cast (not_lt.mp hNp)
  have hder : derivative f = derivative g + X ^ p * derivative h := by
    conv_lhs => rw [← hfgh]
    rw [derivative_add, derivative_mul, derivative_X_pow]
    simp [CharP.cast_eq_zero]
  have hW : derivative g * h - g * derivative h = 0 := by
    by_contra hW0
    have hWeq : derivative g * h - g * derivative h
        = derivative f * h - f * derivative h := by
      rw [hder]
      conv_rhs => rw [← hfgh]
      ring
    set P : (ZMod p)[X] := ∏ i, ℓ i ^ (dd i - 1) with hP
    have hPf' : P ∣ derivative f := by
      refine Fintype.prod_dvd_of_coprime ?_ fun i => ?_
      · intro i i' hii
        exact IsCoprime.pow (isCoprime_linear_linear _ _ _ _ (hpar i i' hii))
      · apply pow_sub_one_dvd_derivative_of_pow_dvd
        exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) q
    have hPf : P ∣ f :=
      Dvd.dvd.mul_left
        (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow _ (Nat.sub_le _ _)) q
    have hPW : P ∣ derivative g * h - g * derivative h := by
      rw [hWeq]; exact dvd_sub (hPf'.mul_right _) (hPf.mul_right _)
    have hPdeg : P.natDegree = ∑ i, (dd i - 1) := by
      rw [hP, natDegree_prod _ _ (fun i _ => pow_ne_zero _ (hℓ0 i))]
      simp [natDegree_pow, hℓdeg]
    have hle := natDegree_le_of_dvd hPW hW0
    have hsum : d ≤ ∑ i, (dd i - 1) + k := by
      calc d = ∑ i, dd i := rfl
        _ ≤ ∑ i : Fin k, ((dd i - 1) + 1) := Finset.sum_le_sum fun i _ => by omega
        _ = ∑ i, (dd i - 1) + k := by simp [Finset.sum_add_distrib]
    by_cases hm0 : m = 0
    · apply hW0
      have hg' : derivative g = 0 := by
        rw [eq_C_of_natDegree_le_zero (by omega : g.natDegree ≤ 0), derivative_C]
      have hh' : derivative h = 0 := by
        rw [eq_C_of_natDegree_le_zero (by omega : h.natDegree ≤ 0), derivative_C]
      rw [hg', hh']; simp
    · -- The terms of degree 2m in X(g'h - gh') cancel, even in characteristic p.
      have hWdeg : (X * (derivative g * h - g * derivative h)).natDegree < m + m := by
        rw [show X * (derivative g * h - g * derivative h) =
            X * derivative g * h - g * (X * derivative h) by ring]
        have g' := (natDegree_X_mul_derivative_le g).trans hgdeg
        have h' := (natDegree_X_mul_derivative_le h).trans hhdeg
        have hle' := (natDegree_sub_le _ _).trans (max_le
          (natDegree_mul_le_of_le g' hhdeg) (natDegree_mul_le_of_le hgdeg h'))
        refine lt_of_le_of_ne hle' ?_
        intro he
        have hcoeff := coeff_natDegree
          (p := X * derivative g * h - g * (X * derivative h))
        rw [he, coeff_sub, coeff_mul_add_eq_of_natDegree_le g' hhdeg,
          coeff_mul_add_eq_of_natDegree_le hgdeg h', coeff_X_mul_derivative,
          coeff_X_mul_derivative] at hcoeff
        have h0 := leadingCoeff_eq_zero.mp (hcoeff.symm.trans (by ring))
        apply hW0
        apply (mul_eq_zero.mp (show X * (derivative g * h - g * derivative h) = 0 by
          linear_combination h0)).resolve_left X_ne_zero
      rw [natDegree_X_mul hW0] at hWdeg
      omega
  by_cases hh0 : h = 0
  · have hfg : f = g := by rw [← hfgh, hh0]; simp
    have : f.natDegree ≤ m := hfg ▸ hgdeg
    omega
  · obtain ⟨c, hc⟩ := proportional_of_wronskian_eq_zero (by omega) (by omega) hh0 hW
    apply not_pow_dvd a b ha hpar dd l hlp h1 q hq (hqdeg.trans hjl) (-c)
    refine ⟨h, ?_⟩
    have hpow : (X - C (-c) : (ZMod p)[X]) ^ p = X ^ p + C c := by
      rw [C_neg, sub_neg_eq_add, add_pow_char, ← C_pow, ZMod.pow_card]
    rw [hpow]
    show f = _
    rw [← hfgh, hc]; ring

theorem core {p : ℕ} [Fact p.Prime] {k : ℕ} (a b : Fin k → ZMod p)
    (ha : ∀ i, a i ≠ 0) (hpar : ∀ i j, i ≠ j → a i * b j - a j * b i ≠ 0)
    (dd : Fin k → ℕ) (l j : ℕ) (hjl : j ≤ l) (h1 : ∀ i, dd i + l < p)
    (h2 : ∑ i, dd i + k + 2 * l < 2 * p)
    (q : (ZMod p)[X]) (hq : q ≠ 0) (hqdeg : q.natDegree ≤ j)
    (hcoef : ∀ n, n < p → j + ∑ i, dd i < n + p →
      (q * ∏ i, (C (a i) * X + C (b i)) ^ dd i).coeff n = 0) : False := by
  exact core_sharp a b ha hpar dd l j hjl h1 (by omega) (by omega) q hq hqdeg hcoef

end Univariate

/-! ### Power sums and the top-degree coefficients of a vanishing polynomial -/

lemma sum_pow_card_sub_one (p : ℕ) [Fact p.Prime] : ∑ x : ZMod p, x ^ (p - 1) = -1 := by
  classical
  have hp := (Fact.out : p.Prime).two_le
  have h : ∀ x : ZMod p, x ^ (p - 1) = if x = 0 then 0 else 1 := by
    intro x
    split_ifs with hx
    · rw [hx, zero_pow (by omega)]
    · exact ZMod.pow_card_sub_one_eq_one hx
  simp_rw [h]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.filter_ne',
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, nsmul_eq_mul,
    mul_one, Nat.cast_sub (by omega)]
  simp

/-- If `G` vanishes on the whole plane and has total degree at most `D`, then its
coefficients of degree exactly `D` with both exponents `< p` vanish. -/
lemma coeff_eq_zero_of_eval_eq_zero {p : ℕ} [Fact p.Prime]
    (G : MvPolynomial (Fin 2) (ZMod p)) (hvan : ∀ v, MvPolynomial.eval v G = 0)
    (D : ℕ) (hdeg : ∀ m' : Fin 2 →₀ ℕ, G.coeff m' ≠ 0 → m' 0 + m' 1 ≤ D)
    (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 = D) (hm0 : m 0 < p) (hm1 : m 1 < p) :
    G.coeff m = 0 := by
  classical
  have hp := (Fact.out : p.Prime).two_le
  have hmi : ∀ i : Fin 2, m i < p := by
    intro i; fin_cases i
    · exact hm0
    · exact hm1
  have hsum : ∑ v : Fin 2 → ZMod p,
      MvPolynomial.eval v G * ∏ i, v i ^ (p - 1 - m i) = 0 := by
    simp [hvan]
  have hexp : ∀ v : Fin 2 → ZMod p, MvPolynomial.eval v G * ∏ i, v i ^ (p - 1 - m i)
      = ∑ m' ∈ G.support, G.coeff m' * ∏ i, v i ^ (m' i + (p - 1 - m i)) := by
    intro v
    rw [MvPolynomial.eval_eq', Finset.sum_mul]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    simp only [pow_add]
  have hfac : ∀ e : Fin 2 → ℕ, ∑ v : Fin 2 → ZMod p, ∏ i, v i ^ e i
      = ∏ i, ∑ x : ZMod p, x ^ e i := by
    intro e
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  have hsum2 : ∑ m' ∈ G.support,
      G.coeff m' * ∏ i, ∑ x : ZMod p, x ^ (m' i + (p - 1 - m i)) = 0 := by
    rw [← hsum]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [← Finset.mul_sum, hfac]
  rw [Finset.sum_eq_single m] at hsum2
  · have hthis : ∀ i : Fin 2, m i + (p - 1 - m i) = p - 1 := by
      intro i; have := hmi i; omega
    simp only [hthis, sum_pow_card_sub_one, Fin.prod_univ_two] at hsum2
    simpa using hsum2
  · intro m' hm' hne
    by_contra hprod
    have hprod' := right_ne_zero_of_mul hprod
    rw [Finset.prod_ne_zero_iff] at hprod'
    have hge : ∀ i : Fin 2, m i ≤ m' i := by
      intro i
      have h1 := hprod' i (Finset.mem_univ i)
      have h2 := hmi i
      by_contra hlt
      apply h1
      apply FiniteField.sum_pow_lt_card_sub_one
      rw [ZMod.card]; omega
    have h3 := hdeg m' (MvPolynomial.mem_support_iff.mp hm')
    have h4 := hge 0
    have h5 := hge 1
    apply hne
    ext i; fin_cases i
    · show m' 0 = m 0
      omega
    · show m' 1 = m 1
      omega
  · intro hnot
    rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]

/-! ### The substitution `(X₀, X₁) ↦ (X T, T)` -/

section Phi

variable {F : Type*} [Field F]

/-- The substitution `X₀ ↦ X T`, `X₁ ↦ T` from `F[X₀, X₁]` to `F[X][T]`. The coefficient of
`T ^ n` is the dehomogenization of the degree-`n` homogeneous component. -/
noncomputable def phi (F : Type*) [Field F] :
    MvPolynomial (Fin 2) F →ₐ[F] Polynomial (Polynomial F) :=
  MvPolynomial.aeval
    ![Polynomial.C (Polynomial.X : Polynomial F) * Polynomial.X, Polynomial.X]

lemma phi_monomial (m : Fin 2 →₀ ℕ) (c : F) :
    phi F (MvPolynomial.monomial m c)
      = Polynomial.C (Polynomial.C c * Polynomial.X ^ m 0) * Polynomial.X ^ (m 0 + m 1) := by
  rw [phi, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, mul_pow, pow_add,
    Polynomial.C_mul, Polynomial.C_pow]
  simp only [Polynomial.C_eq_algebraMap]
  ring

lemma phi_coeff (G : MvPolynomial (Fin 2) F) (m : Fin 2 →₀ ℕ) :
    ((phi F G).coeff (m 0 + m 1)).coeff (m 0) = G.coeff m := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial m' c =>
    rw [phi_monomial, Polynomial.coeff_C_mul_X_pow, MvPolynomial.coeff_monomial]
    by_cases h : m' = m
    · subst h; simp
    · simp only [h, ite_false]
      split_ifs with hs
      · rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs with h0
        · exfalso; apply h
          ext i; fin_cases i
          · exact h0.symm
          · show m' 1 = m 1
            omega
        · rfl
      · simp
  | add P Q hP hQ => simp [hP, hQ]

lemma phi_coeff_lt (G : MvPolynomial (Fin 2) F) (n a : ℕ) (h : n < a) :
    ((phi F G).coeff n).coeff a = 0 := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial m' c =>
    rw [phi_monomial, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hs
    · rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with h0
      · omega
      · rfl
    · simp
  | add P Q hP hQ => simp [hP, hQ]

lemma phi_ne_zero {G : MvPolynomial (Fin 2) F} (hG : G ≠ 0) : phi F G ≠ 0 := by
  intro h
  apply hG
  ext m
  rw [← phi_coeff, h]; simp

lemma phi_linear (α β e : F) :
    phi F (MvPolynomial.C α * MvPolynomial.X 0 + MvPolynomial.C β * MvPolynomial.X 1
        - MvPolynomial.C e)
      = Polynomial.C (Polynomial.C α * Polynomial.X + Polynomial.C β) * Polynomial.X
        + Polynomial.C (Polynomial.C (-e)) := by
  simp only [phi, map_sub, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, map_neg]
  simp only [Polynomial.C_eq_algebraMap]
  ring

end Phi

/-- If `G` vanishes on the plane, then the leading coefficient (in `T`) of `phi G`, a
polynomial in `X`, has vanishing coefficients in the window `D - p < n < p`. -/
lemma leadingCoeff_phi_coeff_eq_zero {p : ℕ} [Fact p.Prime]
    (G : MvPolynomial (Fin 2) (ZMod p)) (hvan : ∀ v, MvPolynomial.eval v G = 0)
    (n : ℕ) (hn : n < p) (hD : (phi (ZMod p) G).natDegree < n + p) :
    ((phi (ZMod p) G).leadingCoeff).coeff n = 0 := by
  set D := (phi (ZMod p) G).natDegree with hDdef
  by_cases hnD : D < n
  · exact phi_coeff_lt G D n hnD
  · have key := coeff_eq_zero_of_eval_eq_zero G hvan D ?_
      (Finsupp.single 0 n + Finsupp.single 1 (D - n)) (by simp; omega) (by simp; omega)
      (by simp; omega)
    · rw [← phi_coeff] at key
      have h1 : (Finsupp.single (0 : Fin 2) n + Finsupp.single 1 (D - n) : Fin 2 →₀ ℕ) 0 = n := by
        simp
      have h2 : (Finsupp.single (0 : Fin 2) n + Finsupp.single 1 (D - n) : Fin 2 →₀ ℕ) 1
          = D - n := by simp
      rw [h1, h2, show n + (D - n) = D by omega] at key
      exact key
    · intro m' hm'
      rw [← phi_coeff] at hm'
      exact Polynomial.le_natDegree_of_ne_zero (fun h => hm' (by rw [h]; simp))

/-! ### Linear algebra: a low-degree polynomial vanishing on a small set -/

lemma sum_range_sub (n : ℕ) : ∑ a ∈ range n, (n - a) = (n + 1).choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ', Nat.choose_succ_succ, Nat.choose_one_right]
    simp only [Nat.add_sub_add_right, Nat.sub_zero]
    rw [ih]; ring

/-- A set of fewer than `(l+2).choose 2` points of the plane is contained in the zero set
of a nonzero polynomial of total degree at most `l`. -/
lemma exists_poly {F : Type*} [Field F] (A : Finset (F × F)) (l : ℕ)
    (hA : A.card < (l + 2).choose 2) :
    ∃ Q : MvPolynomial (Fin 2) F, Q ≠ 0 ∧ (phi F Q).natDegree ≤ l ∧
      ∀ z ∈ A, MvPolynomial.eval ![z.1, z.2] Q = 0 := by
  classical
  set S : Finset (Σ _ : ℕ, ℕ) := (range (l + 1)).sigma fun a => range (l + 1 - a) with hS
  have hScard : S.card = (l + 2).choose 2 := by
    rw [hS, Finset.card_sigma]
    simp only [Finset.card_range]
    exact sum_range_sub (l + 1)
  have hSle : ∀ s ∈ S, s.1 + s.2 ≤ l := by
    intro s hs
    rw [hS, Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hs
    omega
  let L : (S → F) →ₗ[F] (A → F) :=
    { toFun := fun c z => ∑ s : S, c s * (z.1.1 ^ s.1.1 * z.1.2 ^ s.1.2)
      map_add' := fun c c' => by
        ext z; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        ext z; simp [Finset.mul_sum, mul_assoc] }
  have hker : LinearMap.ker L ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, Fintype.card_coe, hScard]
    exact hA
  obtain ⟨c, hcker, hc0⟩ := (Submodule.ne_bot_iff _).mp hker
  set ι : S → (Fin 2 →₀ ℕ) := fun s => Finsupp.single 0 s.1.1 + Finsupp.single 1 s.1.2 with hι
  have hι0 : ∀ s, ι s 0 = s.1.1 := fun s => by simp [hι]
  have hι1 : ∀ s, ι s 1 = s.1.2 := fun s => by simp [hι]
  refine ⟨∑ s : S, MvPolynomial.monomial (ι s) (c s), ?_, ?_, ?_⟩
  · obtain ⟨s0, hs0⟩ := Function.ne_iff.mp hc0
    intro hQ
    apply hs0
    have h : (∑ s : S, MvPolynomial.monomial (ι s) (c s)).coeff (ι s0)
        = (0 : MvPolynomial (Fin 2) F).coeff (ι s0) := by rw [hQ]
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single s0] at h
    · simpa using h
    · intro s _ hne
      rw [MvPolynomial.coeff_monomial]
      split_ifs with heq
      · exfalso; apply hne
        have e0 := DFunLike.congr_fun heq 0
        have e1 := DFunLike.congr_fun heq 1
        rw [hι0, hι0] at e0
        rw [hι1, hι1] at e1
        exact Subtype.ext (Sigma.ext e0 (heq_of_eq e1))
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [map_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s _ => ?_
    rw [phi_monomial, hι0, hι1]
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (hSle s.1 s.2)
  · intro z hz
    have h : L c ⟨z, hz⟩ = 0 := by rw [LinearMap.mem_ker.mp hcker]; rfl
    rw [map_sum, ← h]
    show _ = ∑ s : S, c s * (z.1 ^ s.1.1 * z.2 ^ s.1.2)
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    simp only [Fin.prod_univ_two, hι0, hι1, Matrix.cons_val_zero, Matrix.cons_val_one]

/-! ### The estimate when every form has nonzero `X`-coefficient -/

theorem determines (p : ℕ) [Fact p.Prime] (k : ℕ)
    (a b : Fin k → ZMod p)
    (ha : ∀ i, a i ≠ 0)
    (hpar : ∀ i j, i ≠ j → a i * b j - a j * b i ≠ 0)
    (E : Fin k → Finset (ZMod p)) (l : ℕ)
    (h1 : ∀ i, (E i).card + l < p)
    (hsmall : ∑ i, (E i).card + 2 * l < 2 * p)
    (h2 : ∑ i, (E i).card + k + 2 * l ≤ 2 * p + 1)
    (Q : MvPolynomial (Fin 2) (ZMod p)) (hQ0 : Q ≠ 0)
    (hQdeg : (phi _ Q).natDegree ≤ l)
    (hQvan : ∀ z ∈ avoiding a b E, MvPolynomial.eval ![z.1,z.2] Q = 0) : False := by
  classical
  set G : MvPolynomial (Fin 2) (ZMod p) :=
    Q * ∏ i, ∏ e ∈ E i,
      (MvPolynomial.C (a i) * MvPolynomial.X 0 + MvPolynomial.C (b i) * MvPolynomial.X 1
        - MvPolynomial.C e) with hG
  have hGvan : ∀ v, MvPolynomial.eval v G = 0 := by
    intro v
    have hv' : ![v 0, v 1] = v := by
      ext i; fin_cases i <;> rfl
    by_cases hv : (v 0, v 1) ∈ avoiding a b E
    · have h := hQvan _ hv
      simp only [hv'] at h
      rw [hG, map_mul, h, zero_mul]
    · simp only [avoiding, mem_filter, mem_univ, true_and, not_forall, not_not] at hv
      obtain ⟨i, hi⟩ := hv
      rw [hG, map_mul, map_prod]
      apply mul_eq_zero_of_right
      apply Finset.prod_eq_zero (mem_univ i)
      rw [map_prod]
      apply Finset.prod_eq_zero hi
      simp
  set ℓ : Fin k → Polynomial (ZMod p) :=
    fun i => Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i) with hℓ
  have hℓ0 : ∀ i, ℓ i ≠ 0 := fun i h => by
    have := Polynomial.natDegree_linear (ha i) (b := b i)
    rw [show Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i) = ℓ i from rfl, h] at this
    simp at this
  have hphiG : phi _ G = phi _ Q * ∏ i, ∏ e ∈ E i,
      (Polynomial.C (ℓ i) * Polynomial.X + Polynomial.C (Polynomial.C (-e))) := by
    simp only [hG, map_mul, map_prod, phi_linear, hℓ]
  have hφQ0 : phi _ Q ≠ 0 := phi_ne_zero hQ0
  have hfdeg : ∀ i (e : ZMod p), (Polynomial.C (ℓ i) * Polynomial.X
      + Polynomial.C (Polynomial.C (-e))).natDegree = 1 :=
    fun i e => Polynomial.natDegree_linear (hℓ0 i)
  have hflead : ∀ i (e : ZMod p), (Polynomial.C (ℓ i) * Polynomial.X
      + Polynomial.C (Polynomial.C (-e))).leadingCoeff = ℓ i :=
    fun i e => Polynomial.leadingCoeff_linear (hℓ0 i)
  have hf0 : ∀ i (e : ZMod p), (Polynomial.C (ℓ i) * Polynomial.X
      + Polynomial.C (Polynomial.C (-e))) ≠ 0 := fun i e h => by
    have := hfdeg i e
    rw [h] at this; simp at this
  have hprod0 : ∀ i, ∏ e ∈ E i, (Polynomial.C (ℓ i) * Polynomial.X
      + Polynomial.C (Polynomial.C (-e))) ≠ 0 :=
    fun i => Finset.prod_ne_zero_iff.mpr fun e _ => hf0 i e
  have hnat : (phi _ G).natDegree = (phi _ Q).natDegree + ∑ i, (E i).card := by
    rw [hphiG, Polynomial.natDegree_mul hφQ0 (Finset.prod_ne_zero_iff.mpr fun i _ => hprod0 i),
      Polynomial.natDegree_prod _ _ (fun i _ => hprod0 i)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.natDegree_prod _ _ (fun e _ => hf0 i e),
      Finset.sum_congr rfl (fun e _ => hfdeg i e)]
    simp
  have hlead : (phi _ G).leadingCoeff
      = (phi _ Q).leadingCoeff * ∏ i, ℓ i ^ (E i).card := by
    rw [hphiG, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Polynomial.leadingCoeff_prod, Finset.prod_congr rfl (fun e _ => hflead i e)]
    simp
  refine core_sharp a b ha hpar (fun i => (E i).card) l (phi _ Q).natDegree hQdeg h1 hsmall h2
    (phi _ Q).leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hφQ0) ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    exact phi_coeff_lt Q _ N hN
  · intro n hn hD
    have := leadingCoeff_phi_coeff_eq_zero G hGvan n hn (by rw [hnat]; exact hD)
    rw [hlead] at this
    exact this

theorem estimate_aux (p : ℕ) [Fact p.Prime] (k : ℕ)
    (a b : Fin k → ZMod p)
    (ha : ∀ i, a i ≠ 0)
    (hpar : ∀ i j, i ≠ j → a i * b j - a j * b i ≠ 0)
    (E : Fin k → Finset (ZMod p)) (l : ℕ)
    (h1 : ∀ i, (E i).card + l < p)
    (h2 : ∑ i, (E i).card + k + 2 * l < 2 * p) :
    (l + 2).choose 2 ≤ (avoiding a b E).card := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨Q, hQ0, hQdeg, hQvan⟩ := exists_poly (avoiding a b E) l hlt
  exact determines p k a b ha hpar E l h1 (by omega) (by omega) Q hQ0 hQdeg hQvan

end FinitePlane

theorem FinitePlane.shear (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : k < p)
    (a b : Fin k → ZMod p)
    (hnz : ∀ i, a i ≠ 0 ∨ b i ≠ 0)
    (hpar : ∀ i j, i ≠ j → a i * b j - a j * b i ≠ 0)
    (E : Fin k → Finset (ZMod p)) :
    ∃ c : Fin k → ZMod p, (∀ i, c i ≠ 0) ∧
      (∀ i j, i ≠ j → c i * b j - c j * b i ≠ 0) ∧
      (avoiding c b E).card = (avoiding a b E).card := by
  classical
  -- a shear `(x, y) ↦ (x, y + t x)` making every `X`-coefficient nonzero
  obtain ⟨t, ht⟩ : ∃ t : ZMod p, ∀ i, a i + t * b i ≠ 0 := by
    by_contra hno
    push Not at hno
    have hsub : (univ : Finset (ZMod p)) ⊆ univ.image (fun i : Fin k => -a i / b i) := by
      intro t _
      obtain ⟨i, hi⟩ := hno t
      rw [Finset.mem_image]
      refine ⟨i, mem_univ _, ?_⟩
      have hb : b i ≠ 0 := by
        intro hb
        rw [hb, mul_zero, add_zero] at hi
        rcases hnz i with h | h
        · exact h hi
        · exact h hb
      rw [div_eq_iff hb]
      linear_combination -hi
    have h3 := Finset.card_le_card hsub
    have h4 := Finset.card_image_le (s := (univ : Finset (Fin k)))
      (f := fun i : Fin k => -a i / b i)
    rw [Finset.card_univ, ZMod.card] at h3
    rw [Finset.card_univ, Fintype.card_fin] at h4
    omega
  refine ⟨fun i => a i + t * b i, ht, ?_, ?_⟩
  · intro i j hij h
    apply hpar i j hij
    linear_combination h
  · apply Finset.card_bij' (fun z _ => (z.1, z.2 + t * z.1)) (fun z _ => (z.1, z.2 - t * z.1))
    · intro z hz
      simp only [avoiding, mem_filter, mem_univ, true_and] at hz ⊢
      intro i
      have := hz i
      rwa [show a i * z.1 + b i * (z.2 + t * z.1) = (a i + t * b i) * z.1 + b i * z.2 by ring]
    · intro z hz
      simp only [avoiding, mem_filter, mem_univ, true_and] at hz ⊢
      intro i
      have := hz i
      rwa [show (a i + t * b i) * z.1 + b i * (z.2 - t * z.1) = a i * z.1 + b i * z.2 by ring]
    · intro z _; ext <;> simp
    · intro z _; ext <;> simp

theorem finite_plane_estimate (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : k < p)
    (a b : Fin k → ZMod p)
    (hnz : ∀ i, a i ≠ 0 ∨ b i ≠ 0)
    (hpar : ∀ i j, i ≠ j → a i * b j - a j * b i ≠ 0)
    (E : Fin k → Finset (ZMod p)) (l : ℕ)
    (h1 : ∀ i, (E i).card + l < p)
    (h2 : ∑ i, (E i).card + k + 2 * l < 2 * p) :
    (l + 2).choose 2 ≤ (avoiding a b E).card := by
  obtain ⟨c, hc, hpar', heq⟩ := FinitePlane.shear p k hk a b hnz hpar E
  rw [← heq]
  exact FinitePlane.estimate_aux p k c b hc hpar' E l h1 h2

end StructuredSubset
