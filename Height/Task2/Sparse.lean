module

public import Height.Task2.Translate

/-!
For fixed z the density on translated points matches uniform counting measure
against every sparse function. Rotations in unread digits force divisibility.
One product over the read digits then clears all coordinates simultaneously.
-/

@[expose] public section
noncomputable section
namespace Height.Work2
open MeasureTheory Finset Real
open scoped ComplexConjugate
local notation "𝕋" => UnitAddCircle

variable {d M F Q r : ℕ} {b : Vec d} {a : Vec d}

/-- A word translation on any unread digit leaves the weighted sum fixed. -/
lemma silent (J : Finset (Digit d M)) (f : Word (@alph d M) → ℝ) (hr : Reads J f)
    (a : Vec d) (z : Torus d)
    (hs : (∑ w, (f w : ℂ) * charT a (z + shift w)) ≠ 0)
    (i : Digit d M) (hi : i ∉ J) : (alph i : ℤ) ∣ a i.1 := by
  let g (w : Word (@alph d M)) := (f w : ℂ) * charT a (z + shift w)
  have he (w) : g (rot i w) = g w * charT a (step i) := by
    have hw : f (rot i w) = f w := by
      apply hr
      intro j hj
      rw [rot_apply, ite_eq_right (show j ≠ i from fun h => hi (h ▸ hj))]
    unfold g
    rw [hw, shift_rot, ← add_assoc, char_add a (z + shift w), mul_assoc]
  have h := Equiv.sum_comp (rot i) g
  simp_rw [he, ← Finset.sum_mul] at h
  have hk : charT a (step i) = 1 := mul_left_cancel₀ hs (h.trans (mul_one _).symm)
  have hu : (∑ j, a j • step i j) = 0 := by
    apply AddCircle.injective_toCircle one_ne_zero
    apply Subtype.ext
    simpa only [charT, AddCircle.toCircle_zero, Circle.coe_one] using hk
  rw [sum_eq_single i.1] at hu
  · simp only [step, Pi.single_eq_same] at hu
    rw [← AddCircle.addOrderOf_period_div (p := (1:ℝ)) (alph_pos i),
      addOrderOf_dvd_iff_zsmul_eq_zero]
    exact hu
  · intro j _ hj
    simp [step, hj]
  · simp

lemma clear_denominator (hM : 0 < M) (J : Finset (Digit d M))
    (hs : ∀ i : Digit d M, i ∉ J → (alph i : ℤ) ∣ a i.1) (j : Fin d) :
    (M : ℤ) ∣ (↑(∏ i ∈ J, alph i) : ℤ) * a j := by
  rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hd
  by_cases hk : k = 0
  · simp [hk]
  let i : Digit d M := (j, ⟨p, Nat.mem_primeFactors.mpr
    ⟨hp, (dvd_pow_self p hk).trans hd, hM.ne'⟩⟩)
  have he : p^k ∣ alph i := pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization hM.ne').mp hd)
  by_cases hi : i ∈ J
  · exact dvd_mul_of_dvd_left (he.trans (dvd_prod_of_mem _ hi)) _
  · exact dvd_mul_of_dvd_right (he.trans (Int.natCast_dvd.mp (hs i hi))) _

lemma reduce_relation (hM : 0 < M) (hf : FreeTo b (F * Q^r)) (ha : size a ≤ F * M)
    (he : dot a b = 0) {k : ℕ} (hk : 0 < k) (hk' : k ≤ Q^r)
    (hd : ∀ j, (M:ℤ) ∣ k * a j) : a = 0 := by
  choose c hc using hd
  have hm : (0:ℤ) < M := by exact_mod_cast hM
  have hc' : size c ≤ F * Q^r := by
    rw [size_le]
    intro j
    have h := congrArg Int.natAbs (hc j)
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h
    apply Nat.le_of_mul_le_mul_left _ hM
    rw [← h]
    calc
      _ ≤ Q^r * (F * M) := Nat.mul_le_mul hk' (size_le.mp ha j)
      _ = _ := by ring
  have hdot : dot c b = 0 := by
    apply mul_left_cancel₀ hm.ne'
    rw [mul_zero, show (0:ℤ) = k * dot a b by rw [he, mul_zero]]
    unfold dot
    simp only [Finset.mul_sum, ← mul_assoc, hc]
  have hz := hf c hc' hdot
  ext j
  have h := hc j
  rw [hz, Pi.zero_apply, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (by omega)

lemma sparse_basic (hM : 0 < M) (hQ : 1 ≤ Q) (hq : ∀ i : Digit d M, alph i ≤ Q)
    (hf : FreeTo b (F * Q^r)) (J : Finset (Digit d M)) (hj : J.card ≤ r)
    (f : Word (@alph d M) → ℝ) (hr : Reads J f) (z : Torus d) :
    (∑ w, f w * density b (F * M) (z + shift w)) = ∑ w, f w := by
  apply Complex.ofReal_injective
  simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, density_expand, Finset.mul_sum]
  rw [sum_comm]
  refine Eq.trans ?_ (one_mul (∑ w, (f w : ℂ)))
  conv_rhs => lhs; rw [← constant_coef d (F * M)]
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro p _
  by_cases ha : vec p = 0
  · simp [ha, char_zero, dot, Finset.mul_sum, mul_comm]
  rw [ite_eq_right ha, mul_zero, zero_mul]
  by_cases he : dot (vec p) b = 0
  · simp only [he, ite_true, mul_one, mul_left_comm (Complex.ofReal _) (coef p),
      ← Finset.mul_sum]
    apply mul_eq_zero_of_right
    by_contra h
    have hk : (∏ i ∈ J, alph i) ≤ Q^r := by
      refine le_trans ?_ (Nat.pow_le_pow_right hQ hj)
      rw [← prod_const]
      exact Finset.prod_le_prod fun i _ => hq i
    exact ha (reduce_relation hM hf (vec_le p) he (prod_pos fun i _ => alph_pos i) hk
      (clear_denominator hM J (silent J f hr _ z h)))
  simp [he]

lemma sparse_exact (hM : 0 < M) (hQ : 1 ≤ Q) (hq : ∀ i : Digit d M, alph i ≤ Q)
    (hf : FreeTo b (F * Q^r)) (z : Torus d)
    (f : Word (@alph d M) → ℝ) (h : f ∈ sparse _ r) :
    (∑ w, f w * density b (F * M) (z + shift w)) = ∑ w, f w := by
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨J,hj,hr⟩ := h
    exact sparse_basic hM hQ hq hf J hj f hr z
  | zero => simp
  | add f g _ _ ihf ihg => simp only [Pi.add_apply, add_mul, sum_add_distrib, ihf, ihg]
  | smul c f _ ih => simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ih]

end Height.Work2
