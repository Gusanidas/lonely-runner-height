module

public import Height.Task2.Kernel

/-!
The product window and its finite expansion. The density at x averages the
window centred at the orbit over time. A time character selects exactly the
modes with the corresponding dot product.
-/

@[expose] public section
noncomputable section
namespace Height.Work2
open MeasureTheory Finset Real
open scoped ComplexConjugate
local notation "𝕋" => UnitAddCircle

variable {d : ℕ}

def box (d D : ℕ) (x : Torus d) := ∏ i, ker D (x i)

@[fun_prop] lemma box_cont (d D : ℕ) : Continuous (box d D) := by unfold box; fun_prop

lemma box_pos (D : ℕ) (x : Torus d) : 0 ≤ box d D x := prod_nonneg fun _ _ => ker_pos _ _

lemma box_mass (d D : ℕ) : (∫ x, box d D x) = 1 := by
  rw [show box d D = fun x => ∏ i, ker D (x i) from rfl,
    integral_fintype_prod_volume_eq_prod (fun _ : Fin d => ker D)]
  simp [ker_mass]

lemma box_mean (D : ℕ) (i : Fin d) :
    (D + 2 : ℝ) * (∫ x : Torus d, ‖x i‖ * box d D x) ≤ 1 := by
  let f (j : Fin d) (t : 𝕋) := (if i = j then ‖t‖ else 1) * ker D t
  have h (x : Torus d) : ‖x i‖ * box d D x = ∏ j, f j (x j) := by
    simp only [f, prod_mul_distrib, prod_ite_eq, mem_univ, ite_true, box]
  simp_rw [h]
  rw [integral_fintype_prod_volume_eq_prod f, prod_eq_single i]
  · simpa [f] using ker_mean D
  · intro j _ hji
    simp [f, Ne.symm hji, ker_mass]
  · simp

abbrev Pair (D : ℕ) := Idx D × Idx D
def freq {D : ℕ} (p : Pair D) : ℤ := (p.1.val : ℤ) - p.2.val
def coeff {D : ℕ} (p : Pair D) : ℂ := c D p.1 * (c D p.2 : ℂ) / energy D

lemma freq_le {D : ℕ} (p : Pair D) : (freq p).natAbs ≤ D := by unfold freq; omega

lemma ker_expand (D : ℕ) (t : 𝕋) :
    (ker D t : ℂ) = ∑ p : Pair D, coeff p * fourier (freq p) t := by
  rw [Fintype.sum_prod_type, ker, Complex.ofReal_div, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [wave, map_sum, map_mul, Complex.conj_ofReal, ← fourier_neg, Finset.sum_mul,
    Finset.mul_sum, Finset.sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [coeff, freq, sub_eq_add_neg, fourier_add]
  ring

def charT (a : Vec d) (x : Torus d) : ℂ := (∑ i, a i • x i : 𝕋).toCircle

lemma char_prod (a : Vec d) (x : Torus d) : charT a x = ∏ i, fourier (a i) (x i) := by
  unfold charT
  induction (univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [sum_insert h, prod_insert h, AddCircle.toCircle_add, Circle.coe_mul, ih]
    rfl

lemma char_add (a : Vec d) (x y : Torus d) : charT a (x + y) = charT a x * charT a y := by
  simp only [charT, Pi.add_apply, smul_add, sum_add_distrib, AddCircle.toCircle_add, Circle.coe_mul]

lemma char_zero (x : Torus d) : charT 0 x = 1 := by simp [charT]

lemma pairing (a b : Vec d) (t : 𝕋) : (∑ i, a i • orbit b t i) = dot a b • t := by
  simp only [orbit, dot, sum_smul, mul_smul]

@[fun_prop] lemma orbit_cont (b : Vec d) : Continuous (orbit b) := by unfold orbit; fun_prop

lemma char_shift (a b : Vec d) (x : Torus d) (t : 𝕋) :
    charT a (x - orbit b t) = charT a x * fourier (-dot a b) t := by
  rw [sub_eq_add_neg, char_add]
  simp only [charT, Pi.neg_apply, smul_neg, sum_neg_distrib, pairing, fourier_apply, neg_smul]

abbrev Mode (d D : ℕ) := Fin d → Pair D
def vec {D : ℕ} (p : Mode d D) : Vec d := fun i => freq (p i)
def coef {D : ℕ} (p : Mode d D) := ∏ i, coeff (p i)

lemma vec_le {D : ℕ} (p : Mode d D) : size (vec p) ≤ D :=
  Finset.sup_le fun i _ => freq_le (p i)

lemma box_expand (D : ℕ) (x : Torus d) :
    (box d D x : ℂ) = ∑ p : Mode d D, coef p * charT (vec p) x := by
  unfold box
  rw [Complex.ofReal_prod]
  simp_rw [ker_expand]
  rw [prod_univ_sum (fun _ : Fin d => (univ : Finset (Pair D)))
    (fun i p => coeff p * fourier (freq p) (x i))]
  simp [prod_mul_distrib, char_prod, coef, vec]

@[fun_prop] lemma char_cont (a : Vec d) : Continuous (charT a) := by
  simp_rw [funext (char_prod a)]
  fun_prop

lemma char_integral (a : Vec d) : (∫ x, charT a x) = if a = 0 then 1 else 0 := by
  split_ifs with ha
  · simp [ha, char_zero]
  simp_rw [char_prod]
  rw [integral_fintype_prod_volume_eq_prod (fun i => ⇑(fourier (T := 1) (a i)))]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  change a i ≠ 0 at hi
  exact prod_eq_zero (mem_univ i) (by rw [orth, ite_eq_right hi])

lemma constant_coef (d D : ℕ) :
    (∑ p : Mode d D, coef p * if vec p = 0 then (1:ℂ) else 0) = 1 := by
  have h : (∫ x : Torus d, (box d D x : ℂ)) = 1 := by
    rw [integral_complex_ofReal, box_mass, Complex.ofReal_one]
  simp_rw [box_expand] at h
  rw [integral_finsetSum _ (fun _ _ => cint (by fun_prop))] at h
  simp_rw [integral_const_mul, char_integral] at h
  exact h

def density (b : Vec d) (D : ℕ) (x : Torus d) := ∫ t, box d D (x - orbit b t)

lemma density_nonneg (b : Vec d) (D : ℕ) (x : Torus d) : 0 ≤ density b D x :=
  integral_nonneg fun _ => box_pos _ _

lemma weighted (b : Vec d) (D : ℕ) (x : Torus d) (k : ℤ) :
    (∫ t, (box d D (x - orbit b t) : ℂ) * fourier k t) =
    ∑ p : Mode d D, coef p * charT (vec p) x * if dot (vec p) b = k then (1:ℂ) else 0 := by
  simp_rw [box_expand, Finset.sum_mul, char_shift, ← mul_assoc]
  rw [integral_finsetSum _ (fun _ _ => cint (by fun_prop))]
  apply sum_congr rfl
  intro p _
  rw [show (fun t : 𝕋 => coef p * charT (vec p) x * fourier (-dot (vec p) b) t * fourier k t)
      = fun t => coef p * charT (vec p) x * fourier (-dot (vec p) b + k) t by
        ext1 t; rw [fourier_add, mul_assoc], integral_const_mul, orth]
  simp [neg_add_eq_zero]

lemma density_expand (b : Vec d) (D : ℕ) (x : Torus d) :
    (density b D x : ℂ) =
    ∑ p : Mode d D, coef p * charT (vec p) x * if dot (vec p) b = 0 then (1:ℂ) else 0 := by
  simpa only [density, fourier_zero, mul_one, integral_complex_ofReal] using weighted b D x 0

lemma density_one {b : Vec d} {D : ℕ} (hf : FreeTo b D) (x : Torus d) : density b D x = 1 := by
  apply Complex.ofReal_injective
  rw [density_expand, Complex.ofReal_one]
  refine Eq.trans ?_ (constant_coef d D)
  apply sum_congr rfl
  intro p _
  by_cases hp : vec p = 0
  · simp [hp, dot, char_zero]
  · have hn : dot (vec p) b ≠ 0 := fun h => hp (hf _ (vec_le p) h)
    simp [hn, hp]

end Height.Work2
