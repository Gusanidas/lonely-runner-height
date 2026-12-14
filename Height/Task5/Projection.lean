module

public import Height.Round2
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic

/-! Integer projections for finite families of pairwise transverse directions. -/

public section
namespace Height.Work5

open Finset Polynomial Filter

variable {d : ℕ}

/-- A nonzero integer direction gives a nonzero polynomial on the moment curve. -/
private lemma moment_ne_zero {a : Vec d} (ha : a ≠ 0) :
    (∑ i : Fin d, monomial (i : ℕ) (a i) : ℤ[X]) ≠ 0 := by
  intro h
  apply ha
  funext j
  have hcoeff := congrArg (fun P : ℤ[X] => P.coeff (j : ℕ)) h
  rw [finsetSum_coeff, coeff_zero, sum_eq_single j] at hcoeff
  · simpa using hcoeff
  · intro i _ hij
    exact coeff_monomial_of_ne _ (fun he => hij (Fin.ext he.symm))
  · simp

private lemma avoid_kernels {ι : Type*} [Fintype ι] (a : ι → Vec d)
    (ha : ∀ i, a i ≠ 0) : ∃ u : Vec d, ∀ i, dot (a i) u ≠ 0 := by
  classical
  let P (j : ι) : ℤ[X] := ∑ i : Fin d, monomial (i : ℕ) (a j i)
  let Q := ∏ j : ι, P j
  have hQ : Q ≠ 0 := prod_ne_zero_iff.mpr fun j _ => moment_ne_zero (ha j)
  obtain ⟨t, ht⟩ := exists_eval_ne_zero_of_natDegree_lt_card Q hQ (by simp)
  refine ⟨fun i => t ^ (i : ℕ), fun j => ?_⟩
  rw [show Q.eval t = ∏ j : ι, (P j).eval t from eval_prod univ P t] at ht
  have h := prod_ne_zero_iff.mp ht j (mem_univ j)
  simpa [P, dot, eval_finsetSum, eval_monomial] using h

/-- Two integer test vectors suffice for a finite family of nonzero pairwise
transverse directions. The first vector alone is nonzero in every direction. -/
theorem integer_projection {ι : Type*} [Fintype ι] (a : ι → Vec d)
    (ha : ∀ i, a i ≠ 0) (hpair : ∀ i j, i ≠ j → transverse (a i) (a j)) :
    ∃ u v : Vec d, (∀ i, dot (a i) u ≠ 0) ∧
      (∀ i j, i ≠ j → dot (a i) u * dot (a j) v - dot (a j) u * dot (a i) v ≠ 0) := by
  classical
  obtain ⟨u, hu⟩ := avoid_kernels a ha
  let J := {ij : ι × ι // ij.1 ≠ ij.2}
  let c (ij : J) : Vec d :=
    fun k => dot (a ij.val.1) u * a ij.val.2 k - dot (a ij.val.2) u * a ij.val.1 k
  have hc (ij : J) : c ij ≠ 0 := by
    let i := ij.val.1
    let j := ij.val.2
    obtain ⟨k, l, hkl⟩ := hpair i j ij.property
    intro h
    have hk : dot (a i) u * a j k - dot (a j) u * a i k = 0 := congrFun h k
    have hl : dot (a i) u * a j l - dot (a j) u * a i l = 0 := congrFun h l
    have hz : dot (a i) u * (a i k * a j l - a i l * a j k) = 0 := by
      linear_combination a i k * hl - a i l * hk
    exact (mul_ne_zero (hu i) (sub_ne_zero.mpr hkl)) hz
  obtain ⟨v, hv⟩ := avoid_kernels c hc
  refine ⟨u, v, hu, fun i j hij => ?_⟩
  have h := hv ⟨(i, j), hij⟩
  simpa [dot, c, sub_mul, mul_assoc, sum_sub_distrib, mul_sum] using h

private lemma eventually_cast_ne_zero {n : ℤ} (hn : n ≠ 0) :
    ∀ᶠ p : ℕ in atTop, (n : ZMod p) ≠ 0 := by
  filter_upwards [eventually_gt_atTop n.natAbs] with p hp hz
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp hz
  have hd' : p ∣ n.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
  exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd')

/-- A fixed integer projection retains its nonzero first coordinates and
nonzero minors modulo every sufficiently large modulus. -/
theorem eventually_projected {ι : Type*} [Finite ι] (a : ι → Vec d) (u v : Vec d)
    (hu : ∀ i, dot (a i) u ≠ 0)
    (hpair : ∀ i j, i ≠ j →
      dot (a i) u * dot (a j) v - dot (a j) u * dot (a i) v ≠ 0) :
    ∀ᶠ p : ℕ in atTop,
      (∀ i, (dot (a i) u : ZMod p) ≠ 0) ∧
      (∀ i j, i ≠ j →
        (dot (a i) u : ZMod p) * (dot (a j) v : ZMod p) -
        (dot (a j) u : ZMod p) * (dot (a i) v : ZMod p) ≠ 0) := by
  refine (eventually_all.mpr fun i => eventually_cast_ne_zero (hu i)).and ?_
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ h => (h hij).elim
  · simpa only [Int.cast_sub, Int.cast_mul] using
      (eventually_cast_ne_zero (hpair i j hij)).mono (fun _ h _ => h)

end Height.Work5
