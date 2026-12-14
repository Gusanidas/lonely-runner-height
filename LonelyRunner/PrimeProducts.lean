module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset

namespace LonelyRunner

/-- The complete small-prime table for R3's cutoff 1270. -/
def smallPrimeTable : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
  43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101,
  103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
  173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239,
  241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
  317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397,
  401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467,
  479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569,
  571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643,
  647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733,
  739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823,
  827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911,
  919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009,
  1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091,
  1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187,
  1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259]

private def passesSmallDivisors (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 36).all (fun d => decide (d < 2 ∨ n ≤ d ∨ n % d ≠ 0))

private theorem passesSmallDivisors_iff {n : ℕ} (hn : n ≤ 1270) : passesSmallDivisors n = true ↔ n.Prime := by
  simp only [passesSmallDivisors,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  constructor
  · rintro ⟨hl,hd⟩; by_contra! h
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) h
    have hlt : n.minFac < 36 := by by_contra! hb; nlinarith [Nat.mul_self_le_mul_self hb]
    have he := hd n.minFac hlt
    have hm := Nat.minFac_prime (by omega : n ≠ 1)
    have htwo := hm.two_le
    have hproper := (Nat.not_prime_iff_minFac_lt hl).mp h
    have hmod := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
    omega
  · intro hp; refine ⟨hp.two_le,?_⟩; intro d _
    by_cases h : d ∣ n
    · rcases hp.eq_one_or_self_of_dvd d h with rfl | rfl <;> omega
    · exact Or.inr (Or.inr (fun hc => h (Nat.dvd_of_mod_eq_zero hc)))

set_option maxRecDepth 8192 in
private theorem smallPrimeTable_eq : smallPrimeTable = (List.range 1271).filter passesSmallDivisors := by decide +kernel

theorem mem_smallPrimeTable {p : ℕ} : p ∈ smallPrimeTable ↔ p ≤ 1270 ∧ p.Prime := by
  rw [smallPrimeTable_eq]; simp only [List.mem_filter,List.mem_range,Nat.lt_succ_iff]
  exact and_congr_right (fun h => passesSmallDivisors_iff h)

set_option maxRecDepth 8192 in
theorem smallPrimeTable_length : smallPrimeTable.length = 205 := by decide +kernel

private def small32 : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31}
private theorem small32_contains : ∀ p : Fin 33, p.val.Prime → p.val ∈ small32 := by decide +kernel

noncomputable def sieveFactor (p : ℕ) : ℝ := 1 + 1/((p:ℝ)*(p-1))

private theorem sieveFactor_one_le {p : ℕ} (hp : 2 ≤ p) : 1 ≤ sieveFactor p := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp
  unfold sieveFactor; have : 0 < (p:ℝ)*((p:ℝ)-1) := mul_pos (by linarith) (by linarith)
  linarith [one_div_pos.mpr this]

private theorem sieve_tail (k : ℕ) :
    ∏ j ∈ range k, sieveFactor (33+j) ≤ (1-1/(32+(k:ℝ)))*(32/31) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [prod_range_succ]
    have H := mul_le_mul_of_nonneg_right ih ((by norm_num : (0:ℝ) ≤ 1).trans (sieveFactor_one_le (p := 33+k) (by omega)))
    apply H.trans
    let x := 32+(k:ℝ)
    have hx : 0 < x := by dsimp [x]; positivity
    have he : (1-1/x)*(1+1/((x+1)*x)) = (1-1/(x+1))-1/(x^2*(x+1)) := by field_simp; ring
    have hf : sieveFactor (33+k) = 1+1/((x+1)*x) := by
      dsimp [sieveFactor,x]; push_cast; ring_nf
    rw [hf, mul_right_comm _ (32/31:ℝ), Nat.cast_succ,← add_assoc]
    change ((1-1/x)*(1+1/((x+1)*x)))*(32/31) ≤ (1-1/(x+1))*(32/31)
    rw [he]; apply mul_le_mul_of_nonneg_right _ (by norm_num); exact sub_le_self _ (by positivity)

/-- All finite Euler products used in the Selberg weight bound are strictly below two. -/
theorem sieve_euler_product_lt_two (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∏ p ∈ P, sieveFactor p < 2 := by
  let S := P.filter (· ≤ 32)
  let T := P.filter (fun p => ¬p ≤ 32)
  have hs : S ⊆ small32 := by
    intro p hp; have H := mem_filter.mp hp
    exact small32_contains ⟨p,by omega⟩ (hP p H.1)
  have hsmall : (∏ p ∈ S, sieveFactor p) ≤ ∏ p ∈ small32, sieveFactor p := by
    apply Finset.prod_le_prod_of_subset_of_one_le₀ hs (fun p hp => zero_le_one.trans (sieveFactor_one_le (hP p (mem_filter.mp hp).1).two_le))
    intro p hp _; apply sieveFactor_one_le
    simp only [small32,mem_insert,mem_singleton] at hp; omega
  let k := P.sup id + 1
  let U := (Finset.range k).image (fun j => 33+j)
  have hT : T ⊆ U := by
    intro p h; have H := mem_filter.mp h
    have hmax := Finset.le_sup (f := id) H.1
    exact mem_image.mpr ⟨p-33,mem_range.mpr (by dsimp [k]; change p ≤ P.sup id at hmax; omega),by omega⟩
  have hlarge : (∏ p ∈ T, sieveFactor p) ≤ 32/31 := by
    calc
      _ ≤ ∏ p ∈ U, sieveFactor p := by
        apply Finset.prod_le_prod_of_subset_of_one_le₀ hT (fun p hp => zero_le_one.trans (sieveFactor_one_le (hP p (mem_filter.mp hp).1).two_le))
        intro p hp _; obtain ⟨j,_,rfl⟩ := mem_image.mp hp; exact sieveFactor_one_le (by omega)
      _ = ∏ j ∈ range k, sieveFactor (33+j) := Finset.prod_image (fun _ _ _ _ h => by omega)
      _ ≤ _ := (sieve_tail k).trans (by
        have H : 0 < 1/(32+(k:ℝ)) := by positivity
        linarith)
  have h32 : (∏ p ∈ small32, sieveFactor p)*(32/31) < 2 := by norm_num [small32,sieveFactor]
  rw [← Finset.prod_filter_mul_prod_filter_not P (· ≤ 32)]
  apply lt_of_le_of_lt _ h32
  apply mul_le_mul hsmall hlarge
  · apply Finset.prod_nonneg; intro p hp; exact zero_le_one.trans (sieveFactor_one_le (hP p (mem_filter.mp hp).1).two_le)
  · apply Finset.prod_nonneg; intro p hp; apply zero_le_one.trans; apply sieveFactor_one_le
    simp only [small32,mem_insert,mem_singleton] at hp; omega

end LonelyRunner
