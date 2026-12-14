module

public import Height.Task2.Smooth
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
Dilation reduces both measures to the least period. Its maximal prime powers
provide alphabets of size at most Q. All bounds on the number of digits use
integer powers throughout.
-/

@[expose] public section
noncomputable section
namespace Height.Work2
open MeasureTheory Finset Real
open scoped ComplexConjugate
local notation "𝕋" => UnitAddCircle

variable {d m M x Q n : ℕ} {R : Fin m → Row d}

def period (R : Fin m → Row d) := univ.lcm fun j => (R j).q
def extra (R : Fin m → Row d) := univ.filter fun j => (R j).q ≠ 1

lemma divides_period (R : Fin m → Row d) (j : Fin m) : (R j).q ∣ period R :=
  dvd_lcm (mem_univ _)

lemma lcm_pos (R : Fin m → Row d) (s : Finset (Fin m)) :
    0 < s.lcm (fun j => (R j).q) := by
  rw [Nat.pos_iff_ne_zero, ne_eq, Finset.lcm_eq_zero_iff]
  exact fun ⟨i, _, h⟩ => (R i).pos.ne' h

lemma period_pos (R : Fin m → Row d) : 0 < period R := lcm_pos R _

lemma change_period (b : Vec d) (μ : ℝ) (hM : 0 < M) (hr : ∀ j, (R j).q ∣ M)
    (h : close b (period R) R μ) : close b M R μ := by
  obtain ⟨k, hk⟩ : period R ∣ M := lcm_dvd fun j _ => hr j
  have hk' : (k : ℤ) ≠ 0 := by
    exact_mod_cast (show k ≠ 0 by intro he; simp [he] at hk; omega)
  have he (r : Row d) (hd : r.q ∣ period R) (z : Torus d) :
      phase M r z = phase (period R) r ((k:ℤ) • z) := by
    rw [phase, phase, hk, Nat.mul_comm, Nat.mul_div_assoc _ hd, mul_smul,
      smul_comm k, Finset.smul_sum]
    simp only [Pi.smul_apply, natCast_zsmul, smul_comm k]
  have hS : formalSet M R = (fun z => (k:ℤ) • z) ⁻¹' formalSet (period R) R := by
    ext z
    exact forall_congr' fun j => by rw [he _ (divides_period R j)]
  have hA : actualSet b M R = (fun t => (k:ℤ) • t) ⁻¹' actualSet b (period R) R := by
    unfold actualSet
    rw [hS, Set.preimage_preimage, Set.preimage_preimage]
    congr 1
    funext t i
    exact smul_comm (k:ℤ) (b i) t
  unfold close
  rw [hS, hA, (Measure.measurePreserving_zsmul volume hk').measureReal_preimage
    (actual_meas _ _ _).nullMeasurableSet, (Measure.measurePreserving_zsmul volume hk').measureReal_preimage
    (formal_meas _ _).nullMeasurableSet]
  exact h

abbrev PrimeIdx (M : ℕ) := ↥M.primeFactors
abbrev Digit (d M : ℕ) := Fin d × PrimeIdx M
def alph (i : Digit d M) := i.2.val ^ M.factorization i.2.val

lemma alph_pos (i : Digit d M) : 0 < alph i :=
  pow_pos (Nat.mem_primeFactors.mp i.2.property).1.pos _

lemma alph_dvd (i : Digit d M) : alph i ∣ M := by
  obtain ⟨hp, _, hm⟩ := Nat.mem_primeFactors.mp i.2.property
  exact (hp.pow_dvd_iff_le_factorization hm).mpr le_rfl

lemma factor_bound (hQ : 1 ≤ Q) (hq : ∀ j, (R j).q ≤ Q) (p : ℕ) (hp : p.Prime)
    (s : Finset (Fin m)) : p ^ (s.lcm fun j => (R j).q).factorization p ≤ Q := by
  induction s using Finset.induction_on with
  | empty => simpa using hQ
  | @insert j s _ ih =>
    rw [lcm_insert]
    change p ^ ((R j).q.lcm (s.lcm fun k => (R k).q)).factorization p ≤ Q
    rw [Nat.factorization_lcm (R j).pos.ne' (lcm_pos R _).ne', Finsupp.sup_apply]
    rcases le_total ((R j).q.factorization p) ((s.lcm fun k => (R k).q).factorization p) with h|h
    · rwa [sup_eq_right.mpr h]
    rw [sup_eq_left.mpr h]
    exact (Nat.le_of_dvd (R j).pos ((hp.pow_dvd_iff_le_factorization (R j).pos.ne').mpr
      le_rfl)).trans (hq j)

lemma alph_le (hQ : 1 ≤ Q) (hq : ∀ j, (R j).q ≤ Q) (i : Digit d (period R)) : alph i ≤ Q :=
  factor_bound hQ hq _ (Nat.mem_primeFactors.mp i.2.property).1 univ

lemma count_primes {a : ℕ} (ha : 0 < a) (h : a ≤ 2^x) : a.primeFactors.card ≤ x := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = ∏ _p ∈ a.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ a.primeFactors, p := Finset.prod_le_prod fun _ hp =>
      (Nat.mem_primeFactors.mp hp).1.two_le
    _ ≤ _ := (Nat.le_of_dvd ha (Nat.prod_primeFactors_dvd _)).trans h

lemma period_count (hq : ∀ j, (R j).q ≤ 2^x) :
    (period R).primeFactors.card ≤ x * (extra R).card := by
  apply count_primes (period_pos R)
  have hd : period R ∣ ∏ j ∈ extra R, (R j).q := by
    apply Finset.lcm_dvd
    intro j _
    by_cases h : (R j).q = 1
    · simp [h]
    exact dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_univ _, h⟩)
  refine (Nat.le_of_dvd (prod_pos (fun j _ => (R j).pos)) hd).trans ?_
  rw [pow_mul, ← prod_const]
  exact Finset.prod_le_prod fun j _ => hq j

lemma budget (hx : 2^32 ≤ x) (hn : (2*n)^32 ≤ 2^x) :
    x * (x * (5*n)) ≤ 2^x ∧ 5*n+1 ≤ 2^x := by
  have h₀ (k : ℕ) (hk : 8 ≤ k) : 4 * (k+1) ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  have hx' : x ≤ 2^(x/4) := le_trans (by omega) (h₀ (x/4) (by omega))
  have hn' : n ≤ 2^(x/4) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 32 ≠ 0)).mp
    rw [← pow_mul]
    exact (Nat.pow_le_pow_left (by omega : n ≤ 2*n) 32).trans
      (hn.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have h5 : 5 ≤ 2^(x/4) := (show 5 ≤ x by omega).trans hx'
  have hl : x * (x * (5*n)) ≤ 2^x := by
    calc
      _ ≤ 2^(x/4) * (2^(x/4) * (2^(x/4) * 2^(x/4))) := by gcongr
      _ ≤ _ := by rw [← pow_add, ← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨hl, ?_⟩
  by_cases hn0 : n = 0
  · simpa [hn0] using (show 1 ≤ 2^x from Nat.one_le_pow _ _ (by decide))
  refine le_trans ?_ hl
  have h : 2 ≤ x := by omega
  have h' : 5*n ≤ x * (5*n) := Nat.le_mul_of_pos_left _ (by omega)
  exact le_trans (by omega : 5*n+1 ≤ 2 * (x * (5*n))) (Nat.mul_le_mul_right _ h)

lemma digit_count (hx : 2^32 ≤ x) (hd : d ≤ x) (hn : (2*n)^32 ≤ 2^x)
    (hq : ∀ j, (R j).q ≤ 2^x) (hc : (extra R).card ≤ 5*n) :
    Fintype.card (Digit d (period R)) ≤ 2^x := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  exact (Nat.mul_le_mul hd ((period_count hq).trans (Nat.mul_le_mul_left _ hc))).trans
    (budget hx hn).1

end Height.Work2
