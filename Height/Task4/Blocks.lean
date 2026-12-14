module

public import Height.Digits
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform simulation by independent bit blocks. The full cycles of the
remainder map give an injection into every fiber, including the empty product. -/
@[expose] public section
namespace Height.Work4
open Finset
noncomputable section

variable {ι : Type} [Fintype ι] {k n : ℕ}

def blockIndex (k : ℕ) : (Fin k → Bool) ≃ Fin (2^k) :=
  Fintype.equivFinOfCardEq (by simp)

variable (e : ι × Fin k ≃ Fin n) {q : ι → ℕ} (hp : ∀ i, 0 < q i)

def decode (b : Fin n → Bool) : Word q := fun i =>
  ⟨(blockIndex k (fun j => b (e (i,j)))).val % q i, Nat.mod_lt _ (hp i)⟩

def fiber (w : Word q) := univ.filter fun b => decode e hp b = w

@[simp] theorem mem_fiber {w : Word q} {b : Fin n → Bool} :
    b ∈ fiber e hp w ↔ decode e hp b = w := by simp [fiber]

omit [Fintype ι] in
theorem decode_eq {b c : Fin n → Bool} {i : ι}
    (h : ∀ j, b (e (i,j)) = c (e (i,j))) :
    decode e hp b i = decode e hp c i := by
  apply Fin.ext
  simp only [decode, funext h]

private def fullCycle (w : Word q) (a : Word fun i => 2^k / q i) (i : ι) : Fin (2^k) :=
  ⟨w i + (a i).val * q i, by
    calc
      _ < q i + (a i).val * q i := Nat.add_lt_add_right (w i).isLt _
      _ = ((a i).val + 1) * q i := by ring
      _ ≤ 2^k := (Nat.mul_le_mul_right _ (a i).isLt).trans (Nat.div_mul_le_self _ _)⟩

theorem full_cycles_le (w : Word q) :
    (∏ i, (2^k / q i)) ≤ (fiber e hp w).card := by
  classical
  let enc (a : Word fun i => 2^k / q i) (l : Fin n) : Bool :=
    (blockIndex k).symm (fullCycle w a (e.symm l).1) (e.symm l).2
  have hl (a : Word fun i => 2^k / q i) (i : ι) :
      blockIndex k (fun j => enc a (e (i,j))) = fullCycle w a i := by
    simp [enc]
  have hc : (∏ i, 2^k / q i) = (univ : Finset (Word fun i => 2^k / q i)).card := by
    simp [Word, Fintype.card_pi]
  rw [hc]
  refine card_le_card_of_injOn enc ?_ ?_
  · intro a _
    apply (mem_fiber e hp).mpr
    funext i
    apply Fin.ext
    simp only [decode, hl, fullCycle, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (w i).isLt]
  · intro a _ a' _ h
    funext i
    have heq := hl a i
    rw [h, hl] at heq
    have hh := congrArg Fin.val heq
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (hp i) (by simpa [fullCycle] using hh.symm))

private theorem product_bound {B R : ℕ} (hR : 0 < R) (hB : 4 * R * R ≤ B)
    (hi : Fintype.card ι ≤ R) (hq : ∀ i, 0 < q i ∧ q i ≤ R) :
    (3/4 : ℝ) * (B : ℝ) ^ Fintype.card ι ≤
      (∏ i, (q i : ℝ)) * (∏ i, ((B / q i : ℕ) : ℝ)) := by
  have hr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hb : (4 : ℝ) * R * R ≤ B := by exact_mod_cast hB
  have hb' : (R : ℝ) ≤ B := by nlinarith
  have hb0 : (0 : ℝ) < B := by linarith
  have hd : (Fintype.card ι : ℝ) ≤ R := by exact_mod_cast hi
  have h1 : (R : ℝ) / B ≤ 1 := (div_le_one hb0).mpr hb'
  have ha : (3/4 : ℝ) ≤ (1 + -((R : ℝ) / B)) ^ Fintype.card ι := by
    apply le_trans _ (one_add_mul_le_pow (by linarith) _)
    have : (Fintype.card ι : ℝ) * (R / (B : ℝ)) ≤ 1 / 4 := by
      rw [← mul_div_assoc, div_le_iff₀ hb0]
      nlinarith
    linarith
  calc
    _ ≤ (1 + -((R : ℝ) / B)) ^ Fintype.card ι * (B : ℝ) ^ Fintype.card ι :=
      mul_le_mul_of_nonneg_right ha (by positivity)
    _ = ∏ _i : ι, ((B : ℝ) - R) := by
      rw [← mul_pow, prod_const, card_univ, add_mul, one_mul, neg_mul,
        div_mul_cancel₀ _ hb0.ne', sub_eq_add_neg]
    _ ≤ _ := by
      rw [← prod_mul_distrib]
      apply prod_le_prod₀ (fun _ _ => sub_nonneg.mpr hb')
      intro i _
      have hm := (Nat.mod_lt B (hq i).1).le.trans (hq i).2
      have he : B ≤ q i * (B / q i) + R := by
        have := Nat.mod_add_div B (q i)
        omega
      exact sub_le_iff_le_add.mpr (by exact_mod_cast he)

theorem domination [DecidableEq ι] {x : ℕ} (e : ι × Fin (4*x) ≃ Fin n)
    (hx : 1 ≤ x) (hi : Fintype.card ι ≤ 2^x) (hu : ∀ i, q i ≤ 2^x) (w : Word q) :
    (3/4 : ℝ) * Fintype.card (Fin n → Bool) ≤
      (Fintype.card (Word q) : ℝ) * (fiber e hp w).card := by
  have hn : n = Fintype.card ι * (4*x) := by
    simpa using (Fintype.card_congr e).symm
  have hB : 4 * 2^x * 2^x ≤ 2^(4*x) := by
    rw [show 4 = 2^2 by rfl, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hcard : Fintype.card (Fin n → Bool) = (2^(4*x))^Fintype.card ι := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hn, mul_comm, pow_mul]
  rw [hcard, Nat.cast_pow]
  refine (product_bound (by positivity) hB hi (fun i => ⟨hp i, hu i⟩)).trans ?_
  have hw : Fintype.card (Word q) = ∏ i, q i := by simp [Word, Fintype.card_pi]
  rw [hw, Nat.cast_prod]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Nat.cast_prod]
  exact_mod_cast full_cycles_le e hp w

end
end Height.Work4
