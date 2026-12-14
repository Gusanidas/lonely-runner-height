module

public import Height.Assembly.Charge
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! A common power-of-two version of the two divisor choices. -/
namespace Height.Translation
open Real

/-- Use a bit bound L on the individual denominators and a budget B ≥ 1/δ.
The same choice works for the initial model and every nonempty deficit stage.
The list of rows can be empty. -/
theorem dyadic_charge {m M k L B : ℕ} (q : Fin m → ℕ)
    (hm : 0 < M) (hq : ∀ i, 0 < q i) (div : ∀ i, q i ∣ M)
    (cap : ∀ i, q i ≤ 2^L) (hp : 0 < k) (mk : m ≤ k) (lp : 0 < L)
    {δ : ℝ} (dp : 0 < δ) (bd : 1 ≤ δ * B) :
    ∃ D : ℕ, 0 < D ∧ D ∣ M ∧ D ≤ 2^(B*L^2) ∧
      (pairs (fun i => residual D (q i)):ℝ) ≤ δ * (k:ℝ)^2 := by
  let h := δ * k / L
  have hpos : 0 < h := by unfold h; positivity
  obtain ⟨D,pos,dv,cost,err⟩ := charge q hm hq div cap hpos
  have log2 : 0 < log 2 := log_pos (by norm_num)
  have upper : (m:ℝ) ≤ k := by exact_mod_cast mk
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at cost err
  refine ⟨D,pos,dv,?_,?_⟩
  · suffices (D:ℝ) ≤ (2:ℝ)^(B*L^2) by exact_mod_cast this
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,Nat.cast_mul,Nat.cast_pow]
    apply le_of_mul_le_mul_left _ hpos
    calc
      _ ≤ (m:ℝ) * (L * log 2) := cost
      _ ≤ (k:ℝ) * (L * log 2) := mul_le_mul_of_nonneg_right upper (by positivity)
      _ ≤ δ * B * ((k:ℝ) * (L * log 2)) := le_mul_of_one_le_left (by positivity) bd
      _ = _ := by unfold h; field_simp
  · apply le_of_mul_le_mul_right _ log2
    apply err.trans
    calc
      _ ≤ (k:ℝ) * h * (L * log 2) := by gcongr
      _ = _ := by unfold h; field_simp

/-- For an ordinary update use L = 25⌈lg n⌉ and B = X.
The resulting bit cost is at most X³, which also fits the X⁴ allowance. -/
theorem ordinary_charge {m M k n X : ℕ} (q : Fin m → ℕ)
    (hm : 0 < M) (hq : ∀ i, 0 < q i) (div : ∀ i, q i ∣ M)
    (cap : ∀ i, q i ≤ n^25) (hp : 0 < k) (mk : m ≤ k)
    (hn : 2 ≤ n) (hx : 32 * Nat.clog 2 (2*n) ≤ X)
    {δ : ℝ} (dp : 0 < δ) (bd : 1 ≤ δ * X) :
    ∃ D : ℕ, 0 < D ∧ D ∣ M ∧ D ≤ 2^(X^3) ∧
      (pairs (fun i => residual D (q i)):ℝ) ≤ δ * (k:ℝ)^2 := by
  let L := 25 * Nat.clog 2 n
  have lp : 0 < L := Nat.mul_pos (by decide) (Nat.clog_pos (by decide) (by omega))
  have le : L ≤ X := by
    have := Nat.clog_mono_right 2 (show n ≤ 2*n by omega)
    unfold L
    omega
  have bound (i : Fin m) : q i ≤ 2^L := by
    apply (cap i).trans
    rw [show L = Nat.clog 2 n * 25 by unfold L; omega,pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) n) _
  obtain ⟨D,pos,dv,cost,err⟩ := dyadic_charge q hm hq div bound hp mk lp dp bd
  refine ⟨D,pos,dv,cost.trans (Nat.pow_le_pow_right (by decide) ?_),err⟩
  calc
    X * L^2 ≤ X * X^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 2)
    _ = X^3 := by ring

end Height.Translation
