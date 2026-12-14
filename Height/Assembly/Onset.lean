module

public import Height.Assembly.Descent
public import Height.Round2
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

/-! Effective onset. All comparisons controlling the large exponents use
natural numbers. No evaluation of the tower or real logarithms is needed. -/
namespace Height.Schedule

def dimension (J : ℕ) := 720000 + J * (72*J)
def degree (J : ℕ) := 6 * 128 ^ (dimension J + J + 1)
def scale (K n : ℕ) := K + 32 * Nat.clog 2 (2*n)
def startPower (J K : ℕ) :=
  max (max (10*K) (4*(dimension J+1))) (max (64*degree J^2) growthStart)
def onset (J K : ℕ) := 2 ^ startPower J K
def bits (J K n : ℕ) := 2^(dimension J+1) * (scale K n)^(degree J)

structure Admissible (J K : ℕ) : Prop where
  many : 10^10 ≤ J
  floor : 2^32 ≤ K
  room : dimension J + 3 ≤ K
  slack : 12*J ≤ K

lemma growth (J K : ℕ) : growthStart ≤ onset J K := by
  have h : growthStart ≤ startPower J K := le_max_of_le_right (le_max_right _ _)
  exact h.trans (Nat.lt_two_pow_self.le)

private lemma double_square (k : ℕ) (hk : 8 ≤ k) : 64*(k+1)^2 ≤ 2^(2*k) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    rw [mul_add, mul_one, pow_add]
    apply le_trans _ (Nat.mul_le_mul_right (2^2) ih)
    nlinarith

/-- Integer form of the last logarithmic comparison in (6.6). -/
lemma absorb {t D E X : ℕ} (hd : 4*(D+1) ≤ t) (he : 64*E^2 ≤ t)
    (ep : 1 ≤ E) (hx : X ≤ 64*t) : (2^(D+1)*X^E)^2 ≤ 2^t := by
  let k := Nat.sqrt t
  have hk : 8*E ≤ k := Nat.le_sqrt.mpr (by nlinarith)
  have ht : k*k ≤ t := Nat.sqrt_le t
  have hu : t < (k+1)*(k+1) := Nat.lt_succ_sqrt t
  have h1 : X ≤ 2^(2*k) :=
    hx.trans ((Nat.mul_le_mul_left 64 (by rw [pow_two]; exact hu.le)).trans
      (double_square k (by omega)))
  have h2 : 8*k*E ≤ t := by
    have h := Nat.mul_le_mul_left k hk
    nlinarith
  calc
    _ ≤ (2^(D+1) * (2^(2*k))^E)^2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 E)) 2
    _ = 2 ^ ((D+1+2*k*E)*2) := by rw [← pow_mul,← pow_add,← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)

lemma count {J K n : ℕ} (h : onset J K ≤ n+1) : K^4 ≤ n := by
  have hk : 10*K ≤ startPower J K := le_max_of_le_left (le_max_left _ _)
  have h' : K^4 < 2 ^ startPower J K := by
    calc
      _ < (2^K)^4 := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)
      _ = 2^(K*4) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.le_of_lt_succ (h'.trans_le h)

lemma bits_sq {J K n : ℕ} (a : Admissible J K) (h : onset J K ≤ n+1) :
    bits J K n ^ 2 ≤ n+1 := by
  let t := Nat.log 2 (n+1)
  have ht : startPower J K ≤ t := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr h
  unfold startPower at ht
  simp only [max_le_iff] at ht
  have hi : n+1 < 2^(t+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hl : Nat.clog 2 (2*n) ≤ t+2 := by
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    rw [show t+2=t+1+1 by omega, pow_succ]
    omega
  have sk : scale K n ≤ 64*t := by
    unfold scale
    have := a.floor
    omega
  exact (absorb ht.1.2 ht.2.1 (by unfold degree; exact Nat.succ_le_of_lt (by positivity)) sk).trans
    (Nat.pow_log_le_self 2 (by omega))

lemma bits_sqrt {J K n : ℕ} (a : Admissible J K) (h : onset J K ≤ n+1) :
    (bits J K n:ℝ) ≤ Real.sqrt ((n+1:ℕ):ℝ) :=
  Real.le_sqrt_of_sq_le (by exact_mod_cast bits_sq a h)

noncomputable def beta (J : ℕ) : ℝ := 1/J

lemma dim_eq (J : ℕ) : Model.dim (beta J) J = dimension J := by
  have m : 72 / beta J = ((72*J:ℕ):ℝ) := by
    simp [beta]
  rw [Model.dim,m,Nat.ceil_natCast,dimension]

lemma params {J K n : ℕ} (a : Admissible J K) (h : K^4 ≤ n) :
    Model.Params n (scale K n) J (beta J) := by
  have hj := a.many
  have hj' : (10:ℝ)^10 ≤ J := by exact_mod_cast hj
  have jp : (0:ℝ) < J := by linarith
  have kn : K ≤ n := (Nat.le_self_pow (by decide : 4 ≠ 0) K).trans h
  have kx : K ≤ scale K n := Nat.le_add_right _ _
  have jx := a.slack.trans kx
  have jn := a.slack.trans kn
  refine ⟨by unfold beta; positivity,?_,?_,a.floor.trans kx,?_,?_,?_,a.floor.trans kn,?_⟩
  · unfold Model.eta beta
    field_simp
    linarith
  · rw [beta,one_div,inv_mul_cancel₀ jp.ne']
  · apply (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) (2*n)) 32).trans
    rw [← pow_mul, mul_comm (Nat.clog 2 (2*n))]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
  · rw [dim_eq]
    exact a.room.trans kx
  · rw [beta,one_div,inv_mul_eq_div,le_div_iff₀ jp]
    exact_mod_cast jx
  · rw [beta,one_div,inv_mul_eq_div,le_div_iff₀ jp,one_mul]
    exact_mod_cast (show J ≤ n by omega)

end Height.Schedule
