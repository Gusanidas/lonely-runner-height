module

public import Height.Assembly.Onset

@[expose] public section

/-! Accumulated complexity and the constants of §§5–6. All large inputs
are handled parametrically, including reciprocals which are integers. -/
namespace Height.Schedule

def initial (J X : ℕ) := (X ^ (128 ^ (dimension J + J + 1)))^5
def allowance (n X : ℕ) := X^6 + X^128 + Nat.clog 2 (6*n)
def operations (J X : ℕ) := 6*(X + dimension J + 1)

/-- The two kinds of updates to an integer bit budget. Ordinary steps
multiply the height and an elimination can additionally square it. -/
inductive Updates (n X start : ℕ) : ℕ → ℕ → ℕ → Prop
  | init {h : ℕ} (le : h ≤ start) : Updates n X start 0 0 h
  | ordinary {k e h h' : ℕ} (prev : Updates n X start k e h)
      (le : h' ≤ h + X^6) : Updates n X start (k+1) e h'
  | eliminate {k e h h' : ℕ} (prev : Updates n X start k e h)
      (le : h' ≤ 2*h + X^128 + Nat.clog 2 (6*n)) : Updates n X start (k+1) (e+1) h'

lemma Updates.bound {n X s k e h : ℕ} (u : Updates n X s k e h) :
    h ≤ 2^e * (s + k * allowance n X) := by
  induction u with
  | init le => simpa using le
  | @ordinary k e h h' _ le ih =>
    have hl : X^6 ≤ 2^e * allowance n X :=
      (show X^6 ≤ allowance n X by unfold allowance; omega).trans
        (Nat.le_mul_of_pos_left _ (by positivity))
    linarith only [le,ih,hl]
  | @eliminate k e h h' _ le ih =>
    have hl : X^128 + Nat.clog 2 (6*n) ≤ 2^(e+1) * allowance n X :=
      (show X^128 + Nat.clog 2 (6*n) ≤ allowance n X by unfold allowance; omega).trans
        (Nat.le_mul_of_pos_left _ (by positivity))
    rw [pow_succ 2 e] at hl ⊢
    linarith only [le,ih,hl]

lemma lg_six {K n : ℕ} (hn : 1 ≤ n) : Nat.clog 2 (6*n) ≤ scale K n := by
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  have h : 6*n ≤ (2*n)^32 := by
    calc
      _ ≤ (2*n)^3 := by
        have := Nat.le_self_pow (by decide : 3 ≠ 0) n
        rw [mul_pow]
        linarith
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  apply h.trans
  apply (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) (2*n)) 32).trans
  rw [← pow_mul, mul_comm (Nat.clog 2 (2*n))]
  exact Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)

lemma cap_power (J X : ℕ) : (Model.cap (beta J) J X)^6 = X^(degree J) := by
  rw [Model.cap,dim_eq,← pow_mul,degree,mul_comm _ 6]

lemma updates_bound {J K n k e h : ℕ} (a : Admissible J K) (hn : 1 ≤ n)
    (u : Updates n (scale K n) (initial J (scale K n)) k e h)
    (hk : k ≤ operations J (scale K n)) (he : e ≤ dimension J) : h ≤ bits J K n := by
  let X := scale K n
  let Z := Model.cap (beta J) J X
  have kx : K ≤ X := Nat.le_add_right _ _
  have xp : 36 ≤ X := (show 36 ≤ 2^32 by decide).trans (a.floor.trans kx)
  have k' : k ≤ 12*X := by
    have dr := a.room
    change k ≤ 6*(X + dimension J + 1) at hk
    omega
  have z128 : X^128 ≤ Z := by
    apply Nat.pow_le_pow_right (by omega)
    exact Nat.le_self_pow (by omega) _
  have z6 := (Nat.pow_le_pow_right (by omega : 0 < X) (by decide : 6 ≤ 128)).trans z128
  have xz := (Nat.le_self_pow (by decide : 128 ≠ 0) X).trans z128
  have az : allowance n X ≤ 3*Z := by
    have lg : Nat.clog 2 (6*n) ≤ X := lg_six hn
    unfold allowance
    omega
  have cost : k * allowance n X ≤ Z^5 := by
    calc
      _ ≤ 12*Z * (3*Z) := Nat.mul_le_mul (k'.trans (Nat.mul_le_mul_left _ xz)) az
      _ = 36 * Z^2 := by ring
      _ ≤ Z^3 * Z^2 := Nat.mul_le_mul_right _ ((xp.trans xz).trans
        (Nat.le_self_pow (by decide : 3 ≠ 0) _))
      _ = _ := by ring
  have zp : Z^5 ≤ Z^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have init : initial J (scale K n) = Z^5 := by
    unfold Z Model.cap
    rw [dim_eq]
    rfl
  apply u.bound.trans
  rw [init]
  calc
    2^e * (Z^5 + k * allowance n X) ≤ 2^(dimension J) * (2 * Z^6) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he) (by omega)
    _ = bits J K n := by
      unfold bits
      rw [pow_succ 2 (dimension J),mul_assoc,← cap_power]

/-- The integer reciprocals of u₀, ξ and ρ in the paper. -/
def A : ℕ := 2^9000
def invU (a : ℕ) := max (10*2^119) (10^6*a^4)
def invXi (u : ℕ) := 8*u^2
def invRho (u : ℕ) := 100 * invXi u * 2^(12*invXi u)
def rounds (u : ℕ) := 200000000 * invRho u
def base (a u : ℕ) :=
  max (max (max (2^32) (10^6*a)) (max (2^119) (invRho u)))
    (max (12*rounds u) (dimension (rounds u)+3))

def J₀ := rounds (invU A)
def K₀ := base A (invU A)
def N₀ := onset J₀ K₀

lemma admissible_of_pos (a u : ℕ) (hu : 0 < u) : Admissible (rounds u) (base a u) := by
  constructor
  · have xi : 1 ≤ invXi u := by unfold invXi; exact Nat.succ_le_of_lt (by positivity)
    have r : 100 ≤ invRho u := (Nat.le_mul_of_pos_right 100 xi).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
    unfold rounds
    omega
  · exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  · exact le_max_of_le_right (le_max_right _ _)
  · exact le_max_of_le_right (le_max_left _ _)

lemma standard : Admissible J₀ K₀ :=
  admissible_of_pos A (invU A)
    (lt_of_lt_of_le (by positivity : 0 < 10*2^119) (le_max_left _ _))

end Height.Schedule
