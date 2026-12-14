module

public import LonelyRunner.PrimePacking

@[expose] public section

namespace LonelyRunner

/-- An integer is either stripped by a divisor in the prescribed band or has a small
divisor whose complementary factor is rough. -/
theorem exists_strip_divisor (L M : ℕ) (hL : 0 < L) (hLM : L^2 ≤ M) :
    ∀ n : ℕ, 0 < n → (∃ h, h ∣ n ∧ L < h ∧ h ≤ M) ∨
      ∃ h, h ∣ n ∧ 0 < h ∧ h ≤ L ∧ ∀ p ∈ (n/h).primeFactors,M < p := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h : ∀ p ∈ n.primeFactors,M < p
    · exact .inr ⟨1,one_dvd _,by decide,hL,by simpa using h⟩
    push Not at h
    obtain ⟨p,hp,hpM⟩ := h
    obtain ⟨hprime,hpn,_⟩ := Nat.mem_primeFactors.mp hp
    by_cases hbig : L < p
    · exact .inl ⟨p,hpn,hbig,hpM⟩
    obtain ⟨m,hm⟩ := hpn
    have hm0 : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ hn)
    have hmn : m < n := by rw [hm]; simpa using Nat.mul_lt_mul_of_pos_right hprime.one_lt hm0
    rcases ih m hmn hm0 with ⟨d,hd,hld,hdM⟩ | ⟨d,hd,hd0,hdL,hr⟩
    · exact .inl ⟨d,hd.trans (hm ▸ Nat.dvd_mul_left m p),hld,hdM⟩
    · have hdiv : p*d ∣ n := hm ▸ Nat.mul_dvd_mul_left p hd
      by_cases hpd : L < p*d
      · exact .inl ⟨p*d,hdiv,hpd,(Nat.mul_le_mul (by omega : p ≤ L) hdL).trans (by simpa [sq] using hLM)⟩
      · refine .inr ⟨p*d,hdiv,Nat.mul_pos hprime.pos hd0,by omega,?_⟩
        rw [hm,Nat.mul_div_mul_left _ _ hprime.pos]; exact hr

/-- Height of the ratio of two positive integers after cancellation. -/
def ratioHeight (a b : ℕ) := max (a/a.gcd b) (b/a.gcd b)

/-- Height of the quotient of two fractions, represented by numerator/denominator pairs. -/
def quotientHeight (x y : ℕ × ℕ) := ratioHeight (x.1*y.2) (y.1*x.2)

theorem ratioHeight_le (a b : ℕ) : ratioHeight a b ≤ max a b := by
  unfold ratioHeight; exact max_le_max (Nat.div_le_self _ _) (Nat.div_le_self _ _)

theorem ratioHeight_cancel {k : ℕ} (hk : 0 < k) (a b : ℕ) : ratioHeight (k*a) (k*b) = ratioHeight a b := by
  simp only [ratioHeight,Nat.gcd_mul_left,Nat.mul_div_mul_left _ _ hk]

/-- Equal images after removing bounded divisors force a bounded fraction height. -/
theorem quotientHeight_stripped {a b d e f g : ℕ} (ha : 0 < a) (hb : 0 < b) :
    quotientHeight (a*d,b*e) (a*f,b*g) ≤ max (d*g) (f*e) := by
  unfold quotientHeight
  change ratioHeight (a*d*(b*g)) (a*f*(b*e)) ≤ _
  rw [show a*d*(b*g)=a*b*(d*g) by ring,show a*f*(b*e)=a*b*(f*e) by ring,ratioHeight_cancel (Nat.mul_pos ha hb)]
  exact ratioHeight_le _ _

end LonelyRunner
