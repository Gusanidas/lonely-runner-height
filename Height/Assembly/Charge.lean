module

public import Height.Round2
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! The divisor selection of §6 by maximizing the logarithmic gain from
denominators already cleared. The pair count includes both orders and the diagonal. -/
namespace Height.Translation
open Finset Real
noncomputable section

variable {m : ℕ}

def residual (D q : ℕ) : ℕ := q / Nat.gcd q D

lemma residual_pos {q : ℕ} (D : ℕ) (hq : 0 < q) : 0 < residual D q :=
  Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left D hq)

lemma residual_lcm {q : ℕ} (D : ℕ) (hq : 0 < q) :
    residual D q * D = Nat.lcm q D := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left D hq)
  rw [← mul_assoc, residual, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), Nat.gcd_mul_lcm]

private def gain (q : Fin m → ℕ) (h : ℝ) (D : ℕ) :=
  (∑ i, log (Nat.gcd (q i) D:ℝ)) - h * log D

private lemma increment {q p D : ℕ} (hq : 0 < q) (hp : p.Prime) :
    log (Nat.gcd q D:ℝ) + (if p ∣ residual D q then log p else 0) ≤
      log (Nat.gcd q (p*D):ℝ) := by
  have g := Nat.gcd_pos_of_pos_left D hq
  have g' := Nat.gcd_pos_of_pos_left (p*D) hq
  have pp := hp.pos
  split
  next hd =>
    have dq : Nat.gcd q D * p ∣ q :=
      (mul_dvd_mul_left _ hd).trans (by rw [residual,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)])
    have dd : Nat.gcd q D * p ∣ p*D := by
      rw [mul_comm p]
      exact mul_dvd_mul_right (Nat.gcd_dvd_right q D) p
    rw [← log_mul (by positivity) (by positivity),← Nat.cast_mul]
    exact log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_of_dvd g' (Nat.dvd_gcd dq dd)))
  next =>
    rw [add_zero]
    exact log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_of_dvd g'
      (Nat.gcd_dvd_gcd_of_dvd_right q (dvd_mul_left _ _))))

private lemma select {M : ℕ} (q : Fin m → ℕ) (hm : 0 < M) (hq : ∀ i, 0 < q i)
    (div : ∀ i, q i ∣ M) {h : ℝ} (hh : 0 < h) :
    ∃ D ∈ M.divisors, h * log D ≤ ∑ i, log (Nat.gcd (q i) D:ℝ) ∧
      ∀ p : ℕ, p.Prime → ((univ.filter fun i => p ∣ residual D (q i)).card:ℝ) ≤ h := by
  obtain ⟨D,hd,hmax⟩ := M.divisors.exists_max_image (gain q h)
    ⟨1,Nat.one_mem_divisors.mpr hm.ne'⟩
  have dv := (Nat.mem_divisors.mp hd).1
  have dp := Nat.pos_of_dvd_of_pos dv hm
  refine ⟨D,hd,?_,?_⟩
  · have low := hmax 1 (Nat.one_mem_divisors.mpr hm.ne')
    simpa [gain, sub_nonneg] using low
  intro p hp
  let S := univ.filter fun i => p ∣ residual D (q i)
  by_cases sn : S.Nonempty
  · obtain ⟨i,hi⟩ := sn
    have pd : p*D ∣ M := by
      apply (mul_dvd_mul_right (mem_filter.mp hi).2 D).trans
      rw [residual_lcm D (hq i)]
      exact Nat.lcm_dvd (div i) dv
    have best := hmax (p*D) (Nat.mem_divisors.mpr ⟨pd,hm.ne'⟩)
    have pp := hp.pos
    unfold gain at best
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)] at best
    have inc := sum_le_sum (s := univ) fun j _ => increment (D := D) (hq j) hp
    rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at inc
    apply le_of_mul_le_mul_right _ (log_pos
      (by exact_mod_cast hp.one_lt : 1 < (p:ℝ)))
    linarith only [inc,best]
  · change (S.card:ℝ) ≤ h
    rw [not_nonempty_iff_eq_empty.mp sn,card_empty,Nat.cast_zero]
    exact hh.le

private lemma prime_card {r : ℕ} (hr : 0 < r) :
    (r.primeFactors.card:ℝ) * log 2 ≤ log r := by
  have h : 2^r.primeFactors.card ≤ r := by
    apply le_trans _ (Nat.le_of_dvd hr (Nat.prod_primeFactors_dvd r))
    simpa using (Finset.prod_le_prod (s := r.primeFactors) (f := fun _ => 2) (g := id)
      (fun _ hi => (Nat.prime_of_mem_primeFactors hi).two_le))
  rw [← log_pow, ← Nat.cast_ofNat (n := 2), ← Nat.cast_pow]
  exact log_le_log (by positivity) (Nat.cast_le.mpr h)

private lemma neighbors (r : Fin m → ℕ) (hr : ∀ i, 0 < r i) {h : ℝ}
    (light : ∀ p : ℕ, p.Prime → ((univ.filter fun i => p ∣ r i).card:ℝ) ≤ h) (i : Fin m) :
    ((univ.filter fun j => 1 < Nat.gcd (r i) (r j)).card:ℝ) ≤
      ((r i).primeFactors.card:ℝ)*h := by
  let A (p : ℕ) := univ.filter fun j => p ∣ r j
  have sub : (univ.filter fun j => 1 < Nat.gcd (r i) (r j)) ⊆ (r i).primeFactors.biUnion A := by
    intro j hj
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (mem_filter.mp hj).2.ne'
    exact mem_biUnion.mpr ⟨p,Nat.mem_primeFactors.mpr
      ⟨hp,d.trans (Nat.gcd_dvd_left _ _),(hr i).ne'⟩,
      mem_filter.mpr ⟨mem_univ _,d.trans (Nat.gcd_dvd_right _ _)⟩⟩
  apply (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)).trans
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun p hp => light p (Nat.prime_of_mem_primeFactors hp)

/-- Both bounds in (charge), with log H instead of log (2H). No rounding
loss in the number of prime factors, including when 0 < h < 1. -/
theorem charge {M H : ℕ} (q : Fin m → ℕ) (hm : 0 < M) (hq : ∀ i, 0 < q i)
    (div : ∀ i, q i ∣ M) (cap : ∀ i, q i ≤ H) {h : ℝ} (hh : 0 < h) :
    ∃ D : ℕ, 0 < D ∧ D ∣ M ∧ h * log D ≤ (m:ℝ) * log H ∧
      (pairs (fun i => residual D (q i)):ℝ) * log 2 ≤ (m:ℝ) * h * log H := by
  obtain ⟨D,hd,small,light⟩ := select q hm hq div hh
  have dv := (Nat.mem_divisors.mp hd).1
  refine ⟨D,Nat.pos_of_dvd_of_pos dv hm,dv,?_,?_⟩
  · apply small.trans
    have c : (m:ℝ)*log H = ∑ _i : Fin m, log H := by simp
    rw [c]
    apply sum_le_sum
    intro i _
    exact log_le_log (Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left _ (hq i)))
      (Nat.cast_le.mpr ((Nat.le_of_dvd (hq i) (Nat.gcd_dvd_left _ _)).trans (cap i)))
  let r := fun i => residual D (q i)
  have hr (i) : 0 < r i := residual_pos D (hq i)
  have eq : pairs r = ∑ i, (univ.filter fun j => 1 < Nat.gcd (r i) (r j)).card := by
    simp only [pairs,card_filter,Fintype.sum_prod_type]
  have c : (m:ℝ)*h*log H = ∑ _i : Fin m, h*log H := by simp [mul_assoc]
  rw [eq,Nat.cast_sum,Finset.sum_mul,c]
  apply sum_le_sum
  intro i _
  apply (mul_le_mul_of_nonneg_right (neighbors r hr light i) (by positivity : 0 ≤ log 2)).trans
  rw [mul_comm _ h,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((prime_card (hr i)).trans
    (log_le_log (Nat.cast_pos.mpr (hr i))
      (Nat.cast_le.mpr ((Nat.div_le_self _ _).trans (cap i))))) hh.le

end
end Height.Translation
