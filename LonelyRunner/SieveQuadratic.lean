module

public import LonelyRunner.PrimePacking
public import Mathlib.Data.Nat.Totient

@[expose] public section

namespace LonelyRunner

open Finset

/-- The diagonal of the divisor quadratic form is indexed by the common divisors. -/
theorem divisor_quadratic_form (z : ℕ) (w : ℕ → ℝ) :
    (∑ d ∈ Ioc 0 z, ∑ e ∈ Ioc 0 z, w d*w e/(Nat.lcm d e:ℝ)) =
    ∑ r ∈ Ioc 0 z, (r.totient:ℝ)*(∑ d ∈ Ioc 0 z, if r ∣ d then w d/d else 0)^2 := by
  classical
  let S := Ioc 0 z
  let f (r d : ℕ) := if r ∣ d then w d/d else 0
  have hentry (d : ℕ) (hd : d ∈ S) (e : ℕ) (he : e ∈ S) :
      w d*w e/(Nat.lcm d e:ℝ) = ∑ r ∈ S, (r.totient:ℝ)*f r d*f r e := by
    have H := Finset.mem_Ioc.mp hd
    have J := Finset.mem_Ioc.mp he
    have hg : 0 < d.gcd e := Nat.gcd_pos_of_pos_left _ H.1
    have hl : 0 < d.lcm e := Nat.lcm_pos H.1 J.1
    have hset : S.filter (fun r => r ∣ d.gcd e) = (d.gcd e).divisors := by
      ext r; simp only [S,Finset.mem_filter,Finset.mem_Ioc,Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,hg.ne'⟩,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hg,(Nat.le_of_dvd hg h.1).trans ((Nat.gcd_le_left _ H.1).trans H.2)⟩,h.1⟩⟩
    have hterm (r : ℕ) : (r.totient:ℝ)*f r d*f r e =
        if r ∣ d.gcd e then (r.totient:ℝ)*(w d/d*(w e/e)) else 0 := by
      by_cases h : r ∣ d <;> by_cases j : r ∣ e <;> simp [f,Nat.dvd_gcd_iff,h,j,mul_assoc]
    rw [Finset.sum_congr rfl (fun r _ => hterm r),← Finset.sum_filter,hset,← Finset.sum_mul,← Nat.cast_sum,Nat.sum_totient]
    have hprod : (d.gcd e:ℝ)*(d.lcm e:ℝ) = (d:ℝ)*e := by exact_mod_cast Nat.gcd_mul_lcm d e
    field_simp [show (d:ℝ) ≠ 0 by exact_mod_cast H.1.ne',show (e:ℝ) ≠ 0 by exact_mod_cast J.1.ne',
      show (d.lcm e:ℝ) ≠ 0 by exact_mod_cast hl.ne']
    linear_combination -(w d*w e)*hprod
  have hdiag (r : ℕ) : (r.totient:ℝ)*(∑ d ∈ S, f r d)^2 = ∑ d ∈ S, ∑ e ∈ S, (r.totient:ℝ)*f r d*f r e := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
  change (∑ d ∈ S, ∑ e ∈ S, _) = ∑ r ∈ S, (r.totient:ℝ)*(∑ d ∈ S,f r d)^2
  calc
    _ = ∑ d ∈ S, ∑ e ∈ S, ∑ r ∈ S, (r.totient:ℝ)*f r d*f r e :=
      Finset.sum_congr rfl (fun d hd => Finset.sum_congr rfl (hentry d hd))
    _ = ∑ d ∈ S, ∑ r ∈ S, ∑ e ∈ S, (r.totient:ℝ)*f r d*f r e := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ r ∈ S, ∑ d ∈ S, ∑ e ∈ S, (r.totient:ℝ)*f r d*f r e := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun r _ => (hdiag r).symm

/-- Any normalized, finitely supported real divisor weight majorizes the rough count by
its main quadratic form and the square of its absolute norm. -/
theorem rough_sieve_quadratic (z M X : ℕ) (hz : 0 < z) (hzM : z ≤ M) (w : ℕ → ℝ) (hw : w 1 = 1) :
    ((roughUpTo M X).card:ℝ) ≤
      X*(∑ d ∈ Ioc 0 z, ∑ e ∈ Ioc 0 z, w d*w e/(Nat.lcm d e:ℝ)) + (∑ d ∈ Ioc 0 z, |w d|)^2 := by
  classical
  let S := Ioc 0 z
  let A := Ioc 0 X
  let f (n d : ℕ) := if d ∣ n then w d else 0
  have hA : roughUpTo M X ⊆ A := by intro n hn; have h := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1; exact Finset.mem_Ioc.mpr h
  have hsingle (n : ℕ) (hn : n ∈ roughUpTo M X) : ∑ d ∈ S, f n d = 1 := by
    have hh := Finset.mem_filter.mp hn
    have hn0 := (Finset.mem_Ioc.mp (hA hn)).1
    rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_Ioc.mpr ⟨by decide,hz⟩)]
    · simpa [f] using hw
    · intro d hd hne; apply ite_eq_right
      intro hdn
      have hmin := Nat.minFac_prime hne
      have hbad := hh.2 d.minFac (Nat.mem_primeFactors.mpr ⟨hmin,(Nat.minFac_dvd d).trans hdn,hn0.ne'⟩)
      have hd' := Finset.mem_Ioc.mp hd
      exact hbad.not_ge (((Nat.minFac_le hd'.1).trans hd'.2).trans hzM)
  have hc : ((roughUpTo M X).card:ℝ) ≤ ∑ n ∈ A, (∑ d ∈ S,f n d)^2 := by
    calc
      _ = ∑ n ∈ roughUpTo M X, (∑ d ∈ S,f n d)^2 := by
        rw [Finset.sum_congr rfl (fun n hn => congrArg (·^2) (hsingle n hn))]; simp
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => sq_nonneg _)
  have hpair (d e : ℕ) : (∑ n ∈ A, f n d*f n e) = ((X/(d.lcm e):ℕ):ℝ)*(w d*w e) := by
    have hrow (n : ℕ) : f n d*f n e = if Nat.lcm d e ∣ n then w d*w e else 0 := by
      simp [f,Nat.lcm_dvd_iff]; split_ifs <;> simp_all
    rw [Finset.sum_congr rfl (fun n _ => hrow n),← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div]
  have hceil (d e : ℕ) (hd : d ∈ S) (he : e ∈ S) :
      ((X/(d.lcm e):ℕ):ℝ)*(w d*w e) ≤ X*(w d*w e/(d.lcm e:ℝ)) + |w d| * |w e| := by
    let l := d.lcm e
    have hl : 0 < l := Nat.lcm_pos (Finset.mem_Ioc.mp hd).1 (Finset.mem_Ioc.mp he).1
    have hl' : (0:ℝ) < l := by exact_mod_cast hl
    have hlo : (↑(X/l):ℝ) ≤ X/(l:ℝ) := (le_div_iff₀ hl').mpr (by exact_mod_cast Nat.div_mul_le_self X l)
    have hhi : X/(l:ℝ) < (↑(X/l):ℝ)+1 := (div_lt_iff₀ hl').mpr (by rw [mul_comm]; exact_mod_cast Nat.lt_mul_div_succ X hl)
    have habs : |((↑(X/l):ℝ) - X/(l:ℝ))| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    have Herr := (le_abs_self (((↑(X/l):ℝ)-X/(l:ℝ))*(w d*w e))).trans (by
      simp only [abs_mul]; exact mul_le_of_le_one_left (by positivity) habs)
    change (↑(X/l):ℝ)*(w d*w e) ≤ X*(w d*w e/(l:ℝ)) + |w d| * |w e|
    linear_combination Herr
  have hswitch : (∑ n ∈ A, (∑ d ∈ S,f n d)^2) = ∑ d ∈ S, ∑ e ∈ S, (∑ n ∈ A, f n d*f n e) := by
    simp only [sq,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro d _
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => mul_comm _ _))
  rw [hswitch] at hc
  change _ ≤ (X:ℝ)*(∑ d ∈ S, ∑ e ∈ S, w d*w e/(d.lcm e:ℝ)) + (∑ d ∈ S,|w d|)^2
  calc
    _ ≤ _ := hc
    _ ≤ ∑ d ∈ S, ∑ e ∈ S, (X*(w d*w e/(d.lcm e:ℝ)) + |w d| * |w e|) := by
      exact Finset.sum_le_sum (fun d hd => Finset.sum_le_sum (fun e he => (hpair d e).le.trans (hceil d e hd he)))
    _ = _ := by
      simp only [sq,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => mul_comm _ _))

end LonelyRunner
