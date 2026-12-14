module

public import LonelyRunner.SelbergNorm

@[expose] public section

namespace LonelyRunner

open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

private theorem moebius_sum (a : ℕ) : (∑ s ∈ a.divisors, (μ s:ℝ)) = if a=1 then 1 else 0 := by
  have H := congrArg (fun f : ArithmeticFunction ℤ => f a) ArithmeticFunction.moebius_mul_coe_zeta
  change (μ * (ArithmeticFunction.zeta:ArithmeticFunction ℤ)) a = (1:ArithmeticFunction ℤ) a at H
  rw [ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.one_apply] at H
  exact_mod_cast H

private theorem sum_squarefree_multiples (z r k : ℕ) (hk : k ∈ sieveSupport z) (hr : 0 < r) :
    (∑ d ∈ Finset.Ioc 0 z, if r ∣ d ∧ d ∣ k then (μ d:ℝ) else 0) = if r=k then (μ r:ℝ) else 0 := by
  classical
  have hkb := Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1
  have hsq := (Finset.mem_filter.mp hk).2
  by_cases h : r ∣ k
  · obtain ⟨a,rfl⟩ := h
    obtain ⟨hco,_,_⟩ := Nat.squarefree_mul_iff.mp hsq
    have ha : 0 < a := Nat.pos_of_mul_pos_left hkb.1
    rw [← Finset.sum_filter]
    have HB : (∑ d ∈ (Finset.Ioc 0 z).filter (fun d => r ∣ d ∧ d ∣ r*a), (μ d:ℝ)) =
        ∑ s ∈ a.divisors, (μ r:ℝ)*(μ s:ℝ) := by
      apply Finset.sum_bij' (fun d _ => d/r) (fun s _ => r*s)
      · intro d hd; obtain ⟨_,hrd,hdk⟩ := Finset.mem_filter.mp hd
        obtain ⟨s,rfl⟩ := hrd
        exact Nat.mem_divisors.mpr ⟨by simpa [Nat.mul_div_cancel_left _ hr] using (Nat.dvd_of_mul_dvd_mul_left hr hdk),ha.ne'⟩
      · intro s hs
        have hsa := Nat.dvd_of_mem_divisors hs
        have h := Nat.mul_dvd_mul_left r hsa
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.mul_pos hr (Nat.pos_of_mem_divisors hs),(Nat.le_of_dvd hkb.1 h).trans hkb.2⟩,
          Nat.dvd_mul_right _ _,h⟩
      · intro d hd; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2.1
      · intro s _; exact Nat.mul_div_cancel_left _ hr
      · intro d hd
        obtain ⟨_,hrd,hdk⟩ := Finset.mem_filter.mp hd
        obtain ⟨s,rfl⟩ := hrd
        rw [Nat.mul_div_cancel_left _ hr,ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
          (hco.coprime_dvd_right (Nat.dvd_of_mul_dvd_mul_left hr hdk)),Int.cast_mul]
    rw [HB,← Finset.mul_sum,moebius_sum]
    by_cases h : a = 1 <;> simp [h,hr.ne']
  · have H (d : ℕ) : ¬ (r ∣ d ∧ d ∣ k) := fun h' => h (h'.1.trans h'.2)
    simp [H,show r ≠ k from fun he => h (he ▸ dvd_rfl)]

/-- Dividing the coprime-factor weights by their index recovers the upper divisor transform. -/
theorem sieveWeight_div (z d : ℕ) (hd : 0 < d) :
    sieveWeight z d / (d:ℝ) =
      (∑ k ∈ sieveSupport z, if d ∣ k then (μ d:ℝ)/(k.totient:ℝ) else 0)/sieveDenom z := by
  classical
  by_cases hsq : Squarefree d
  · rw [sieveWeight,ite_eq_left hsq,div_right_comm,Finset.sum_div,← Finset.sum_filter]
    congr 1
    have hrow (s : ℕ) : sieveTerm z d s/(d:ℝ) =
        if d*s ≤ z ∧ d.Coprime s then (μ d:ℝ)/((d*s).totient:ℝ) else 0 := by
      unfold sieveTerm
      split_ifs with h
      · rw [Nat.totient_mul h.2,Nat.cast_mul]; field_simp [show (d:ℝ) ≠ 0 by exact_mod_cast hd.ne']
      · rw [zero_div]
    rw [Finset.sum_congr rfl fun s _ => hrow s,← Finset.sum_filter]
    apply Finset.sum_bij' (fun s _ => d*s) (fun k _ => k/d)
    · intro s hs
      obtain ⟨hs,hz,hco⟩ := Finset.mem_filter.mp hs
      obtain ⟨hs,hsq'⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.mul_pos hd (Finset.mem_Ioc.mp hs).1,hz⟩,
        Nat.squarefree_mul_iff.mpr ⟨hco,hsq,hsq'⟩⟩,Nat.dvd_mul_right _ _⟩
    · intro k hk
      obtain ⟨hk,⟨s,rfl⟩⟩ := Finset.mem_filter.mp hk
      rw [Nat.mul_div_cancel_left _ hd]
      obtain ⟨hk,hsq'⟩ := Finset.mem_filter.mp hk
      obtain ⟨hco,_,hs⟩ := Nat.squarefree_mul_iff.mp hsq'
      have H := Finset.mem_Ioc.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.pos_of_mul_pos_left H.1,
        (Nat.le_mul_of_pos_left _ hd).trans H.2⟩,hs⟩,H.2,hco⟩
    · intro s _; exact Nat.mul_div_cancel_left _ hd
    · intro k hk; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hk).2
    · intro s _; rfl
  · have hμ := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
    simp [sieveWeight,hsq,hμ]

/-- At every positive level the upper divisor transform is exactly diagonal. -/
theorem sieveWeight_inversion (z r : ℕ) (hr : 0 < r) :
    (∑ d ∈ Ioc 0 z, if r ∣ d then sieveWeight z d/d else 0) =
      if r ∈ sieveSupport z then (μ r:ℝ)/(r.totient:ℝ)/sieveDenom z else 0 := by
  classical
  let S := Ioc 0 z
  let Q := sieveSupport z
  have hrw (d : ℕ) (hd : d ∈ S) : (if r ∣ d then sieveWeight z d/d else 0) =
      (∑ k ∈ Q, (if r ∣ d ∧ d ∣ k then (μ d:ℝ) else 0)/(k.totient:ℝ))/sieveDenom z := by
    rw [sieveWeight_div z d (Finset.mem_Ioc.mp hd).1]
    by_cases h : r ∣ d <;> simp [Q,h,ite_div]
  have hcol (k : ℕ) (hk : k ∈ Q) :
      (∑ d ∈ S, (if r ∣ d ∧ d ∣ k then (μ d:ℝ) else 0)/(k.totient:ℝ)) =
      if k=r then (μ r:ℝ)/(r.totient:ℝ) else 0 := by
    rw [← Finset.sum_div,sum_squarefree_multiples _ _ _ hk hr]
    by_cases h : k=r
    · simp [h]
    · simp [h,Ne.symm h]
  change (∑ d ∈ S, _) = _
  rw [Finset.sum_congr rfl hrw,← Finset.sum_div,Finset.sum_comm,Finset.sum_congr rfl hcol]
  by_cases h : r ∈ Q <;> simp [Q] at h ⊢ <;> simp [h]

end LonelyRunner
