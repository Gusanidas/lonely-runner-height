module

public import LonelyRunner.EulerConstants

@[expose] public section

namespace LonelyRunner
open Finset

def dyadicRound : ℚ := 707106781187/10^12
def tailQ (s : ℕ) : ℚ := dyadicRound^s*(((s:ℚ)+1)/(1-dyadicRound)+dyadicRound/(1-dyadicRound)^2)

private theorem round_pos : (0:ℚ) < dyadicRound := by decide +kernel
private theorem round_lt : dyadicRound < 1 := by decide +kernel
private theorem round_sqrt : 1/Real.sqrt 2 ≤ (dyadicRound:ℝ) := by
  have H : (0:ℝ) < dyadicRound := by exact_mod_cast round_pos
  have hnum : 1 ≤ (2:ℝ)*(dyadicRound:ℝ)^2 := by norm_num [dyadicRound]
  apply (div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2))).mpr
  apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by norm_num)]; linarith

theorem dyadic_weight_le (s : ℕ) : 1/Real.sqrt ((2:ℝ)^s) ≤ (dyadicRound:ℝ)^s := by
  have hroot : Real.sqrt ((2:ℝ)^s)=(Real.sqrt 2)^s := by
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ,Real.sqrt_mul (by positivity),ih,pow_succ]
  rw [hroot,one_div,← inv_pow]
  simpa only [one_div] using pow_le_pow_left₀ (by positivity : 0 ≤ 1/Real.sqrt 2) round_sqrt s

private theorem telescopes (s : ℕ) : tailQ s-tailQ (s+1)=((s:ℚ)+1)*dyadicRound^s := by
  unfold tailQ; rw [pow_succ]; push_cast
  field_simp [sub_ne_zero.mpr round_lt.ne']; ring

private theorem geometric_mass (v n : ℕ) :
    (∑ j ∈ Finset.range n,(((v+j:ℕ):ℚ)+1)*dyadicRound^(v+j)) = tailQ v-tailQ (v+n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih,← telescopes]; have H : v+n.succ=v+n+1 := rfl; rw [H]; ring

/-- All dyadic numerator/denominator classes in any finite collection pay the geometric tail. -/
theorem dyadic_class_mass (A : Finset (ℕ × ℕ)) (v : ℕ) (hA : ∀ a ∈ A, v ≤ a.1+a.2) :
    (∑ a ∈ A,1/Real.sqrt ((2:ℝ)^(a.1+a.2))) ≤ (tailQ v:ℝ) := by
  let height (a : ℕ × ℕ) := a.1+a.2
  let N := A.sup height+1
  let idx (a : ℕ × ℕ) := height a-v
  have bound (a : ℕ × ℕ) (ha : a ∈ A) : idx a < N := by
    have H := Finset.le_sup (f := height) ha
    dsimp [idx,N]; omega
  have hcard (j : ℕ) : (A.filter (fun a => idx a=j)).card ≤ v+j+1 := by
    let T := A.filter (fun a => idx a=j)
    have H (a : ℕ × ℕ) (ha : a ∈ T) : a.1+a.2=v+j := by
      obtain ⟨hl,hr⟩ := Finset.mem_filter.mp ha
      have hh := hA _ hl; change a.1+a.2-v=j at hr; omega
    calc
      _ ≤ (Finset.range (v+j+1)).card := Finset.card_le_card_of_injOn Prod.fst
        (fun a ha => Finset.mem_range.mpr (by have := H a ha; omega))
        (fun a ha b hb he => Prod.ext he (by have ha' := H a ha; have hb' := H b hb; omega))
      _ = _ := Finset.card_range _
  have hn := (Rat.cast_le (K := ℝ)).mpr (show (0:ℚ) ≤ tailQ (v+N) by unfold tailQ; have := round_pos; have := round_lt; positivity)
  simp only [Rat.cast_zero] at hn
  have he := congrArg (fun q : ℚ => (q:ℝ)) (geometric_mass v N)
  simp only [Rat.cast_sum,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_pow,Rat.cast_natCast,Rat.cast_one] at he
  apply (Finset.sum_le_sum (fun a (_ : a ∈ A) => dyadic_weight_le (height a))).trans
  rw [← Finset.sum_fiberwise_of_maps_to (fun a ha => Finset.mem_range.mpr (bound a ha))]
  apply (Finset.sum_le_sum (g := fun j => (((v+j:ℕ):ℝ)+1)*(dyadicRound:ℝ)^(v+j)) ?_).trans (he.le.trans (sub_le_self _ hn))
  intro j _
  let T := A.filter (fun a => idx a=j)
  have H (a : ℕ × ℕ) (ha : a ∈ T) : height a=v+j := by
    obtain ⟨ha,hj⟩ := Finset.mem_filter.mp ha; have hh := hA _ ha; change height a-v=j at hj; change v ≤ height a at hh; omega
  change (∑ a ∈ T,(dyadicRound:ℝ)^(height a)) ≤ _
  rw [Finset.sum_congr rfl (fun a ha => congrArg ((dyadicRound:ℝ)^·) (H a ha)),Finset.sum_const,nsmul_eq_mul]
  have hpos : (0:ℝ) < dyadicRound := by exact_mod_cast round_pos
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard j) (pow_nonneg hpos.le _)

/-- Rounded coefficients of the second, third, and overflow terms of the graph bound. -/
theorem dyadic_costs : 1/Real.sqrt ((2:ℝ)^11) ≤ 22097087/10^9 ∧
    (tailQ 27:ℝ) ≤ 8963185/10^9 ∧
    (tailQ 53:ℝ)+1/Real.sqrt ((2:ℝ)^108)*4285100000000+109*(1/Real.sqrt ((2:ℝ)^107))*8129930 ≤ 239971/10^9 := by
  have h1 : dyadicRound^11 ≤ (22097087/10^9:ℚ) := by decide +kernel
  have h2 : tailQ 27 ≤ (8963185/10^9:ℚ) := by decide +kernel
  have h3 : tailQ 53+dyadicRound^108*4285100000000+109*dyadicRound^107*8129930 ≤ (239971/10^9:ℚ) := by decide +kernel
  have h1 := (Rat.cast_le (K := ℝ)).mpr h1; have h2 := (Rat.cast_le (K := ℝ)).mpr h2; have h3 := (Rat.cast_le (K := ℝ)).mpr h3
  simp only [Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_add] at h1 h2 h3
  exact ⟨(dyadic_weight_le 11).trans h1,h2,by linarith only [dyadic_weight_le 108,dyadic_weight_le 107,h3]⟩

end LonelyRunner
