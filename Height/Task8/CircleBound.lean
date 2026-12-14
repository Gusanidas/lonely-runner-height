module

public import Height.Task8.OverlapSum
public import Height.Task8.CenterCount

@[expose] public section
namespace Height.Work8

open Finset MeasureTheory Set
open scoped Classical
noncomputable section

/-- Bound the average overlap on a common shift grid, excluding the
    compatible residues. -/
lemma shifted_circle_average {N M c d r : ℕ} [NeZero M] [NeZero c] [NeZero d]
    (hN : 4 ≤ N) (hr : r ∣ M) (hfreq : M.gcd (c.lcm d) = M / r) :
    (∑ z : ZMod M, if ZMod.castHom hr (ZMod r) z ≠ 0 then
      volume.real (shiftedCirclePair N (c : ℤ) (d : ℤ) (ZMod.toAddCircle z)) else 0) / M ≤
        (2 / (N : ℝ))^2 := by
  let l := c.lcm d
  let T := l.lcm M
  let A := T/c
  let B := T/d
  let C := T/M
  have hc := NeZero.pos c
  have hd := NeZero.pos d
  have hM := NeZero.pos M
  have hl : 0 < l := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hc.ne' hd.ne')
  have hT : 0 < T := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hl.ne' hM.ne')
  have hcl : c ∣ l := Nat.dvd_lcm_left ..
  have hdl : d ∣ l := Nat.dvd_lcm_right ..
  have hlT : l ∣ T := Nat.dvd_lcm_left ..
  have hcT := hcl.trans hlT
  have hdT := hdl.trans hlT
  have hMT : M ∣ T := Nat.dvd_lcm_right ..
  have hA : c*A = T := Nat.mul_div_cancel' hcT
  have hB : d*B = T := Nat.mul_div_cancel' hdT
  have hC : M*C = T := Nat.mul_div_cancel' hMT
  have hB' : 0 < B := Nat.div_pos (Nat.le_of_dvd hT hdT) hd
  have hm : B ∣ T := ⟨d, hB.symm.trans (Nat.mul_comm _ _)⟩
  have : NeZero B := ⟨hB'.ne'⟩
  have hTr : T = l * r := by
    have hm' : 0 < M/r := Nat.div_pos (Nat.le_of_dvd hM hr) (Nat.pos_of_dvd_of_pos hr hM)
    apply Nat.eq_of_mul_eq_mul_left hm'
    calc
      (M/r)*T = M*l := by
        rw [← hfreq, show T = M.lcm l from Nat.lcm_comm l M]
        exact Nat.gcd_mul_lcm M l
      _ = (M/r)*(l*r) := by
        rw [mul_comm l r, ← mul_assoc, Nat.div_mul_cancel hr]
  have hCr : C.Coprime r := by
    have h := reciprocal_indices_coprime (a := l) (b := M) (c := 1) hl hM (by decide)
    simp only [Nat.lcm_one_right, Nat.div_one] at h
    have he : T/l = r := by simpa [hTr] using Nat.mul_div_cancel_left r hl
    have hdiv : T/l ∣ T := Nat.div_dvd_of_dvd hlT
    rw [Nat.gcd_eq_left hdiv, he] at h
    exact h
  have hAr : r ∣ A := ⟨l/c, by simp [A, hTr, Nat.mul_comm l r, Nat.mul_div_assoc _ hcl]⟩
  have hBr : r ∣ B := ⟨l/d, by simp [B, hTr, Nat.mul_comm l r, Nat.mul_div_assoc _ hdl]⟩
  have hAc : B ∣ c*A := by simpa only [hA] using hm
  have hCM : B ∣ M*C := by simpa only [hC] using hm
  let φ : ZMod c × ZMod M →+ ZMod B :=
    (scaleRead c B A hAc).comp (AddMonoidHom.fst _ _) +
      (scaleRead M B C hCM).comp (AddMonoidHom.snd _ _)
  have hφ : Function.Surjective φ := two_coefficients_surjective hAc hCM
    (reciprocal_indices_coprime hc hd hM)
  let good (p : ZMod c × ZMod M) := ZMod.castHom hr (ZMod r) p.2 ≠ 0
  let idx (p : ZMod c × ZMod M) (j : ℤ) := (B : ℤ)*j - (A : ℤ)*p.1.val - (C : ℤ)*p.2.val
  have hidx (p : ZMod c × ZMod M) (j : ℤ) : φ p = -(idx p j : ZMod B) := by
    obtain ⟨i,z⟩ := p
    change scaleRead c B A hAc i + scaleRead M B C hCM z = _
    rw [← ZMod.natCast_zmod_val i, ← ZMod.natCast_zmod_val z, scaleRead_natCast, scaleRead_natCast]
    simp only [idx, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
      zero_sub, neg_sub, ZMod.val_natCast_of_lt i.val_lt, ZMod.val_natCast_of_lt z.val_lt]
    ring
  have hzero (p : ZMod c × ZMod M) (hp : good p) (j : ℤ) : idx p j ≠ 0 := by
    intro hz
    have hAr' : (r : ℤ) ∣ (A : ℤ) * p.1.val := by exact_mod_cast hAr.mul_right p.1.val
    have hBr' : (r : ℤ) ∣ (B : ℤ) * j := dvd_mul_of_dvd_left (by exact_mod_cast hBr) _
    have hdz : (r : ℤ) ∣ (C : ℤ) * p.2.val := by
      unfold idx at hz
      rw [show (C : ℤ) * p.2.val = (B : ℤ)*j - (A : ℤ)*p.1.val by linarith]
      exact dvd_sub hBr' hAr'
    have hn : r ∣ C * p.2.val := by exact_mod_cast hdz
    have hdv : r ∣ p.2.val := hCr.symm.dvd_of_dvd_mul_left hn
    exact hp (by rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]; exact hdv)
  let δ : ℝ := 1/N
  let a : ℝ := δ/c
  let b : ℝ := δ/d
  let w (n : ℤ) := overlap a b (n / (T : ℝ))
  let U := (3 : ℤ) * d + 2
  let J (_ : ZMod c × ZMod M) := Finset.Icc (-U) U
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : 0 ≤ a := by dsimp [a, δ]; positivity
  have hb : 0 ≤ b := by dsimp [b, δ]; positivity
  have hδ : δ ≤ 1/4 := by dsimp [δ]; rw [div_le_iff₀ (by linarith : (0 : ℝ) < N)]; linarith
  have ha' : a ≤ 1/4 := by dsimp [a]; rw [div_le_iff₀ (by positivity : (0 : ℝ) < c)]; linarith
  have hJ (z : ZMod M) (i : ZMod c) (j : ℤ) :
      (Set.Icc (-a) a ∩ liftedArc δ d ((d : ℝ) * (i.val / (c : ℝ) + z.val / M)) j).Nonempty →
        j ∈ J (i,z) := by
    rintro ⟨t, ht, ht'⟩
    have hz1 : (z.val : ℝ) / M < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast z.val_lt)
    have hi1 : (i.val : ℝ) / c < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast i.val_lt)
    have ht0 : -(1/4 : ℝ) ≤ t := (neg_le_neg ha').trans ht.1
    have ht1 : t ≤ 1/4 := ht.2.trans ha'
    simp only [liftedArc, Set.mem_Icc, ← sub_div, ← add_div, div_le_iff₀ (by positivity : (0 : ℝ) < d),
      le_div_iff₀ (by positivity : (0 : ℝ) < d)] at ht'
    have hsum : 0 ≤ (i.val : ℝ) / c + (z.val : ℝ) / M := by positivity
    have htLo : (-(U : ℤ) : ℝ) ≤ j := by
      dsimp [U]
      push_cast
      nlinarith [ht'.2, mul_nonneg (by positivity : (0 : ℝ) ≤ d) hsum,
        mul_nonneg (by positivity : (0 : ℝ) ≤ d) (show 0 ≤ t + 1/4 by linarith)]
    have htHi : (j : ℝ) ≤ U := by
      dsimp [U]
      push_cast
      nlinarith [ht'.1, mul_nonneg (by positivity : (0 : ℝ) ≤ d)
        (show 0 ≤ 2 - ((i.val : ℝ) / c + (z.val : ℝ) / M) by linarith),
        mul_nonneg (by positivity : (0 : ℝ) ≤ d) (show 0 ≤ 1/4 - t by linarith)]
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast htLo, by exact_mod_cast htHi⟩
  have he (p : ZMod c × ZMod M) (j : ℤ) :
      (j : ℝ) / d - (p.1.val / (c : ℝ) + p.2.val / M) = (idx p j : ℝ) / T := by
    have hA' : (c : ℝ) * (A : ℝ) = T := by exact_mod_cast hA
    have hB' : (d : ℝ) * (B : ℝ) = T := by exact_mod_cast hB
    have hC' : (M : ℝ) * (C : ℝ) = T := by exact_mod_cast hC
    have hTre : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
    simp only [idx, Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_div, ← sub_sub]
    have hdiv (p E : ℕ) (hp : 0 < p) (hE : (p : ℝ) * (E : ℝ) = T) (x : ℝ) :
        (E : ℝ) * x / T = x / p := by
      have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
      apply (div_eq_div_iff hTre hp').mpr
      linear_combination x * hE
    rw [hdiv d B hd hB', hdiv c A hc hA', hdiv M C hM hC']
  have hcirc (z : ZMod M) :
      volume.real (shiftedCirclePair N (c : ℤ) (d : ℤ) (ZMod.toAddCircle z)) =
      ∑ i : ZMod c, ∑ j ∈ J (i,z), w (idx (i,z) j) := by
    rw [ZMod.toAddCircle_apply, circle_overlap_sum hN _ (fun i => J (i,z)) (hJ z)]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [he (i,z) j]
  let L := (univ : Finset (ZMod c × ZMod M)).sup (fun p => (J p).sup fun j => (idx p j).natAbs)
  have hbound (p : ZMod c × ZMod M) (hp : good p) (j : ℤ) (hj : j ∈ J p) :
      idx p j ≠ 0 ∧ (idx p j).natAbs ≤ L :=
    ⟨hzero p hp j, (le_sup (f := fun j => (idx p j).natAbs) hj).trans
      (le_sup (f := fun p => (J p).sup fun j => (idx p j).natAbs) (mem_univ p))⟩
  have hinj (p : ZMod c × ZMod M) : Function.Injective (idx p) := by
    intro j k h
    dsimp [idx] at h
    apply mul_left_cancel₀ (a := (B : ℤ)) (by exact_mod_cast hB'.ne')
    linarith
  have hcharge := finite_center_charge φ hφ good J idx L w (fun n => le_max_left 0 _)
    (fun n => by simp [w, neg_div, overlap_even]) hinj hbound hidx
  have hsum :
      ∑ z : ZMod M, (if good (0,z) then ∑ i : ZMod c, ∑ j ∈ J (i,z), w (idx (i,z) j) else 0) =
        ∑ p : ZMod c × ZMod M, if good p then ∑ j ∈ J p, w (idx p j) else 0 := by
    rw [Fintype.sum_prod_type (fun p : ZMod c × ZMod M =>
      if good p then ∑ j ∈ J p, w (idx p j) else 0), sum_comm]
    apply sum_congr rfl
    intro z _
    by_cases h : good (0,z)
    · have h' (i : ZMod c) : good (i,z) := h
      simp only [h, h', ite_true]
    · have h' (i : ZMod c) : ¬good (i,z) := h
      simp only [h, h', ite_false, sum_const_zero]
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hsample := overlap_positive_samples ha hb (one_div_nonneg.mpr hT'.le) L
  have hsam : (2 : ℝ) * ∑ j ∈ range L, w ((j : ℤ) + 1) ≤ 4*a*b*T := by
    have hS : (∑ j ∈ range L, w ((j : ℤ) + 1)) =
        ∑ j ∈ range L, overlap a b (((j + 1 : ℕ) : ℝ) * (1 / T)) := by
      apply sum_congr rfl
      intro j _
      change overlap a b (((j : ℤ) + 1 : ℤ) / (T : ℝ)) = _
      push_cast
      rw [div_eq_mul_one_div]
    rw [hS]
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hT'] at hsample
    simp only [one_div]
    linarith only [hsample]
  have hbound' : (∑ p : ZMod c × ZMod M, if good p then ∑ j ∈ J p, w (idx p j) else 0) ≤
      (c : ℝ) * M / B * (4*a*b*T) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul] at hcharge
    convert hcharge.trans (mul_le_mul_of_nonneg_left hsam (by positivity)) using 1
    apply sum_congr rfl
    intro p _
    by_cases hp : good p <;> simp [hp]
  simp_rw [hcirc]
  change (∑ z : ZMod M, if good (0,z) then _ else 0) / (M : ℝ) ≤ _
  rw [hsum]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < M)).mpr
  refine hbound'.trans_eq ?_
  have hBc : (B : ℝ) ≠ 0 := by exact_mod_cast hB'.ne'
  have hBf : (d : ℝ) * B = T := by exact_mod_cast hB
  rw [← hBf]
  dsimp [a, b, δ]
  field_simp
  ring

theorem circle_charge_bound {N M q r : ℕ} [NeZero M] [NeZero q] [NeZero r]
    (k l : ℤ) (hN : 4 ≤ N) (hq : q ∣ M) (hr : r ∣ M)
    (hk : 0 < k) (hl : l ≠ 0) (hqc : q.Coprime k.natAbs) (hrc : r.Coprime l.natAbs) :
    circleCharge N M q r k l ≤ (2 / (N : ℝ))^2 := by
  let c := (M/q)*k.natAbs
  let d := (M/r)*l.natAbs
  have hc : 0 < c := Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hq)
    (NeZero.pos q)) (Int.natAbs_pos.mpr hk.ne')
  have hd : 0 < d := Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hr)
    (NeZero.pos r)) (Int.natAbs_pos.mpr hl)
  have : NeZero c := ⟨hc.ne'⟩
  have : NeZero d := ⟨hd.ne'⟩
  have hcf : ((M / q : ℕ) : ℤ) * k = (c : ℤ) := by
    simp [c, Int.natAbs_of_nonneg hk.le]
  have hset (s : UnitAddCircle) :
      shiftedCirclePair N (c : ℤ) (((M / r : ℕ) : ℤ) * l) s =
        shiftedCirclePair N (c : ℤ) (d : ℤ) s := by
    rcases Int.natAbs_eq l with h | h
    · nth_rw 1 [h]
      rfl
    · ext t
      simp only [shiftedCirclePair, Set.mem_ofPred_eq, Model.block]
      rw [show ((M / r : ℕ) : ℤ) * l = -(d : ℤ) by
        nth_rw 1 [h]
        push_cast [d]
        ring, neg_smul, norm_neg]
  rw [circleCharge_difference_average hq hr, hcf]
  simp_rw [hset]
  exact shifted_circle_average hN ((Nat.gcd_dvd_left q r).trans hq)
    (gcd_lcm_frequencies (NeZero.pos M) (Int.natAbs_pos.mpr hk.ne') (Int.natAbs_pos.mpr hl)
      hq hr hqc hrc)

end
end Height.Work8
