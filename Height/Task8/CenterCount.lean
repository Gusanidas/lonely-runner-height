module

public import Height.Task8.ResiduePairs

@[expose] public section
namespace Height.Work8

open Finset
open scoped Classical
noncomputable section

variable {n K : ℕ}

/-- Multiply the integer representative of a residue by a coefficient whose
    product with the source period vanishes in the target modulus. -/
def scaleRead (n K c : ℕ) (h : K ∣ n*c) : ZMod n →+ ZMod K :=
  ZMod.lift n ⟨AddMonoidHom.mk' (fun x : ℤ => (x : ZMod K) * c) (by simp [add_mul]),
    by rw [AddMonoidHom.mk'_apply, Int.cast_natCast, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
       exact h⟩

lemma scaleRead_intCast (c : ℕ) (h : K ∣ n*c) (x : ℤ) :
    scaleRead n K c h (x : ZMod n) = (x : ZMod K) * c := by
  rw [scaleRead, ZMod.lift_coe]
  rfl

lemma scaleRead_natCast (c : ℕ) (h : K ∣ n*c) (x : ℕ) :
    scaleRead n K c h (x : ZMod n) = (x : ZMod K) * c := by
  simpa only [Int.cast_natCast] using scaleRead_intCast c h (x : ℤ)

/-- A linear readout of two residues has uniform fibres when its two
    coefficients and the target modulus have joint gcd one. -/
lemma two_coefficients_surjective {a b c e K : ℕ}
    (ha : K ∣ a*c) (hb : K ∣ b*e) (hc : K.Coprime (c.gcd e)) :
    Function.Surjective
      ((scaleRead a K c ha).comp (AddMonoidHom.fst (ZMod a) (ZMod b)) +
        (scaleRead b K e hb).comp (AddMonoidHom.snd (ZMod a) (ZMod b))) := by
  intro z
  obtain ⟨s,rfl⟩ := ZMod.intCast_surjective z
  have h1 : (c : ZMod K) * (c.gcdA e : ZMod K) + (e : ZMod K) *
      (c.gcdB e : ZMod K) = (c.gcd e : ZMod K) := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using
      (congrArg (fun x : ℤ => (x : ZMod K)) (Nat.gcd_eq_gcd_ab c e)).symm
  have h2 : (c.gcd e : ZMod K) * (K.gcdB (c.gcd e) : ZMod K) = 1 := by
    have h := congrArg (fun x : ℤ => (x : ZMod K)) (Nat.gcd_eq_gcd_ab K (c.gcd e))
    simpa [show K.gcd (c.gcd e) = 1 from hc] using h.symm
  let f := K.gcdB (c.gcd e) * s
  refine ⟨⟨(↑(c.gcdA e * f) : ZMod a), (↑(c.gcdB e * f) : ZMod b)⟩, ?_⟩
  change scaleRead a K c ha (↑(c.gcdA e * f) : ZMod a) +
    scaleRead b K e hb (↑(c.gcdB e * f) : ZMod b) = (s : ZMod K)
  rw [scaleRead_intCast, scaleRead_intCast]
  push_cast
  calc
    _ = ((c : ZMod K) * (c.gcdA e : ZMod K) + (e : ZMod K) * (c.gcdB e : ZMod K)) * (f : ZMod K) := by ring
    _ = _ := by rw [h1]; simp only [f, Int.cast_mul, ← mul_assoc, h2, one_mul]

/-- If three divisor grids generate the grid of order T, their indices in
    that grid have gcd one. -/
lemma reciprocal_indices_coprime {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let T := (a.lcm b).lcm c
    (T / b).Coprime ((T / a).gcd (T / c)) := by
  let T := (a.lcm b).lcm c
  have haT : a ∣ T := (Nat.dvd_lcm_left a b).trans (Nat.dvd_lcm_left ..)
  have hbT : b ∣ T := (Nat.dvd_lcm_right a b).trans (Nat.dvd_lcm_left ..)
  have hcT : c ∣ T := Nat.dvd_lcm_right ..
  have hT : 0 < T := Nat.pos_of_ne_zero (Nat.lcm_ne_zero
    (Nat.lcm_ne_zero ha.ne' hb.ne') hc.ne')
  let g := (T / b).gcd ((T / a).gcd (T / c))
  have hb' : g ∣ T / b := Nat.gcd_dvd_left ..
  have ha' : g ∣ T / a := (Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_left ..)
  have hc' : g ∣ T / c := (Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_right ..)
  have hB : g ∣ T := hb'.trans (Nat.div_dvd_of_dvd hbT)
  have key (v : ℕ) (hvT : v ∣ T) (hv : g ∣ T / v) : v ∣ T / g := by
    refine (Nat.dvd_div_iff_mul_dvd hB).mpr ?_
    simpa [Nat.mul_comm g v, Nat.mul_div_cancel' hvT] using Nat.mul_dvd_mul_left v hv
  have hdiv : T ∣ T / g := Nat.lcm_dvd (Nat.lcm_dvd (key a haT ha') (key b hbT hb')) (key c hcT hc')
  have hg : g ≠ 0 := by
    intro he
    obtain ⟨z, hz⟩ := hB
    exact hT.ne' (by simpa [he] using hz)
  have hp : 0 < T / g := Nat.div_pos (Nat.le_of_dvd hT hB) (Nat.pos_of_ne_zero hg)
  have he : T / g = T := le_antisymm (Nat.div_le_self _ _) (Nat.le_of_dvd hp hdiv)
  have ht := Nat.mul_div_cancel' hB
  rw [he, mul_comm] at ht
  change g = 1
  exact Nat.eq_of_mul_eq_mul_left hT (ht.trans (Nat.mul_one _).symm)

lemma finite_center_charge {G : Type*} [Fintype G] [AddGroup G] [NeZero K]
    (φ : G →+ ZMod K) (hφ : Function.Surjective φ) (good : G → Prop)
    (J : G → Finset ℤ) (idx : G → ℤ → ℤ) (L : ℕ) (w : ℤ → ℝ)
    (hw : ∀ z, 0 ≤ w z) (heven : ∀ z, w (-z) = w z)
    (hinj : ∀ p, Function.Injective (idx p))
    (hbound : ∀ p, good p → ∀ j ∈ J p, idx p j ≠ 0 ∧ (idx p j).natAbs ≤ L)
    (hidx : ∀ p j, φ p = -(idx p j : ZMod K)) :
    (∑ p : G, if good p then ∑ j ∈ J p, w (idx p j) else 0) ≤
      ((Fintype.card G : ℝ) / K) * (2 * ∑ j ∈ range L, w ((j : ℤ) + 1)) := by
  let pos : ℕ ↪ ℤ := ⟨fun n => (n : ℤ) + 1, by intro a b h; change (a : ℤ) + 1 = (b : ℤ) + 1 at h; omega⟩
  let neg : ℕ ↪ ℤ := ⟨fun n => -((n : ℤ) + 1), by
    intro a b h
    change -((a : ℤ) + 1) = -((b : ℤ) + 1) at h
    omega⟩
  let S := (range L).map pos ∪ (range L).map neg
  have hS (n : ℤ) (hn : n ≠ 0) (hn' : n.natAbs ≤ L) : n ∈ S := by
    let j := n.natAbs - 1
    have hnj : j < L := by omega
    rcases Int.natAbs_eq n with hp | hp
    · exact mem_union_left _ (mem_map.mpr ⟨j, mem_range.mpr hnj, by
        change (j : ℤ) + 1 = n
        omega⟩)
    · exact mem_union_right _ (mem_map.mpr ⟨j, mem_range.mpr hnj, by
        change -((j : ℤ) + 1) = n
        omega⟩)
  let cost (p : G) (n : ℤ) := if φ p = -(n : ZMod K) then w n else 0
  have hc (p : G) (n : ℤ) : 0 ≤ cost p n := by
    unfold cost
    split_ifs
    · exact hw _
    · exact le_rfl
  have hle (p : G) :
      (if good p then ∑ j ∈ J p, w (idx p j) else 0) ≤ ∑ n ∈ S, cost p n := by
    by_cases hp : good p
    · rw [ite_eq_left hp]
      calc
        _ = ∑ j ∈ J p, cost p (idx p j) := by
          apply sum_congr rfl
          intro j _
          exact (ite_eq_left (hidx p j)).symm
        _ = ∑ n ∈ (J p).image (idx p), cost p n :=
          (sum_image (fun _ _ _ _ h => hinj p h)).symm
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg
          (by intro n hn
              obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
              exact hS _ (hbound p hp j hj).1 (hbound p hp j hj).2)
          (fun n _ _ => hc p n)
    · rw [ite_eq_right hp]
      exact sum_nonneg fun n _ => hc p n
  refine (sum_le_sum fun p _ => hle p).trans ?_
  rw [sum_comm]
  have htotal (n : ℤ) : ∑ p : G, cost p n = (Fintype.card G : ℝ) / K * w n := by
    have h := card_readout_fiber φ hφ (-(n : ZMod K))
    rw [ZMod.card] at h
    have hcast := congrArg (fun n : ℕ => (n : ℝ)) h
    push_cast at hcast
    have He : (((univ.filter (fun p => φ p = -(n : ZMod K))).card : ℝ) * K) =
        Fintype.card G := by
      convert hcast using 3
      congr 1
      ext p
      simp
    have Hk : (K : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne K
    rw [← sum_filter, sum_const, nsmul_eq_mul, (eq_div_iff Hk).mpr He]
  simp_rw [htotal, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hdis : Disjoint ((range L).map pos) ((range L).map neg) := by
    refine disjoint_left.mpr fun z hz₁ hz₂ => ?_
    obtain ⟨a, _, h₁⟩ := mem_map.mp hz₁
    obtain ⟨b, _, h₂⟩ := mem_map.mp hz₂
    change (a : ℤ) + 1 = z at h₁
    change -((b : ℤ) + 1) = z at h₂
    omega
  dsimp only [S]
  rw [sum_union hdis, sum_map, sum_map, two_mul]
  change (∑ j ∈ range L, w ((j : ℤ) + 1)) + (∑ j ∈ range L, w (-((j : ℤ) + 1))) ≤ _
  simp only [heven, le_refl]

end
end Height.Work8
