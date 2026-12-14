module

public import LonelyRunner.SlabLogic

@[expose] public section

namespace LonelyRunner

noncomputable def slabHeightBudget (j : ℕ) : ℝ :=
  if j < 6 then 1194600/10^6 else min (1194600/10^6) ((607255/10^6)*((j:ℝ)+1)/64*((slabHeight j:ℝ)/96))
noncomputable def slabProductBudget (j : ℕ) : ℝ :=
  if j < 6 then 340590/10^6 else min (340590/10^6) ((607255/10^6)*((j:ℝ)+1)/64*((slabArea j:ℝ)/96^2))

/-- The finite grid supplies both oriented budgets everywhere on each real threshold slab. -/
theorem continuous_slab_budgets_of (rangeProof : ∀ {i : ℕ},i<2016 → ∀ {z : ℝ},(i:ℝ)/96 ≤ z → z ≤ ((i:ℝ)+1)/96 →
      (slabLower i:ℝ)/2^28 ≤ denseDeviation z ∧ denseDeviation z ≤ (slabUpper i:ℝ)/2^28)
    (cellProof : ∀ {i k j : ℕ},i<2016 → k ≤ i → i+k ≤ 2016 → i*(i-(k+1)) ≤ 56000 →
      6 ≤ j → j<64 → j*(607255*(i+k)) ≤ 1194600*96*64 → 0 ≤ slabUpper i-slabLower k →
      j*(2^28*607255*(i^2-(k+1)^2)) ≤ (slabUpper i-slabLower k).toNat*96^2*64*10^6 →
      i+k+2 ≤ slabHeight j ∧ (i+1)^2-k^2 ≤ slabArea j)
    (osc : ∀ u v : ℝ,denseDeviation v-denseDeviation u ≤ 340590/10^6) {j : ℕ} (hj : j<64) {t x y : ℝ} (hy : 0 ≤ y) (hyx : y < x) (ht : 0 < t)
    (htl : (607255/10^6)*(j:ℝ)/64 ≤ t) (hth : t ≤ (607255/10^6)*((j:ℝ)+1)/64)
    (hcor : t*(x^2-y^2) ≤ denseDeviation x-denseDeviation y) :
    t*(x+y) ≤ slabHeightBudget j ∧ t*(x^2-y^2) ≤ slabProductBudget j := by
  have hx := hy.trans_lt hyx
  have hxy : 0 ≤ x+y := add_nonneg hx.le hy
  have hsq : 0 ≤ x^2-y^2 := sub_nonneg.mpr (pow_le_pow_left₀ hy hyx.le 2)
  have HB : t*(x+y) ≤ 1194600/10^6 := by
    have H := hcor.trans ((le_abs_self _).trans (dense_deviation_lipschitz hy hyx.le))
    apply le_of_mul_le_mul_right (a := x-y) _ (sub_pos.mpr hyx)
    nlinarith only [H]
  have HD := hcor.trans (osc y x)
  by_cases h : j < 6
  · simpa only [slabHeightBudget,slabProductBudget,ite_eq_left h] using And.intro HB HD
  have hj6 : 6 ≤ j := by omega
  have ht6 : (607255/10^6:ℝ)*6/64 ≤ t := (show (607255/10^6:ℝ)*6/64 ≤ (607255/10^6)*(j:ℝ)/64 by
    gcongr; exact_mod_cast hj6).trans htl
  have hxc : 96*x < 2016 := by
    nlinarith only [mul_le_mul_of_nonneg_right ht6 hxy,HB,hy]
  let i := ⌊96*x⌋₊
  let k := ⌊96*y⌋₊
  have hi : i < 2016 := (Nat.floor_lt (by positivity)).mpr hxc
  have hk : k ≤ i := Nat.floor_mono (mul_le_mul_of_nonneg_left hyx.le (by norm_num))
  have hlx : (i:ℝ)/96 ≤ x := by have H := Nat.floor_le (by positivity : 0 ≤ 96*x); dsimp [i]; linarith
  have hux : x ≤ ((i:ℝ)+1)/96 := by have H := Nat.lt_floor_add_one (96*x); dsimp [i]; linarith
  have hly : (k:ℝ)/96 ≤ y := by have H := Nat.floor_le (by positivity : 0 ≤ 96*y); dsimp [k]; linarith
  have huy : y ≤ ((k:ℝ)+1)/96 := by have H := Nat.lt_floor_add_one (96*y); dsimp [k]; linarith
  have HU := (rangeProof hi hlx hux).2
  have HL := (rangeProof (hk.trans_lt hi) hly huy).1
  have hh : j*(607255*(i+k)) ≤ 1194600*96*64 := by
    have HA := mul_le_mul htl (add_le_add hlx hly) (by positivity : 0 ≤ (i:ℝ)/96+k/96) ht.le
    exact_mod_cast (show (j:ℝ)*(607255*(i+k)) ≤ 1194600*96*64 by nlinarith only [HA,HB])
  have hg : 0 ≤ slabUpper i - slabLower k := by
    exact_mod_cast (show (0:ℝ) ≤ (slabUpper i:ℝ)-(slabLower k:ℝ) by nlinarith only [HL,HU,hcor,mul_nonneg ht.le hsq])
  have harea : j*(2^28*607255*(i^2-(k+1)^2)) ≤ (slabUpper i-slabLower k).toNat*96^2*64*10^6 := by
    by_cases hz : i^2 ≤ (k+1)^2
    · simp [Nat.sub_eq_zero_of_le hz]
    have hpos : (0:ℝ) ≤ (i:ℝ)^2-((k:ℝ)+1)^2 := sub_nonneg.mpr (by exact_mod_cast (lt_of_not_ge hz).le)
    have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ (i:ℝ)/96) hlx 2
    have h2 := pow_le_pow_left₀ hy huy 2
    have hP : ((i:ℝ)^2-((k:ℝ)+1)^2)/96^2 ≤ x^2-y^2 := by nlinarith only [h1,h2]
    have HP := mul_le_mul htl hP (div_nonneg hpos (by norm_num)) ht.le
    have castArea : ((i^2-(k+1)^2:ℕ):ℝ) = (i:ℝ)^2-((k:ℝ)+1)^2 := by
      rw [Nat.cast_sub (lt_of_not_ge hz).le]; push_cast; ring
    have castGap : (((slabUpper i-slabLower k).toNat:ℕ):ℝ)=(slabUpper i:ℝ)-(slabLower k:ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hg
    apply (Nat.cast_le (α := ℝ)).mp
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]; rw [castArea,castGap]
    nlinarith only [HP,hcor,HU,HL]
  have crudeHeight : i+k ≤ 2016 := by
    have H := (Nat.mul_le_mul_right (607255*(i+k)) hj6).trans hh
    omega
  have crudeArea : i*(i-(k+1)) ≤ 56000 := by
    by_cases h : i ≤ k+1
    · simp [Nat.sub_eq_zero_of_le h]
    have hn : k+1 ≤ i := by omega
    have hp : (0:ℝ) ≤ (i:ℝ)^2-((k:ℝ)+1)^2 := sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn) 2)
    have hxy' : ((i:ℝ)^2-((k:ℝ)+1)^2)/96^2 ≤ x^2-y^2 := by
      nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ (i:ℝ)/96) hlx 2,pow_le_pow_left₀ hy huy 2]
    have HP := mul_le_mul ht6 hxy' (div_nonneg hp (by norm_num)) ht.le
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul,Nat.cast_sub hn,Nat.cast_add,Nat.cast_one]
    have Hn : (k:ℝ)+1 ≤ i := by exact_mod_cast hn
    norm_num only [Nat.cast_ofNat]
    nlinarith only [HP,HD,mul_nonneg (sub_nonneg.mpr Hn) (show (0:ℝ) ≤ k+1 by positivity)]
  obtain ⟨HC,PC⟩ := cellProof hi hk crudeHeight crudeArea hj6 hj hh hg harea
  have HC' : (i:ℝ)+k+2 ≤ slabHeight j := by exact_mod_cast HC
  have Hsum : x+y ≤ (slabHeight j:ℝ)/96 := by linarith only [hux,huy,HC']
  have hcast : ((i:ℝ)+1)^2-(k:ℝ)^2 ≤ slabArea j := by
    have hnat : k^2 ≤ (i+1)^2 := Nat.pow_le_pow_left (by omega) _
    have H : (((i+1)^2-k^2:ℕ):ℝ) ≤ slabArea j := by exact_mod_cast PC
    simpa only [Nat.cast_sub hnat,Nat.cast_pow,Nat.cast_add,Nat.cast_one] using H
  have Harea : x^2-y^2 ≤ (slabArea j:ℝ)/96^2 := by
    nlinarith only [hcast,pow_le_pow_left₀ hx.le hux 2,pow_le_pow_left₀ (by positivity : 0 ≤ (k:ℝ)/96) hly 2]
  simp only [slabHeightBudget,slabProductBudget,ite_eq_right h]
  exact ⟨le_min HB (mul_le_mul hth Hsum hxy (ht.le.trans hth)),le_min HD (mul_le_mul hth Harea hsq (ht.le.trans hth))⟩

end LonelyRunner
