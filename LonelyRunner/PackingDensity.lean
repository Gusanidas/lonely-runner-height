module

public import LonelyRunner.FractionPacking
public import LonelyRunner.RoughDensity

@[expose] public section

namespace LonelyRunner

open Finset

noncomputable def packingTau (e : ℕ) : ℝ :=
  max ((1024/1000)/((e:ℝ)*Real.log 2)+1/(2:ℝ)^e)
      (1/(((e:ℝ)-2)*Real.log 2+1/2)+1/(((e:ℝ)-2)*Real.log 2+1/2)^2)

private theorem tau_nonneg (e : ℕ) : 0 ≤ packingTau e :=
  (show 0 ≤ (1024/1000:ℝ)/((e:ℝ)*Real.log 2)+1/(2:ℝ)^e by positivity).trans (le_max_left _ _)

private theorem rough_small {X M : ℕ} (h : X ≤ M) : (roughUpTo M X).card ≤ 1 := by
  refine (Finset.card_le_card (t := ({1}:Finset ℕ)) ?_).trans_eq (Finset.card_singleton _)
  intro n hn
  obtain ⟨hb,hr⟩ := Finset.mem_filter.mp hn
  have H := Finset.mem_Icc.mp hb
  by_contra! hne
  have hno : n ≠ 1 := by simpa using hne
  have hi := hr n.minFac (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hno,Nat.minFac_dvd n,by omega⟩)
  exact hi.not_ge (((Nat.minFac_le H.1).trans H.2).trans h)

private theorem rough_all_lengths {e X : ℕ} (he : e=53 ∨ e=87) :
    ((roughUpTo (2^e) X).card:ℝ) ≤ 1+packingTau e*X := by
  by_cases h : 2^e ≤ X
  · have H := rough_density_all he h; change _ ≤ packingTau e*X at H; linarith
  · have H : ((roughUpTo (2^e) X).card:ℝ) ≤ 1 := by exact_mod_cast rough_small (le_of_not_ge h)
    linarith only [H,mul_nonneg (tau_nonneg e) (Nat.cast_nonneg X)]

private theorem floor_ratio (X L : ℕ) (hL : 0 < L) : ((X/L:ℕ):ℝ) ≤ (X:ℝ)/L :=
  (le_div_iff₀ (by exact_mod_cast hL)).mpr (by exact_mod_cast Nat.div_mul_le_self X L)

/-- The axis packing estimate at the two R3 exponents. -/
theorem separated_axis_density (A : Finset ℕ) {e P X : ℕ} (he : e=53 ∨ e=87) (hP : 0 < P)
    (hA : ∀ a ∈ A, P < a ∧ a ≤ X) (hs : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 2^e < ratioHeight a b) :
    (A.card:ℝ) ≤ max (1/(P:ℝ)) (packingTau e+1/(2:ℝ)^(e/2))*X := by
  by_cases hne : A.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp only [Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg ((by positivity : 0 ≤ 1/(P:ℝ)).trans (le_max_left _ _)) (Nat.cast_nonneg _)
  obtain ⟨a,ha⟩ := hne
  have hX : (P:ℝ) ≤ X := by exact_mod_cast (hA a ha).1.le.trans (hA a ha).2
  have hPr : (0:ℝ) < P := by exact_mod_cast hP
  by_cases h : 2^e ≤ X
  · let L := 2^(e/2)
    have hL : 1 < L := by rcases he with rfl|rfl <;> decide +kernel
    have hLM : L^2 ≤ 2^e := by rcases he with rfl|rfl <;> decide +kernel
    let T := A ×ˢ ({1}:Finset ℕ)
    have H := separated_rectangle_card T L (2^e) X 1 (by omega) hLM
      (fun x hx => by obtain ⟨ha,hb⟩ := mem_product.mp hx; have heq := mem_singleton.mp hb
                      exact ⟨mem_Ioc.mpr ⟨hP.trans (hA _ ha).1,(hA _ ha).2⟩,mem_Ioc.mpr (by simp [heq])⟩)
      (fun x hx y hy hn => by
        obtain ⟨hx1,hx2⟩ := mem_product.mp hx; obtain ⟨hy1,hy2⟩ := mem_product.mp hy
        have h1 := mem_singleton.mp hx2; have h2 := mem_singleton.mp hy2
        have hne : x.1 ≠ y.1 := fun hh => hn (Prod.ext hh (h1.trans h2.symm))
        simpa [quotientHeight,h1,h2] using hs _ hx1 _ hy1 hne)
    have hone := rough_small (X := 1) (M := 2^e) Nat.one_le_two_pow
    have HH : A.card ≤ X/L+(roughUpTo (2^e) X).card := by
      simpa only [T,card_product,Finset.card_singleton,mul_one,Nat.div_eq_of_lt hL,mul_zero,add_zero] using H.trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ hone) _)
    have hτ := rough_density_all he h
    change _ ≤ packingTau e*X at hτ
    have HC : (A.card:ℝ) ≤ (X:ℝ)/L+packingTau e*X := (show (A.card:ℝ) ≤ (X/L:ℕ)+(roughUpTo (2^e) X).card by exact_mod_cast HH).trans
      (add_le_add (floor_ratio X L hL.le) hτ)
    exact HC.trans ((show (X:ℝ)/L+packingTau e*X=(packingTau e+1/(2:ℝ)^(e/2))*X by simp only [L,Nat.cast_pow,Nat.cast_ofNat]; ring).le.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)))
  · have HC : A.card ≤ 1 := Finset.card_le_one.mpr (fun x hx y hy => by
        by_contra hn
        exact (hs x hx y hy hn).not_ge ((ratioHeight_le x y).trans ((max_le (hA _ hx).2 (hA _ hy).2).trans (le_of_not_ge h))))
    have H : (1:ℝ) ≤ (1/(P:ℝ))*X := by rw [one_div,inv_mul_eq_div]; exact (one_le_div hPr).mpr hX
    exact (show (A.card:ℝ) ≤ 1 by exact_mod_cast HC).trans (H.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)))

/-- The anchored interior rectangle packing bound used in the weighted neighbor estimates. -/
theorem separated_interior_density (T : Finset (ℕ × ℕ)) {e P X Y : ℕ} (he : e=53 ∨ e=87) (hP : 0 < P)
    (hT : ∀ x ∈ T, (P < x.1 ∧ x.1 ≤ X) ∧ (P < x.2 ∧ x.2 ≤ Y))
    (hs : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → 2^e < quotientHeight x y) :
    (T.card:ℝ) ≤ (2/(2:ℝ)^(e/2)+(packingTau e+1/(P:ℝ))^2)*X*Y := by
  let L := 2^(e/2)
  have hL : 0 < L := by dsimp [L]; positivity
  have hLM : L^2 ≤ 2^e := by rcases he with rfl|rfl <;> decide +kernel
  by_cases h : T.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp only [Finset.card_empty,Nat.cast_zero]; positivity
  obtain ⟨x,hx⟩ := h
  have hlim (Z : ℕ) (hZ : P ≤ Z) : ((roughUpTo (2^e) Z).card:ℝ) ≤ (packingTau e+1/P)*Z := by
    have hPr : (0:ℝ) < P := by exact_mod_cast hP
    have H : (1:ℝ) ≤ (Z:ℝ)/P := (one_le_div hPr).mpr (by exact_mod_cast hZ)
    exact (rough_all_lengths he).trans ((add_le_add H (le_refl (packingTau e*Z))).trans_eq (by ring))
  have hX := hlim X ((hT x hx).1.1.le.trans (hT x hx).1.2)
  have hY := hlim Y ((hT x hx).2.1.le.trans (hT x hx).2.2)
  have H := separated_rectangle_card T L (2^e) X Y hL hLM
    (fun p hp => ⟨mem_Ioc.mpr ⟨hP.trans (hT p hp).1.1,(hT p hp).1.2⟩,mem_Ioc.mpr ⟨hP.trans (hT p hp).2.1,(hT p hp).2.2⟩⟩) hs
  have HC : (T.card:ℝ) ≤ (X/L:ℕ)*Y+(X:ℝ)*(Y/L:ℕ)+((roughUpTo (2^e) X).card:ℝ)*(roughUpTo (2^e) Y).card := by exact_mod_cast H
  have HP := mul_le_mul hX hY (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hX)
  have HD := add_le_add (mul_le_mul_of_nonneg_right (floor_ratio X L hL) (Nat.cast_nonneg Y))
    (mul_le_mul_of_nonneg_left (floor_ratio Y L hL) (Nat.cast_nonneg X))
  apply HC.trans ((add_le_add HD HP).trans_eq ?_)
  simp only [L,Nat.cast_pow,Nat.cast_ofNat]; ring

end LonelyRunner
