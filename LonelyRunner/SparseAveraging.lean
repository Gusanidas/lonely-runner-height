module

public import LonelyRunner.SparsePairs
public import LonelyRunner.Overlap
public import LonelyRunner.DiscreteAveraging

@[expose] public section

open MeasureTheory Set

namespace LonelyRunner

variable {ι : Type*}

theorem averaged_pair_overlap (I : Finset ι) (w A B : ι → ℝ) (u v : ℕ) (hu : 0 < u) (huv : u ≤ v)
    {d : ℝ} (hd : 0 ≤ d) (hA : ∀ i ∈ I, 0 < A i) (hAB : ∀ i ∈ I, A i ≤ B i)
    (hr : ∀ i ∈ I, B i*d < 1/2) :
    let a : ℝ := (u / u.gcd v : ℕ)
    let b : ℝ := (v / u.gcd v : ℕ)
    let ov r := volume.real (badArc v r ∩ badArc u r)
    ∑ i ∈ I, w i*(A i/B i*ov (B i*d) - ov (A i*d)) =
      4*d^2*(∑ i ∈ I, w i*(A i*(B i-A i))) +
      (mixtureDeviation I w A B ((b+a)*d) - mixtureDeviation I w A B ((b-a)*d))/(a*b) := by
  dsimp only
  rw [mixtureDeviation, mixtureDeviation, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i hi
  have hB := (hA i hi).trans_le (hAB i hi)
  rw [pair_overlap hu huv (mul_nonneg hB.le hd) (hr i hi),
    pair_overlap hu huv (mul_nonneg (hA i hi).le hd) ((mul_le_mul_of_nonneg_right (hAB i hi) hd).trans_lt (hr i hi))]
  simp only [show ∀ z a b : ℝ, (a+b)*(z*d)=z*((a+b)*d) by intros; ring,
    show ∀ z a b : ℝ, (a-b)*(z*d)=z*((a-b)*d) by intros; ring]
  field_simp [hB.ne']; ring

private theorem correction_bound (I : Finset ι) (w A B : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hA : ∀ i ∈ I, 0 < A i) (hAB : ∀ i ∈ I, A i ≤ B i)
    (hs : ∑ i ∈ I, w i = 1) {n x L F c a b : ℝ} (hn : 0 < n) (hx : 0 < x)
    (ha : 0 < a) (hab : a ≤ b) (hL : 0 < L) (hF : 1/(128*L) ≤ F)
    (hc : ∀ t : ℝ, 0 ≤ t → mixtureSlope I w A B t ≤ c*t)
    (hf : ∀ t : ℝ, (64-L)*x/2 ≤ t → mixtureSlope I w A B t ≤ (F/x^2)*t) :
    let d := x/(2*n)
    let G := mixtureDeviation I w A B
    (G ((b+a)*d)-G ((b-a)*d))/(a*b) ≤ (if b ≤ 64*n then c*x^2 else F)/n^2 := by
  dsimp only
  let d := x/(2*n)
  let U := (b-a)*d
  let T := (b+a)*d
  have hb := ha.trans_le hab
  have hd : 0 < d := div_pos hx (by positivity)
  have hU : 0 ≤ U := mul_nonneg (sub_nonneg.mpr hab) hd.le
  have hUT : U ≤ T := mul_le_mul_of_nonneg_right (by linarith) hd.le
  have H (C : ℝ) (h : ∀ t ∈ Icc U T, mixtureSlope I w A B t ≤ C*t) :
      (mixtureDeviation I w A B T-mixtureDeviation I w A B U)/(a*b) ≤ C*x^2/n^2 := by
    have H := mixtureDeviation_sub_le I w A B hA (fun i hi => (hA i hi).trans_le (hAB i hi)) hU hUT h
    apply (div_le_iff₀ (mul_pos ha hb)).mpr
    convert H using 1; dsimp [T,U,d]; ring
  split_ifs with hclose
  · exact H c (fun t ht => hc t (hU.trans ht.1))
  · by_cases hal : a < L*n
    · have hU' : (64-L)*x/2 ≤ U := by
        change _ ≤ (b-a)*(x/(2*n))
        rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
        nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hclose)) hx.le,
          mul_nonneg (sub_nonneg.mpr hal.le) hx.le]
      simpa only [div_mul_cancel₀ _ (pow_ne_zero _ hx.ne')] using H (F/x^2) (fun t ht => hf t (hU'.trans ht.1))
    · have hosc := mixtureDeviation_osc I w A B hw hA hAB hs U T
      have hprod : 64*L*n^2 ≤ a*b := by
        have := mul_le_mul (le_of_not_gt hal) (le_of_not_ge hclose) (by positivity : 0 ≤ 64*n) ha.le
        nlinarith only [this]
      have hn2 : 0 < 128*L := by positivity
      have hF' := (div_le_iff₀ hn2).mp hF
      have hF0 : 0 ≤ F := (by positivity : 0 ≤ 1/(128*L)).trans hF
      apply (div_le_div_iff₀ (mul_pos ha hb) (sq_pos_of_pos hn)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hosc (sq_nonneg n), mul_le_mul_of_nonneg_right hF' (sq_nonneg n),
        mul_le_mul_of_nonneg_left hprod hF0]

/-- Average the two-radius bound over a finite distribution of base and end radii. -/
theorem average_radius_bound (I : Finset ι) (w A B : ι → ℝ)
    (V : Finset ℕ) (hp : ∀ v ∈ V, 0 < v) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hA : ∀ i ∈ I, 1 ≤ A i) (hAB : ∀ i ∈ I, A i ≤ B i) (hsum : ∑ i ∈ I, w i = 1)
    {d : ℝ} (hd : 0 ≤ d) (hrad : ∀ i ∈ I, B i*d < 1/2) :
    let ov (p : ℕ × ℕ) (r : ℝ) := volume.real (badArc p.2 r ∩ badArc p.1 r)
    (∑ i ∈ I, w i*(1-A i/B i)) - ∑ p ∈ speedPairs V, ∑ i ∈ I,
      w i*(A i/B i*ov p (B i*d) - ov p (A i*d)) ≤ volume.real (uncovered V d) := by
  let ov (p : ℕ × ℕ) (r : ℝ) := volume.real (badArc p.2 r ∩ badArc p.1 r)
  let f (p : ℕ × ℕ) := ∑ i ∈ I, w i*(A i/B i*ov p (B i*d)-ov p (A i*d))
  have hA' (i : ι) (hi : i ∈ I) : 0 < A i := zero_lt_one.trans_le (hA _ hi)
  have hB' (i : ι) (hi : i ∈ I) := (hA' i hi).trans_le (hAB i hi)
  have he (i : ι) (hi : i ∈ I) : (1-A i/B i) -
      (∑ p ∈ speedPairs V, (A i/B i*ov p (B i*d)-ov p (A i*d))) ≤ volume.real (uncovered V d) := by
    let s := B i/A i
    have hs' : 1 ≤ s := (one_le_div (hA' i hi)).mpr (hAB _ hi)
    have hscale : s*(A i*d) = B i*d := by dsimp [s]; field_simp [(hA' i hi).ne']
    have H := two_radius_bound V hp (mul_nonneg (hA' _ hi).le hd) hs' (hscale ▸ (hrad i hi).le)
    rw [hscale, pairMass_eq_sum, pairMass_eq_sum] at H
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hm : volume.real (uncovered V (A i*d)) ≤ volume.real (uncovered V d) := by
      apply measureReal_mono
      · intro t ht; exact ⟨ht.1,fun v hv => (le_mul_of_one_le_left hd (hA _ hi)).trans_lt (ht.2 v hv)⟩
      · exact measure_ne_top_of_subset (fun t (ht : t ∈ uncovered V d) => ht.1) isCompact_Icc.measure_lt_top.ne
    convert H.trans hm using 1
    dsimp [s,ov]; field_simp [(hA' i hi).ne', (hB' i hi).ne']
  have H := Finset.sum_le_sum (fun i (hi : i ∈ I) => mul_le_mul_of_nonneg_left (he i hi) (hw i hi))
  simp_rw [mul_sub, Finset.mul_sum] at H
  rw [Finset.sum_sub_distrib, Finset.sum_comm (s := I) (t := speedPairs V), ← Finset.sum_mul, hsum, one_mul] at H
  simp_rw [← mul_sub] at H
  change (∑ i ∈ I, w i*(1-A i/B i)) - ∑ p ∈ speedPairs V, f p ≤ volume.real (uncovered V d) at H
  exact H

/-- A finite mixture of radius pairs gives an explicit lower bound under the sparse-pair hypothesis. -/
theorem sparse_average_bound (I : Finset ι) (w A B : ι → ℝ)
    (V : Finset ℕ) (hn : 2 ≤ V.card) (hp : ∀ v ∈ V, 0 < v) (hs : SparsePairs V)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hA : ∀ i ∈ I, 1 ≤ A i) (hAB : ∀ i ∈ I, A i ≤ B i)
    (hsum : ∑ i ∈ I, w i = 1) {x L F c : ℝ} (hx : 0 < x) (hL : 0 < L)
    (hF : 1/(128*L) ≤ F) (hFc : F ≤ c*x^2) (hr : ∀ i ∈ I, B i*x < 2)
    (hc : ∀ t : ℝ, 0 ≤ t → mixtureSlope I w A B t ≤ c*t)
    (hf : ∀ t : ℝ, (64-L)*x/2 ≤ t → mixtureSlope I w A B t ≤ F/x^2*t) :
    (∑ i ∈ I, w i*(1-A i/B i)) -
      ((∑ i ∈ I, w i*(A i*(B i-A i)))*x^2/2 + c*x^2/64 + 31*F/64) ≤
      volume.real (uncovered V (x/(2*V.card))) := by
  classical
  let n : ℝ := V.card
  let d := x/(2*n)
  let M := ∑ i ∈ I, w i*(A i*(B i-A i))
  let ov (p : ℕ × ℕ) (r : ℝ) := volume.real (badArc p.2 r ∩ badArc p.1 r)
  let f (p : ℕ × ℕ) := ∑ i ∈ I, w i*(A i/B i*ov p (B i*d)-ov p (A i*d))
  have hn' : 2 ≤ n := by dsimp [n]; exact_mod_cast hn
  have hn0 : 0 < n := by linarith
  have hd : 0 < d := div_pos hx (by positivity)
  have hA' (i : ι) (hi : i ∈ I) : 0 < A i := zero_lt_one.trans_le (hA _ hi)
  have hB' (i : ι) (hi : i ∈ I) := (hA' i hi).trans_le (hAB i hi)
  have hrad (i : ι) (hi : i ∈ I) : B i*d < 1/2 := by
    dsimp [d]; rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; linarith [hr i hi]
  have hpair (p : ℕ × ℕ) (h : p ∈ speedPairs V) : f p ≤
      (M*x^2 + if p.2 / p.1.gcd p.2 ≤ 64*V.card then c*x^2 else F)/n^2 := by
    obtain ⟨huv,hlt⟩ := Finset.mem_filter.mp h
    have hu := hp p.1 (Finset.mem_product.mp huv).1
    let a := p.1 / p.1.gcd p.2
    let b := p.2 / p.1.gcd p.2
    have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hu)
    have he := averaged_pair_overlap I w A B p.1 p.2 hu hlt.le hd.le hA' hAB hrad
    have H := correction_bound I w A B hw hA' hAB hsum hn0 hx (by exact_mod_cast ha : (0:ℝ) < a)
      (by exact_mod_cast (Nat.div_le_div_right (c := p.1.gcd p.2) hlt.le) : (a:ℝ) ≤ b) hL hF hc hf
    change f p = 4*d^2*M + _ at he
    rw [he, add_div]
    apply add_le_add
    · dsimp [d]; apply le_of_eq; ring
    · have heq : (b:ℝ) ≤ 64*n ↔ b ≤ 64*V.card := by dsimp [n]; norm_cast
      simpa only [heq] using H
  have hM : 0 ≤ M := Finset.sum_nonneg fun i hi => mul_nonneg (hw _ hi) (mul_nonneg (hA' _ hi).le (sub_nonneg.mpr (hAB _ hi)))
  have hsumPair := sparse_sum_bound V hn hs f (mul_nonneg hM (sq_nonneg x))
    ((by positivity : 0 ≤ 1/(128*L)).trans hF) hFc hpair
  have H := average_radius_bound I w A B V hp hw hA hAB hsum hd.le hrad
  change (∑ i ∈ I, w i*(1-A i/B i)) - ∑ p ∈ speedPairs V, f p ≤ volume.real (uncovered V d) at H
  change _ - (M*x^2/2 + c*x^2/64 + 31*F/64) ≤ volume.real (uncovered V d)
  linarith only [H, hsumPair]

end LonelyRunner
