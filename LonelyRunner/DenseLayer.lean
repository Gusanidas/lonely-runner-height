module

public import LonelyRunner.DenseTable
public import LonelyRunner.SparseAveraging
public import LonelyRunner.Centers

@[expose] public section

open MeasureTheory Set

namespace LonelyRunner

noncomputable def denseRaw (V : Finset ℕ) (p : ℕ × ℕ) :=
  let a : ℝ := (p.1 / p.1.gcd p.2 : ℕ)
  let b : ℝ := (p.2 / p.1.gcd p.2 : ℕ)
  let d : ℝ := 1/(2*V.card)
  let G := mixtureDeviation Finset.univ denseTable.W denseTable.A denseTable.B
  (G ((b+a)*d)-G ((b-a)*d))/(a*b)

/-- The nonnegative normalized edge weight used in R3's layer integral. -/
noncomputable def denseWeight (V : Finset ℕ) (p : ℕ × ℕ) := max 0 ((V.card:ℝ)^2 * denseRaw V p)

private theorem denseSumW : ∑ i, denseTable.W i = 1 := by
  have he := Fin.sum_univ_fun_getElem denseTable.rows denseTable.weight
  have hh : (denseTable.rows.map denseTable.weight).sum = 1 := by decide +kernel
  simpa only [RadiusTable.W,RadiusTable.row,Rat.cast_sum,Rat.cast_one] using congrArg (fun q : ℚ => (q:ℝ)) (he.trans hh)

private theorem denseMean : (∑ i, denseTable.W i*(denseTable.A i*(denseTable.B i-denseTable.A i))) = denseTable.mean := by
  let D := denseTable
  have h := Fin.sum_univ_fun_getElem D.rows (fun r => D.weight r*(D.base r*(D.top r-D.base r)))
  simpa only [RadiusTable.W,RadiusTable.A,RadiusTable.B,RadiusTable.row,RadiusTable.mean,
    Rat.cast_sum,Rat.cast_mul,Rat.cast_sub,D] using congrArg (fun q : ℚ => (q:ℝ)) h

private theorem denseGain : (∑ i, denseTable.W i*(1-denseTable.A i/denseTable.B i)) = denseTable.gain := by
  let D := denseTable
  have h := Fin.sum_univ_fun_getElem D.rows (fun r => D.weight r*(1-D.base r/D.top r))
  simpa only [RadiusTable.W,RadiusTable.A,RadiusTable.B,RadiusTable.row,RadiusTable.gain,
    Rat.cast_sum,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,Rat.cast_div,D] using congrArg (fun q : ℚ => (q:ℝ)) h

private theorem denseWeight_le (V : Finset ℕ) (hn : 2 ≤ V.card) (hp : ∀ v ∈ V, 0 < v)
    {p : ℕ × ℕ} (h : p ∈ speedPairs V) : denseWeight V p ≤ 607255/10^6 := by
  apply max_le (by norm_num)
  let a : ℝ := (p.1 / p.1.gcd p.2 : ℕ)
  let b : ℝ := (p.2 / p.1.gcd p.2 : ℕ)
  let d : ℝ := 1/(2*V.card)
  obtain ⟨huv,hlt⟩ := Finset.mem_filter.mp h
  have hu := hp p.1 (Finset.mem_product.mp huv).1
  have ha : 0 < a := by dsimp [a]; exact_mod_cast Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hu)
  have hab : a ≤ b := by dsimp [a,b]; exact_mod_cast Nat.div_le_div_right (c := p.1.gcd p.2) hlt.le
  have hn' : 0 < (V.card:ℝ) := by exact_mod_cast (by omega : 0 < V.card)
  have hd : 0 < d := by dsimp [d]; positivity
  have hA (i : denseTable.Id) (_ : i ∈ (Finset.univ : Finset denseTable.Id)) := zero_lt_one.trans_le (RadiusTable.base_ge_one denseTable_valid i)
  have hB (i : denseTable.Id) (hi : i ∈ (Finset.univ : Finset denseTable.Id)) := (hA i hi).trans_le (RadiusTable.base_le_top denseTable_valid i)
  have H := mixtureDeviation_sub_le Finset.univ denseTable.W denseTable.A denseTable.B hA hB
    (mul_nonneg (sub_nonneg.mpr hab) hd.le) (mul_le_mul_of_nonneg_right (by linarith : b-a ≤ b+a) hd.le)
    (fun t ht => dense_slope t ((mul_nonneg (sub_nonneg.mpr hab) hd.le).trans ht.1))
  let G := mixtureDeviation Finset.univ denseTable.W denseTable.A denseTable.B
  change (V.card:ℝ)^2 * ((G ((b+a)*d)-G ((b-a)*d))/(a*b)) ≤ _
  rw [← mul_div_assoc, div_le_iff₀ (mul_pos ha (ha.trans_le hab))]
  have he : (V.card:ℝ)^2 * ((607255/10^6)*(((b+a)*d)^2-((b-a)*d)^2)) = (607255/10^6)*(a*b) := by
    dsimp [d]; field_simp; ring
  exact (mul_le_mul_of_nonneg_left H (sq_nonneg _)).trans_eq he

private theorem choose_two_loss (m k : ℕ) : (m+k).choose 2 ≤ m.choose 2 + k*(m+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Nat.choose_succ_succ']; simp only [Nat.choose_one_right]; nlinarith only [ih]

/-- Failure of the universal measure bound forces R3's full available mass on
pairs of the separated surviving speeds. -/
theorem dense_layer_mass {V : Finset ℕ} (hn : 2 ≤ V.card) (hp : ∀ v ∈ V, 0 < v)
    (hfail : volume.real (uncovered V (1/(2*V.card))) ≤ 1/(2:ℝ)^117) :
    let W := V \ hasClosePredecessor V (2^109)
    (146684:ℝ)/10^6 < 2*(∑ p ∈ speedPairs W, denseWeight V p)/(V.card:ℝ)^2 := by
  classical
  let W := V \ hasClosePredecessor V (2^109)
  let E := speedPairs V
  let E' := speedPairs W
  let n : ℝ := V.card
  let d := 1/(2*n)
  let ov (p : ℕ × ℕ) (r : ℝ) := volume.real (badArc p.2 r ∩ badArc p.1 r)
  let f (p : ℕ × ℕ) := ∑ i, denseTable.W i*(denseTable.A i/denseTable.B i*ov p (denseTable.B i*d)-ov p (denseTable.A i*d))
  have hW : W ⊆ V := Finset.sdiff_subset
  have hcard := Finset.card_le_card hW
  have hEE : E' ⊆ E := by
    intro p hp; obtain ⟨hp,hlt⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hW (Finset.mem_product.mp hp).1,hW (Finset.mem_product.mp hp).2⟩,hlt⟩
  have hn' : 2 ≤ n := by dsimp [n]; exact_mod_cast hn
  have hn0 : 0 < n := by linarith
  have hd : 0 < d := by dsimp [d]; positivity
  have hw (i : denseTable.Id) (_ : i ∈ (Finset.univ : Finset denseTable.Id)) := denseTable.weight_nonneg i
  have hA (i : denseTable.Id) (_ : i ∈ (Finset.univ : Finset denseTable.Id)) := RadiusTable.base_ge_one denseTable_valid i
  have hAB (i : denseTable.Id) (_ : i ∈ (Finset.univ : Finset denseTable.Id)) := RadiusTable.base_le_top denseTable_valid i
  have hrad (i : denseTable.Id) (_ : i ∈ (Finset.univ : Finset denseTable.Id)) : denseTable.B i*d < 1/2 := by
    have hb : ∀ j : denseTable.Id, denseTable.top (denseTable.row j) ≤ 3/2 := by decide +kernel
    have hr : denseTable.B i ≤ (3/2:ℝ) := by
      have H : ((denseTable.top (denseTable.row i):ℚ):ℝ) ≤ ((3/2:ℚ):ℝ) := by exact_mod_cast hb i
      norm_num [RadiusTable.B] at H ⊢; exact H
    dsimp [d]; rw [mul_one_div, div_lt_iff₀ (by positivity)]; linarith
  have H := average_radius_bound Finset.univ denseTable.W denseTable.A denseTable.B V hp hw hA hAB denseSumW hd.le hrad
  change (∑ i, denseTable.W i*(1-denseTable.A i/denseTable.B i)) - ∑ p ∈ E, f p ≤ volume.real (uncovered V d) at H
  rw [denseGain] at H
  have hE (p : ℕ × ℕ) (hh : p ∈ E) : n^2*f p ≤ denseTable.mean + denseWeight V p := by
    obtain ⟨huv,hlt⟩ := Finset.mem_filter.mp hh
    have he := averaged_pair_overlap Finset.univ denseTable.W denseTable.A denseTable.B p.1 p.2
      (hp _ (Finset.mem_product.mp huv).1) hlt.le hd.le (fun i hi => zero_lt_one.trans_le (hA i hi)) hAB hrad
    rw [denseMean] at he
    change f p = 4*d^2*(denseTable.mean:ℝ) + denseRaw V p at he
    rw [he,mul_add,show n^2*(4*d^2*(denseTable.mean:ℝ)) = denseTable.mean by dsimp [d]; field_simp; ring]
    exact add_le_add le_rfl (le_max_right _ _)
  have hsum := Finset.sum_le_sum hE
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const,nsmul_eq_mul] at hsum
  have hcount : (E.card:ℝ) ≤ n^2/2 := by
    have he := Nat.choose_two_right V.card
    have h' : 2*V.card.choose 2 ≤ V.card*V.card := calc
      _ = 2*(V.card*(V.card-1)/2) := by rw [he]
      _ ≤ V.card*(V.card-1) := Nat.mul_div_le _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have he' : 2*(E.card:ℝ) ≤ n*n := by dsimp [E,speedPairs,n]; rw [Finset.card_product_filter_lt]; exact_mod_cast h'
    nlinarith only [he']
  have hD : ((E \ E').card : ℝ) ≤ n^2/256 := by
    have hb := r3_deletion_budget hn hp hfail
    have hwcard : W.card = V.card-(hasClosePredecessor V (2^109)).card :=
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    have hb' : 256*(V.card-W.card) ≤ V.card := by
      rw [hwcard]; have hle := Finset.card_le_card (show hasClosePredecessor V (2^109) ⊆ V from Finset.filter_subset _ _)
      omega
    have h0 := choose_two_loss W.card (V.card - W.card)
    rw [Nat.add_sub_of_le hcard] at h0
    have hleft : (E \ E').card ≤ (V.card-W.card)*V.card := by
      rw [Finset.card_sdiff_of_subset hEE]; dsimp [E,E',speedPairs]; rw [Finset.card_product_filter_lt,Finset.card_product_filter_lt]; omega
    have h1 := Nat.mul_le_mul_left 256 hleft
    have h2 := Nat.mul_le_mul_right V.card hb'
    have h3 : 256*(E \ E').card ≤ V.card*V.card := h1.trans (by simpa only [Nat.mul_assoc] using h2)
    have h4 : 256*((E \ E').card:ℝ) ≤ n*n := by dsimp [n]; exact_mod_cast h3
    nlinarith only [h4]
  have hremoved := Finset.sum_le_sum (s := E \ E') (fun p hh => denseWeight_le V hn hp (Finset.mem_sdiff.mp hh).1)
  simp only [Finset.sum_const,nsmul_eq_mul] at hremoved
  rw [← Finset.sum_sdiff (f := denseWeight V) hEE] at hsum
  have hmean : (0:ℝ) ≤ denseTable.mean := by exact_mod_cast (by decide +kernel : 0 ≤ denseTable.mean)
  have hbase : (1514286:ℝ)/10^7 < 2*(denseTable.gain:ℝ)-denseTable.mean := by
    have hq : (1514286:ℚ)/10^7 < 2*denseTable.gain-denseTable.mean := by decide +kernel
    have H : ((1514286/10^7:ℚ):ℝ) < ((2*denseTable.gain-denseTable.mean:ℚ):ℝ) := by exact_mod_cast hq
    push_cast at H; exact H
  change (146684:ℝ)/10^6 < 2*(∑ p ∈ E', denseWeight V p)/n^2
  apply (lt_div_iff₀ (sq_pos_of_pos hn0)).mpr
  have hmass : (denseTable.gain:ℝ) - 1/(2:ℝ)^117 ≤ ∑ p ∈ E, f p := by linarith only [H,hfail]
  nlinarith only [hsum,hremoved, mul_le_mul_of_nonneg_right hcount hmean,
    mul_le_mul_of_nonneg_right hD (by norm_num : (0:ℝ) ≤ 607255/10^6),
    mul_le_mul_of_nonneg_left hmass (sq_nonneg n), mul_lt_mul_of_pos_right hbase (sq_pos_of_pos hn0), sq_pos_of_pos hn0]

/-- The fraction of ordered pairs in the surviving graph at a positive threshold,
with the original number of vertices on each side as denominator. -/
noncomputable def denseTail (V W : Finset ℕ) (t : ℝ) : ℝ :=
  2/(V.card:ℝ)^2 * ∑ p ∈ speedPairs W,
    (Icc 0 (denseWeight V p)).indicator (fun _ => (1:ℝ)) t

theorem denseTail_eq_count (V W : Finset ℕ) {t : ℝ} (ht : 0 ≤ t) :
    denseTail V W t = 2*((speedPairs W).filter (fun p => t ≤ denseWeight V p)).card/(V.card:ℝ)^2 := by
  classical
  simp only [denseTail, indicator, mem_Icc, ht, true_and, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; ring

private theorem denseTail_integrable (V W : Finset ℕ) (a b : ℝ) : IntervalIntegrable (denseTail V W) volume a b := by
  have hi (p : ℕ × ℕ) : IntervalIntegrable ((Icc 0 (denseWeight V p)).indicator (fun _ => (1:ℝ))) volume a b := by
    rw [intervalIntegrable_iff]; exact (integrableOn_const (measure_Ioc_lt_top (μ := volume)).ne).indicator measurableSet_Icc
  have hh := IntervalIntegrable.sum (speedPairs W) (fun p _ => hi p)
  apply IntervalIntegrable.const_mul _ (2/(V.card:ℝ)^2)
  convert hh using 1; funext t; simp

theorem integral_denseTail (V W : Finset ℕ) (hW : W ⊆ V) (hn : 2 ≤ V.card) (hp : ∀ v ∈ V, 0 < v) :
    (∫ t in (0:ℝ)..607255/10^6, denseTail V W t) = 2*(∑ p ∈ speedPairs W, denseWeight V p)/(V.card:ℝ)^2 := by
  let C := (607255:ℝ)/10^6
  have hi (p : ℕ × ℕ) : IntervalIntegrable ((Icc 0 (denseWeight V p)).indicator (fun _ => (1:ℝ))) volume 0 C := by
    rw [intervalIntegrable_iff]; exact (integrableOn_const (measure_Ioc_lt_top (μ := volume)).ne).indicator measurableSet_Icc
  unfold denseTail
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun p _ => hi p)]
  have he (p : ℕ × ℕ) (h : p ∈ speedPairs W) :
      (∫ t in (0:ℝ)..C, (Icc 0 (denseWeight V p)).indicator (fun _ => (1:ℝ)) t) = denseWeight V p := by
    have H := Finset.mem_filter.mp h
    have hmem : p ∈ speedPairs V := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hW (Finset.mem_product.mp H.1).1, hW (Finset.mem_product.mp H.1).2⟩,H.2⟩
    have hsub : Icc 0 (denseWeight V p) ⊆ Icc (0:ℝ) C := Icc_subset_Icc le_rfl (denseWeight_le V hn hp hmem)
    have hpos : 0 ≤ denseWeight V p := le_max_left _ _
    rw [intervalIntegral.integral_of_le (by norm_num [C]), ← integral_Icc_eq_integral_Ioc, setIntegral_indicator measurableSet_Icc,
      inter_eq_right.mpr hsub, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le hpos, sub_zero]
  rw [Finset.sum_congr rfl he]; ring

/-- An upper envelope with smaller integral must fail at a positive threshold. -/
theorem dense_threshold_selection {V : Finset ℕ} (hn : 2 ≤ V.card) (hp : ∀ v ∈ V, 0 < v)
    (hfail : volume.real (uncovered V (1/(2*V.card))) ≤ 1/(2:ℝ)^117)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 (607255/10^6))
    (hcost : (∫ t in (0:ℝ)..607255/10^6, f t) ≤ 146684/10^6) :
    ∃ t ∈ Ioo (0:ℝ) (607255/10^6), f t < denseTail V (V \ hasClosePredecessor V (2^109)) t := by
  let W := V \ hasClosePredecessor V (2^109)
  by_contra! h
  have H := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0:ℝ) ≤ 607255/10^6)
    (denseTail_integrable V W _ _) hf h
  rw [integral_denseTail V W Finset.sdiff_subset hn hp] at H
  exact (not_lt_of_ge (H.trans hcost)) (dense_layer_mass hn hp hfail)

end LonelyRunner
