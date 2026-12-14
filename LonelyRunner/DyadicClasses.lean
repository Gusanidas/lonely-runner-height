module

public import LonelyRunner.ClassCosts
public import LonelyRunner.DyadicTail

@[expose] public section

open Finset
namespace LonelyRunner

private def edgeBin (N : ℕ × ℕ → ℕ × ℕ) (z : ℕ × ℕ) := (Nat.log 2 (N z).1,Nat.log 2 (N z).2)

private theorem bin_bounds {n : ℕ} (hn : 0 < n) :
    2^Nat.log 2 n ≤ n ∧ n < 2^(Nat.log 2 n+1) :=
  ⟨Nat.pow_log_le_self _ hn.ne',Nat.lt_pow_succ_log_self (by decide) _⟩

private theorem fixed_bin {N : ℕ × ℕ → ℕ × ℕ} {z ij : ℕ × ℕ} (h : edgeBin N z=ij)
    (hp : 0 < (N z).1 ∧ 0 < (N z).2) :
    (2^ij.1 ≤ (N z).1 ∧ (N z).1 < 2^(ij.1+1)) ∧ (2^ij.2 ≤ (N z).2 ∧ (N z).2 < 2^(ij.2+1)) := by
  subst ij; exact ⟨bin_bounds hp.1,bin_bounds hp.2⟩

private theorem exponent_bounds {i j a b m k : ℕ} (h₁ : 2^i ≤ a ∧ a < 2^(i+1)) (h₂ : 2^j ≤ b ∧ b < 2^(j+1))
    (hl : 2^m < a*b) (hh : a*b ≤ 2^k) : m-1 ≤ i+j ∧ i+j ≤ k := by
  have H := (Nat.mul_le_mul h₁.1 h₂.1).trans hh
  rw [← pow_add] at H
  have H' := hl.trans (Nat.mul_lt_mul_of_lt_of_le h₁.2 h₂.2.le (by positivity))
  rw [← pow_add] at H'
  have h₃ : m < (i+1)+(j+1) := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp H'
  exact ⟨by omega,(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp H⟩

/-- Group a finite family by a label and sum a per-label bound. -/
theorem sum_label_cost {ι κ : Type*} [DecidableEq κ] (E : Finset ι) (key : ι → κ) (w : κ → ℝ)
    {s C : ℝ} (hf : ∀ j ∈ E.image key,s*((E.filter (fun z => key z=j)).card:ℝ) ≤ w j*C) :
    s*E.card ≤ (∑ j ∈ E.image key,w j)*C := by
  have H := Finset.sum_le_sum hf
  rw [← Finset.mul_sum,← Finset.sum_mul,← Nat.cast_sum,← Finset.card_eq_sum_card_image key E] at H
  exact H

/-- The moderately large dyadic classes use separation exponent 53. Beyond the
square-root cutoff they use distinctness, including unit endpoints. -/
theorem dyadic_groups_cost {G L R F N U V S} (H : RatioGeometry G L R F N U V S)
    {E : SpeedEdges} (hE : E ⊆ G) (hU : 0 < U) (hV : 0 < V) (hS : 0 < S)
    (fine : Bool) {s : ℝ} (hs1 : s ≤ 1)
    (hprod : ∀ z ∈ E,2^(if fine then 28 else 54) < (N z).1*(N z).2 ∧
      (N z).1*(N z).2 ≤ 2^(if fine then 54 else 108))
    (hmode : fine=true → s=31/1000 ∨ (s=1 ∧ ∀ z ∈ E,F z.1≠(1,1) ∧ F z.2≠(1,1))) :
    let r := U*V/S
    let D := if fine then separatedNorm r (286716773/10^10) (8678663/10^10) else boxKernel r
    s*E.card ≤ (tailQ (if fine then 27 else 53):ℝ)*D*Real.sqrt S*Real.sqrt ((L.card:ℝ)*R.card) := by
  let r := U*V/S
  let D := if fine then separatedNorm r (286716773/10^10) (8678663/10^10) else boxKernel r
  let X := E.image (edgeBin N)
  let w (ij : ℕ × ℕ) := 1/Real.sqrt ((2:ℝ)^(ij.1+ij.2))
  have hg (z : ℕ × ℕ) (hz : z ∈ E) := H.small z (hE hz)
  have he (ij : ℕ × ℕ) (hij : ij ∈ X) :
      (if fine then 27 else 53) ≤ ij.1+ij.2 ∧ ij.1+ij.2 ≤ (if fine then 54 else 108) := by
    obtain ⟨z,hz,h⟩ := Finset.mem_image.mp hij
    obtain ⟨h₁,h₂⟩ := fixed_bin h ⟨(hg z hz).1,(hg z hz).2.1⟩
    have H := exponent_bounds h₁ h₂ (hprod z hz).1 (hprod z hz).2
    cases fine <;> simpa using H
  have hC : 0 ≤ D*Real.sqrt S*Real.sqrt ((L.card:ℝ)*R.card) := by
    have hD : 0 ≤ D := by dsimp [D]; split; exact separatedNorm_nonneg (by norm_num) (by norm_num); exact boxKernel_nonneg r
    exact mul_nonneg (mul_nonneg hD (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hsum := dyadic_class_mass X (if fine then 27 else 53) (fun ij hij => (he ij hij).1)
  apply (sum_label_cost E (edgeBin N) w (C := D*Real.sqrt S*Real.sqrt ((L.card:ℝ)*R.card)) ?_).trans
  · exact (mul_le_mul_of_nonneg_right hsum hC).trans_eq (by ring)
  intro ij hij
  let T := E.filter (fun z => edgeBin N z=ij)
  have hb (z : ℕ × ℕ) (hz : z ∈ T) := fixed_bin (Finset.mem_filter.mp hz).2 ⟨(hg z (Finset.mem_filter.mp hz).1).1,(hg z (Finset.mem_filter.mp hz).1).2.1⟩
  have hT : T ⊆ G := (Finset.filter_subset _ E).trans hE
  let u : ℝ := 2^ij.1; let v : ℝ := 2^ij.2; let m : ℝ := 2^(ij.1+ij.2)
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hm : 0 < m := by dsimp [m]; positivity
  have hfac (z : ℕ × ℕ) (hz : z ∈ T) : u ≤ (N z).1 ∧ v ≤ (N z).2 ∧ m ≤ ((N z).1:ℝ)*(N z).2 := by
    have H := Nat.mul_le_mul (hb z hz).1.1 (hb z hz).2.1; rw [← pow_add] at H
    dsimp [u,v,m]; exact ⟨by exact_mod_cast (hb z hz).1.1,by exact_mod_cast (hb z hz).2.1,by exact_mod_cast H⟩
  have hratio : (U/u)*(V/v)/(S/m)=r := by dsimp [u,v,m,r]; rw [pow_add]; field_simp
  have h₁ : s*T.card ≤ D*Real.sqrt (S/m)*Real.sqrt ((L.card:ℝ)*R.card) := by
    cases fine with
    | true =>
      have hmode' := hmode rfl
      have hh : ij.1+ij.2 ≤ 54 := (he ij hij).2
      have H' := labelled_separated_bound H hT hU hV hS hu hv hm hfac (by decide : 56 ≤ 109) (by decide)
        (fun z hz z' hz' => (dyadic_small_class (hb z hz).1.2 (hb z' hz').1.2 (hb z hz).2.2 (hb z' hz').2.2).trans
          (Nat.pow_le_pow_right (by decide) (by simpa using (by omega : ij.1+ij.2+2 ≤ 56))))
        axis_interior_53.1 axis_interior_53.2 (by norm_num) (hmode'.imp_right (fun h => ⟨h.1,fun z hz => h.2 z (Finset.mem_filter.mp hz).1⟩))
      change s*T.card ≤ separatedNorm r (286716773/10^10) (8678663/10^10)*Real.sqrt (S/m)*Real.sqrt ((L.card:ℝ)*R.card)
      simpa only [hratio] using H'
    | false =>
      have H' := labelled_distinct_bound H hT hU hV hS hu hv hm hfac (fun z hz z' hz' => by
        have h1 := (hprod z (Finset.mem_filter.mp hz).1).2
        have h2 := (hprod z' (Finset.mem_filter.mp hz').1).2
        have J := dyadic_ratio_height (hb z hz).1.1 (hb z hz).1.2 (hb z' hz').1.1 (hb z' hz').1.2
          (hg z (Finset.mem_filter.mp hz).1).2.1 (hg z' (Finset.mem_filter.mp hz').1).2.1 h1 h2
        exact J.le.trans_eq (by norm_num))
      rw [hratio] at H'; exact (mul_le_of_le_one_left (Nat.cast_nonneg _) hs1).trans H'
  apply h₁.trans_eq
  dsimp only [w,m]; rw [Real.sqrt_div hS.le]; ring

end LonelyRunner
