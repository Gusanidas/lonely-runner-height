module

public import LonelyRunner.DyadicClasses
public import LonelyRunner.EulerConstants

@[expose] public section

namespace LonelyRunner

set_option maxRecDepth 4096
open Finset

theorem stop_exists {m n : ℕ} (hm : m ≤ 2^108) (hn : 2^108 < m*n) :
    ∃ z : ℕ × ℕ,n=z.1*z.2 ∧ 0 < z.1 ∧ 1 < z.2 ∧ m*z.1 ≤ 2^108 ∧ 2^108 < m*z.1*z.2.minFac := by
  obtain ⟨d,r,H⟩ := divisor_stopping hm hn; exact ⟨(d,r),H⟩

noncomputable def stoppedPart (m n : ℕ) : ℕ × ℕ :=
  if h : m ≤ 2^108 ∧ 2^108 < m*n then (stop_exists h.1 h.2).choose else (n,1)

theorem stoppedPart_spec {m n : ℕ} (hm : m ≤ 2^108) (hn : 2^108 < m*n) :
    let z := stoppedPart m n
    n=z.1*z.2 ∧ 0 < z.1 ∧ 1 < z.2 ∧ m*z.1 ≤ 2^108 ∧ 2^108 < m*z.1*z.2.minFac := by
  have H := (stop_exists hm hn).choose_spec
  simpa only [stoppedPart,dite_eq_left (And.intro hm hn)] using H

private theorem inside_small {u : ℕ} (h : ∀ p ∈ u.primeFactors,p ≤ 1270) : u.primeFactors ⊆ smallPrimes := by
  intro p hp; exact List.mem_toFinset.mpr (mem_smallPrimeTable.mpr ⟨h p hp,(Nat.mem_primeFactors.mp hp).1⟩)

private theorem small_prime (p : ℕ) (hp : p ∈ smallPrimes) : p.Prime :=
  (mem_smallPrimeTable.mp (List.mem_toFinset.mp hp)).2

private theorem signed_budget (T : Finset (ℕ × ℕ))
    (hT : ∀ z ∈ T,1 < z.1 ∧ 0 < z.2 ∧ z.1.Coprime z.2 ∧ z.1.primeFactors ⊆ smallPrimes ∧ z.2.primeFactors ⊆ smallPrimes) :
    (∑ z ∈ T,Real.sqrt (z.1.minFac:ℝ)/Real.sqrt ((z.1:ℝ)*z.2)) ≤ 4285100000000 :=
  (signed_smooth_overflow smallPrimes T small_prime hT).trans signed_euler_constant

/-- All edges overflowing while selecting the numerator, grouped by the two actual
unselected small factors. The stopping prime is the least divisor of the remaining numerator. -/
theorem numerator_overflow_cost {G L R F N U V S} (H : RatioGeometry G L R F N U V S)
    {E : SpeedEdges} (hE : E ⊆ G) (hU : 0 < U) (hV : 0 < V) (hS : 0 < S)
    (hover : ∀ z ∈ E,2^108 < (N z).1) :
    (E.card:ℝ) ≤ (1/Real.sqrt ((2:ℝ)^108)*4285100000000)*boxKernel (U*V/S)*Real.sqrt S*Real.sqrt ((L.card:ℝ)*R.card) := by
  let r := U*V/S
  let stop (z : ℕ × ℕ) := stoppedPart 1 (N z).1
  let key (z : ℕ × ℕ) := ((stop z).2,(N z).2)
  let Y := E.image key
  let w (a : ℕ × ℕ) := Real.sqrt (a.1.minFac:ℝ)/Real.sqrt ((a.1:ℝ)*a.2)
  let scale := 1/Real.sqrt ((2:ℝ)^108)
  let Z := boxKernel r*Real.sqrt S*Real.sqrt ((L.card:ℝ)*R.card)
  have hscale : 0 ≤ scale := by dsimp [scale]; positivity
  have hZ : 0 ≤ Z := mul_nonneg (mul_nonneg (boxKernel_nonneg r) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hspec (z : ℕ × ℕ) (hz : z ∈ E) := stoppedPart_spec (m := 1) (n := (N z).1) (by decide)
    (by simpa using hover z hz)
  have hs (z : ℕ × ℕ) (hz : z ∈ E) := H.small z (hE hz)
  have hY (a : ℕ × ℕ) (ha : a ∈ Y) :
      1 < a.1 ∧ 0 < a.2 ∧ a.1.Coprime a.2 ∧ a.1.primeFactors ⊆ smallPrimes ∧ a.2.primeFactors ⊆ smallPrimes := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨he,_,hr,_,_⟩ := hspec z hz
    obtain ⟨hn,hb,hcop,hs1,hs2⟩ := hs z hz
    have hdvd : (stop z).2 ∣ (N z).1 := ⟨(stop z).1,he.trans (mul_comm _ _)⟩
    exact ⟨hr,hb,hcop.coprime_dvd_left hdvd,(Nat.primeFactors_mono hdvd hn.ne').trans (inside_small hs1),inside_small hs2⟩
  have HH := signed_budget Y hY
  have allclasses : (E.card:ℝ) ≤ (∑ a ∈ Y,w a)*(scale*Z) := by
    rw [← one_mul (E.card:ℝ)]
    apply sum_label_cost E key w
    intro a ha
    let T := E.filter (fun z => key z=a)
    have hT (z : ℕ × ℕ) (hz : z ∈ T) := Finset.mem_filter.mp hz
    have hpart (z : ℕ × ℕ) (hz : z ∈ T) :
        (N z).1=(stop z).1*a.1 ∧ (N z).2=a.2 ∧ (stop z).1 ≤ 2^108 ∧ 2^108 < (stop z).1*a.1.minFac := by
      obtain ⟨hzE,he⟩ := hT z hz
      have hh := hspec z hzE
      have hkey₁ : (stop z).2=a.1 := (Prod.ext_iff.mp he).1
      have hkey₂ : (N z).2=a.2 := (Prod.ext_iff.mp he).2
      change (N z).1=(stop z).1*(stop z).2 ∧ _ at hh
      refine ⟨hh.1.trans (congrArg ((stop z).1*·) hkey₁),hkey₂,by simpa only [one_mul] using hh.2.2.2.1,?_⟩
      simpa only [stop,hkey₁,one_mul] using hh.2.2.2.2
    have ha' := hY a ha
    have h1 : (0:ℝ) < a.1 := by exact_mod_cast (Nat.zero_lt_one.trans ha'.1)
    have h2 : (0:ℝ) < a.2 := by exact_mod_cast ha'.2.1
    have hp : (0:ℝ) < a.1.minFac := by exact_mod_cast Nat.minFac_pos a.1
    let α := (a.1:ℝ)*2^108/a.1.minFac
    let β := (a.2:ℝ)
    have hα : 0 < α := by dsimp [α]; positivity
    have hβ : 0 < β := h2
    have Hc := labelled_distinct_bound H ((Finset.filter_subset _ E).trans hE) hU hV hS hα hβ (mul_pos hα hβ)
      (fun z hz => by
        obtain ⟨hN,hD,_,hstop⟩ := hpart z hz
        have hstop' : (2:ℝ)^108 ≤ ((stop z).1:ℝ)*a.1.minFac := by exact_mod_cast hstop.le
        have hA : α ≤ (N z).1 := by
          apply (div_le_iff₀ hp).mpr
          rw [hN,Nat.cast_mul]
          nlinarith only [mul_le_mul_of_nonneg_left hstop' h1.le]
        have hB : β=(N z).2 := by dsimp [β]; exact_mod_cast hD.symm
        exact ⟨hA,hB.le,mul_le_mul hA hB.le hβ.le (Nat.cast_nonneg _)⟩)
      (fun z hz z' hz' => by
        obtain ⟨hn₁,hd₁,hl₁,_⟩ := hpart z hz; obtain ⟨hn₂,hd₂,hl₂,_⟩ := hpart z' hz'
        have e1 : N z=(a.1*(stop z).1,a.2*1) := Prod.ext (hn₁.trans (mul_comm _ _)) (by simpa using hd₁)
        have e2 : N z'=(a.1*(stop z').1,a.2*1) := Prod.ext (hn₂.trans (mul_comm _ _)) (by simpa using hd₂)
        rw [e1,e2,quotientHeight_common (Nat.zero_lt_one.trans ha'.1) ha'.2.1 ((stop z).1,1) ((stop z').1,1)]
        have hh := (ratioHeight_le (stop z).1 (stop z').1).trans (max_le hl₁ hl₂)
        exact (by simpa [quotientHeight] using hh : quotientHeight ((stop z).1,1) ((stop z').1,1) ≤ 2^108).trans (by decide))
    have hratio : (U/α)*(V/β)/(S/(α*β))=r := by dsimp [r]; field_simp
    rw [hratio,Real.sqrt_div hS.le] at Hc
    have heq : Real.sqrt (α*β)=Real.sqrt ((a.1:ℝ)*a.2)*Real.sqrt ((2:ℝ)^108)/Real.sqrt (a.1.minFac:ℝ) := by
      have H : α*β=((a.1:ℝ)*a.2)*2^108/a.1.minFac := by dsimp [α,β]; ring
      rw [H,Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity)]
    rw [heq] at Hc
    rw [one_mul]; apply Hc.trans_eq
    dsimp [w,scale,Z]; simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]; ring
  exact allclasses.trans ((mul_le_mul_of_nonneg_right HH (mul_nonneg hscale hZ)).trans_eq (by ring))

end LonelyRunner
