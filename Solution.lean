module

public import Height.Final
public import Mathlib

/-! Proofs of the five independently stated claims in Challenge. -/
@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 4096

namespace LonelyRunnerHeight

open Height Height.Schedule Height.Checking Filter Asymptotics

/-- Enumerate primitive subsets of the indicated interval. For each subset,
test the left endpoints of the allowed intervals, including isolated safe times. -/
def finiteTest (j B : ℕ) : Prop :=
  ∀ V ∈ Finset.powersetCard (j-1) (Finset.Icc 1 B), divisor V = 1 →
    ∃ v ∈ V, ∃ k ∈ Finset.range v, ∀ u ∈ V, pass j v k u

private lemma test_equiv {j : ℕ} (hj : 2 ≤ j) (B : ℕ) :
    test j B = true ↔ finiteTest j B := by
  rw [test_iff hj]
  constructor
  · intro h V mem prim
    obtain ⟨sub, card⟩ := Finset.mem_powersetCard.mp mem
    have hv : Valid j V := ⟨fun _ hv => (Finset.mem_Icc.mp (sub hv)).1, by omega⟩
    have safe := h V hv prim (Finset.sup_le fun _ hv => (Finset.mem_Icc.mp (sub hv)).2)
    simpa only [tuple, decide_eq_true_eq] using (tuple_iff hj hv).mpr safe
  · intro h V hv prim top
    have sub : V ⊆ Finset.Icc 1 B := fun _ hu =>
      Finset.mem_Icc.mpr ⟨hv.1 _ hu, (Finset.le_sup (f := id) hu).trans top⟩
    have mem : V ∈ Finset.powersetCard (j-1) (Finset.Icc 1 B) :=
      Finset.mem_powersetCard.mpr ⟨sub, by have := hv.2; omega⟩
    apply (tuple_iff hj hv).mp
    simpa only [tuple, decide_eq_true_eq] using h V mem prim

private lemma dyadic_rate (C : ℚ) :
    (fun j : ℕ => Real.log (dyadic C j : ℝ)) =O[atTop] phi := by
  rw [isBigO_iff]
  refine ⟨72 * (⌈C⌉₊ : ℝ), ?_⟩
  filter_upwards [eventually_ge_atTop 2] with j hj
  have one : (1 : ℝ) ≤ dyadic C j := by
    exact_mod_cast (show 1 ≤ dyadic C j by unfold dyadic; exact Nat.one_le_two_pow)
  rw [Real.norm_of_nonneg (Real.log_nonneg one),
    Real.norm_of_nonneg (Height.Work1.phi_positive (by omega)).le]
  exact dyadic_upper C hj

/-- With all smaller cases assumed, even a weak cover has bounded height.
The constants are explicit and common to all counts. -/
theorem weak_cover_bound :
    0 < coefficient ∧ 2 ≤ N₀ ∧
    ∀ (N : ℕ) (V : Speeds), N₀ ≤ N → Valid N V →
      (∀ j, 2 ≤ j → j < N → LR j) → WeakCover N V →
      Real.log (height V) ≤ (coefficient : ℝ) * phi N :=
  ⟨Height.height_and_descent.1, Height.height_and_descent.2.1,
    Height.height_and_descent.2.2.1⟩

/-- Without smaller cases, some strict majority has low height after its own normalization. -/
theorem majority (N : ℕ) (V : Speeds) (h : N₀ ≤ N) (hv : Valid N V) (hc : WeakCover N V) :
    ∃ S : Speeds, S ⊆ V ∧ (1/2 + 1/2^119 : ℝ) * N < S.card ∧
      Real.log (height S) ≤ Real.sqrt N :=
  Height.majority N V h hv hc

/-- Without smaller cases, a strict failure yields another failure with the stated
height bound. It keeps more than N/2 of the original speeds and can add new ones. -/
theorem descent (N : ℕ) (V : Speeds) (h : 2*N₀ ≤ N) (hv : Valid N V) (hf : ¬ Safe N V) :
    ∃ (M : ℕ) (U : Speeds), N < 2*M ∧ M ≤ N ∧ Valid M U ∧ ¬ Safe M U ∧
      N < 2*(V ∩ U).card ∧ Real.log (height U) ≤ ((coefficient : ℝ)+1) * phi M :=
  Height.height_and_descent.2.2.2 N V h hv hf

/-- Above the onset, the indicated finite tests suffice in place of the corresponding
integer cases. The cases below onset through the target remain on the right. -/
theorem finite_check (N : ℕ) :
    Through N ↔
      (∀ j, 2 ≤ j → j ≤ N → j < N₀ → LR j) ∧
      (∀ j, N₀ ≤ j → j ≤ N → finiteTest j (dyadic coefficient j)) := by
  rw [Height.large_checks_iff]
  refine and_congr_right fun _ => forall_congr' fun j =>
    forall_congr' fun hj => forall_congr' fun _ => ?_
  exact test_equiv (Height.height_and_descent.2.1.trans hj) _

/-- Logarithmic size of the same cutoff. In particular its ratio to j tends to zero. -/
theorem subexponential_cutoff :
    (∀ j : ℕ, 2 ≤ j → Real.log (dyadic coefficient j : ℝ) ≤
      72 * (⌈coefficient⌉₊ : ℝ) * phi j) ∧
    (fun j : ℕ => Real.log (dyadic coefficient j : ℝ)) =o[atTop] (fun j : ℕ => (j : ℝ)) := by
  refine ⟨fun j hj => dyadic_upper coefficient hj, ?_⟩
  exact (dyadic_rate coefficient).trans_isLittleO phi_sublinear

end LonelyRunnerHeight
