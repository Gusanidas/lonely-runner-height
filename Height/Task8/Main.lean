module

public import Height.Round2
public import Height.Task8.CircleBound

@[expose] public section
namespace Height.Work8

open Finset MeasureTheory Translation
open scoped Classical
noncomputable section

variable {d m N M : ℕ} (R : Fin m → Row d)

/-- Reduction of Lemma 6.1 to the grid conditioning and the parallel pair estimate. -/
theorem shift_of_conditioning_and_parallel {E : Set (Torus d)}
    (hN : 4 ≤ N) (hM : 1 ≤ M) [NeZero M]
    (divides : ∀ i, (R i).q ∣ M) (hreduced : ∀ i, reduced (R i))
    (hmoving : ∀ i, 1 < (R i).q) (hblock : ∀ i, (R i).forbid = Model.block N)
    (hE : MeasurableSet E) (hinv : Invariant M E)
    (hcondition : ∀ x, Fresh (activeAtoms (N := N) (M := M) R x)
      (atomEvent R divides) (shiftEdge R divides) (atomWeight R))
    (hparallel : ∀ i j, 1 < (R i).q.gcd (R j).q → ¬ transverse (R i).a (R j).a →
      (∫ x, pairCost (N := N) (M := M) R (shiftEdge R divides) i j x) ≤ (2 / (N : ℝ))^2) :
    (∫ x in E, Real.exp (-3 * ∑ i, Z N M (R i) x)) -
        9 / 2 * (2 / (N : ℝ)) ^ 2 * pairs (fun i => (R i).q) ≤
      volume.real (E ∩ formalSet M R) := by
  let edge := shiftEdge R divides
  let C := edgeCost (N := N) (M := M) R edge
  have hCi : Integrable C := by
    change Integrable (edgeCost R edge)
    rw [show edgeCost (N := N) (M := M) R edge = fun x => _ from
      funext (edgeCost_eq_pairCost R edge)]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      pairCost_integrable R edge i j
  have hCn (x : Torus d) : 0 ≤ C x := by
    rw [show C x = _ from edgeCost_eq_pairCost R edge x]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => pairCost_nonneg R edge i j x
  have hbound := charge_of_pair_bounds (N := N) (M := M) R edge (fun _ _ h => h.1)
    (fun i j h => by
      by_cases ht : transverse (R i).a (R j).a
      · exact pairCost_transverse R edge i j hN (by omega) (divides i) (divides j) ht
      · exact hparallel i j h ht)
  have h := shift_of_pointwise R hE hinv C hCi hCn _ hbound
    (fun x => pointwise_of_fresh R divides hreduced hmoving hblock edge x (hcondition x))
  simpa only [mul_assoc] using h

/-- The Haar estimate for incompatible atoms of a parallel row pair. -/
def ParallelGoal : Prop :=
  ∀ {N M d m : ℕ} [NeZero M] (R : Fin m → Row d) (divides : ∀ i, (R i).q ∣ M),
    4 ≤ N → (∀ i, reduced (R i)) → (∀ i, 1 < (R i).q) →
    ∀ i j, 1 < (R i).q.gcd (R j).q → ¬ transverse (R i).a (R j).a →
      (∫ x, pairCost (N := N) (M := M) R (shiftEdge R divides) i j x) ≤ (2 / (N : ℝ))^2

theorem result_of_parallel (hparallel : ParallelGoal) : Task8 := by
  refine ⟨?_, mean⟩
  intro N M d m R E hN hM hrows hE hinv
  have : NeZero M := ⟨by omega⟩
  let divides (i : Fin m) := (hrows i).2.1
  have hred (i : Fin m) := (hrows i).2.2.1
  have hmov (i : Fin m) := (hrows i).1
  have hblk (i : Fin m) := (hrows i).2.2.2
  exact shift_of_conditioning_and_parallel R hN hM divides hred hmov hblk hE hinv
    (fun x => grid_conditioning R divides hred (activeAtoms R x))
    (hparallel R divides hN hred hmov)

/-- Scalar form of the parallel estimate. The diagonal is included
    by taking equal periods and equal frequency factors. -/
def CircleGoal : Prop :=
  ∀ {N M q r : ℕ} [NeZero M] [NeZero q] [NeZero r] (k l : ℤ),
    4 ≤ N → q ∣ M → r ∣ M → 1 < q.gcd r → 0 < k → l ≠ 0 →
    q.Coprime k.natAbs → r.Coprime l.natAbs →
    circleCharge N M q r k l ≤ (2 / (N : ℝ))^2

theorem parallel_of_circle (hcircle : CircleGoal) : ParallelGoal := by
  intro N M d m hM R divides hN hred _ i j hg ht
  have : NeZero (R i).q := ⟨(R i).pos.ne'⟩
  have : NeZero (R j).q := ⟨(R j).pos.ne'⟩
  obtain ⟨k,u,hk,hu,hfac⟩ := factor_direction (R i).a (R i).nz
  have ht' : ¬ transverse u (R j).a := by
    rintro ⟨p,s,hps⟩
    apply ht ⟨p,s,?_⟩
    rw [hfac p, hfac s, mul_assoc, mul_assoc]
    exact fun he => hps (mul_left_cancel₀ hk.ne' he)
  obtain ⟨l, hfl⟩ := parallel_multiple hu ht'
  have hln : l ≠ 0 := by
    rintro rfl
    apply (R j).nz
    funext p
    rw [hfl, zero_mul]
    rfl
  rw [parallel_charge_eq_circle R divides (hred i) (hred j) hg ht hu hfac hfl]
  exact hcircle k l hN (divides i) (divides j) hg hk hln
    (reduced_scalar hu hfac (hred i)) (reduced_scalar hu hfl (hred j))

theorem result_of_circle (hcircle : CircleGoal) : Task8 :=
  result_of_parallel (parallel_of_circle hcircle)

theorem result : Task8 := by
  apply result_of_circle
  intro N M q r hM hq0 hr0 k l hN hq hr _ hk hl hqc hrc
  exact circle_charge_bound k l hN hq hr hk hl hqc hrc

end
end Height.Work8
