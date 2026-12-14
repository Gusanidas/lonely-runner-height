module

public import Height.Contracts
import Height.Task4.Budget
import Height.Task4.Clauses
import Height.Task4.Sparse
import Height.Task4.Vendor.CslibFrontier.Computability.Circuit.Boolean.Unbounded.BazziRazborovDNF

/-! From the Bazzi–Razborov CNF sandwich to exact uniform digits. -/
public section
namespace Height.Work4
open Cslib.BitString Cslib.Circuits.Boolean.Unbounded Cslib.Logic.PL

theorem result : Height.Task4 := by
  intro x μ hx hp _ hμ ι _ _ q hi hq m test hm ht
  have hx' : 16 ≤ x := (show 16 ≤ 2^32 by decide).trans hx
  let n := Fintype.card (ι × Fin (4*x))
  let e : ι × Fin (4*x) ≃ Fin n := Fintype.equivFin _
  have pos (i) := (hq i).1
  have hd := domination pos e (by omega) hi (fun i => (hq i).2)
  have hne (w : Word q) : (fiber e pos w).Nonempty := by
    by_contra h
    have hh := hd w
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, Nat.cast_zero, mul_zero] at hh
    exact (not_lt_of_ge hh) (mul_pos (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos))
  obtain ⟨ψ, hlen, heval⟩ := compile_tests e pos test hm ht (clause_budget hx')
  have hdeg : razborovDeg (2^(x^4)) (μ/32) ≤ x^110 := degree_budget hx' hp hμ
  obtain ⟨L, hL, U, hU, hb, hg⟩ := isGapSandwiched_cnf ψ hlen
    (Nat.one_le_two_pow) (show 0 < μ/32 by positivity)
  refine ⟨avg e pos L, avg_sparse e pos hne hdeg hL,
    avg e pos U, avg_sparse e pos hne hdeg hU, ?_,
    avg_gap e pos hne hp hd (fun b => (hb b).1.trans (hb b).2) hg⟩
  apply avg_bounds e pos hne
  intro b
  simpa only [bitVal, heval] using hb b

end Height.Work4
