module

public import Height.Task6.Retained
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Int.GCD

/-! The complete rational centre grids and the multiplicity of their differences. -/
@[expose] public section
noncomputable section
namespace Height.Work6

open Finset
open scoped Classical

theorem mul_div_gcd_eq_lcm (u v : ℕ) :
    u * (v / u.gcd v) = u.lcm v := by
  by_cases h : u.gcd v = 0
  · obtain ⟨rfl, rfl⟩ := Nat.gcd_eq_zero_iff.mp h
    simp
  · apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h)
    calc
      _ = u * (u.gcd v * (v / u.gcd v)) := by ring
      _ = u * v := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)]
      _ = _ := (Nat.gcd_mul_lcm u v).symm

/-- Inclusion of a centre grid into a grid with a multiple of its order. -/
def gridInclusion {u l : ℕ} (h : u ∣ l) : ZMod u →+ ZMod l :=
  ZMod.lift u ⟨zmultiplesHom (ZMod l) (↑(l / u)), by
    simp only [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul]
    rw [Nat.mul_div_cancel' h, ZMod.natCast_self]⟩

theorem gridInclusion_apply {u l : ℕ} (h : u ∣ l) (j : ℤ) :
    gridInclusion h (j : ZMod u) = ((j * ((l/u : ℕ) : ℤ) : ℤ) : ZMod l) := by
  simp only [gridInclusion, ZMod.lift_coe, zmultiplesHom_apply, zsmul_eq_mul,
    Int.cast_mul, Int.cast_natCast]

theorem gridInclusion_centre {u l : ℕ} [NeZero u] [NeZero l] (h : u ∣ l) (j : ZMod u) :
    ZMod.toAddCircle (gridInclusion h j) = ZMod.toAddCircle j := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective j
  rw [gridInclusion_apply, ZMod.toAddCircle_intCast, ZMod.toAddCircle_intCast]
  have heu : (u:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne u)
  have hel : (l:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne l)
  have he : (u:ℝ) * ((l/u : ℕ):ℝ) = l := by exact_mod_cast Nat.mul_div_cancel' h
  congr 1
  rw [Int.cast_mul, Int.cast_natCast]
  field_simp
  calc
    _ = (k:ℝ)*((u:ℝ)*((l/u:ℕ):ℝ)) := by ring
    _ = _ := by rw [he]

def gridDifference (u v : ℕ) : ZMod u × ZMod v →+ ZMod (u.lcm v) :=
  (gridInclusion (Nat.dvd_lcm_left u v)).comp (AddMonoidHom.fst _ _) -
    (gridInclusion (Nat.dvd_lcm_right u v)).comp (AddMonoidHom.snd _ _)

theorem gridDifference_centre {u v : ℕ} [NeZero u] [NeZero v] [NeZero (u.lcm v)]
    (a : ZMod u) (b : ZMod v) :
    ZMod.toAddCircle (gridDifference u v (a,b)) = ZMod.toAddCircle a - ZMod.toAddCircle b := by
  simp [gridDifference, gridInclusion_centre]

theorem gridDifference_surjective {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    Function.Surjective (gridDifference u v) := by
  let g := u.gcd v
  let l := u.lcm v
  let a := v / g
  let b := u / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hu
  have hlu : l / u = a := by
    change u.lcm v / u = v / u.gcd v
    rw [← mul_div_gcd_eq_lcm, Nat.mul_div_cancel_left _ hu]
  have hlv : l / v = b := by
    change u.lcm v / v = u / u.gcd v
    rw [Nat.lcm_comm, ← mul_div_gcd_eq_lcm, Nat.mul_div_cancel_left _ hv, Nat.gcd_comm]
  have hab : a.gcd b = 1 :=
    (Nat.gcd_comm a b).trans (Nat.coprime_div_gcd_div_gcd hg)
  have he : (a:ℤ) * a.gcdA b + (b:ℤ) * a.gcdB b = 1 := by
    simpa [hab] using (Nat.gcd_eq_gcd_ab a b).symm
  intro j
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective j
  refine ⟨((k*a.gcdA b : ℤ), (-k*a.gcdB b : ℤ)), ?_⟩
  change gridInclusion (Nat.dvd_lcm_left u v) ((k*a.gcdA b : ℤ) : ZMod u) -
    gridInclusion (Nat.dvd_lcm_right u v) ((-k*a.gcdB b : ℤ) : ZMod v) = _
  rw [gridInclusion_apply, gridInclusion_apply, ← Int.cast_sub]
  change ((↑(k * a.gcdA b * ((l/u : ℕ):ℤ) -
    (-k * a.gcdB b) * ((l/v : ℕ):ℤ)) : ZMod l) = (k : ZMod l))
  rw [hlu, hlv]
  congr 1
  linear_combination k * he

/-- Every difference on the least common multiple grid occurs gcd(u,v) times. -/
theorem gridDifference_card {u v : ℕ} [NeZero u] [NeZero v] [NeZero (u.lcm v)]
    (j : ZMod (u.lcm v)) :
    Fintype.card {p : ZMod u × ZMod v // gridDifference u v p = j} = u.gcd v := by
  classical
  let f := gridDifference u v
  have hf := gridDifference_surjective (NeZero.pos u) (NeZero.pos v)
  have hcard (z : ZMod (u.lcm v)) :
      Fintype.card {p : ZMod u × ZMod v // f p = z} = Fintype.card f.ker := by
    exact Fintype.card_congr (f.fiberEquivKerOfSurjective hf z)
  have he := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Fintype.card_sigma, Fintype.card_prod, ZMod.card, ZMod.card] at he
  simp_rw [hcard] at he
  rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul] at he
  change Fintype.card {p : ZMod u × ZMod v // f p = j} = _
  rw [hcard]
  apply Nat.eq_of_mul_eq_mul_left (NeZero.pos (u.lcm v))
  change u.lcm v * Fintype.card f.ker = u * v at he
  rw [he, Nat.mul_comm (u.lcm v), Nat.gcd_mul_lcm]

end Height.Work6
