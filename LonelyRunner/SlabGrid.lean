module

public import LonelyRunner.SlabTable

@[expose] public section

namespace LonelyRunner

def gridValueOK (i : ℕ) : Bool :=
  let center := denseDeviationQ ((2*(i:ℚ)+1)/192)
  let err := (1194600:ℚ)/(10^6*192)
  decide ((slabLower i:ℚ)/2^28 ≤ center-err ∧ center+err ≤ (slabUpper i:ℚ)/2^28)

/-- Largest slab whose lower endpoint is compatible with the height, area and
deviation tests at this coordinate cell. -/
def slabLevel (i k : ℕ) : ℕ :=
  let h := if i+k=0 then 63 else min 63 (1194600*96*64/(607255*(i+k)))
  let gap := slabUpper i - slabLower k
  if gap < 0 then 0 else
    let area := i^2-(k+1)^2
    if area=0 then h else min h (gap.toNat*96^2*64*10^6/(2^28*607255*area))

def slabPairOK (i k : ℕ) : Bool :=
  let j := slabLevel i k
  decide (j < 6 ∨ (i+k+2 ≤ slabHeight j ∧ (i+1)^2-k^2 ≤ slabArea j))

def firstSlabIndex (i : ℕ) := i-(1+56000/i)
def lastSlabIndex (i : ℕ) := min i (2016-i)

theorem slab_candidates {i k : ℕ} (hk : k ≤ i) (hh : i+k ≤ 2016) (ha : i*(i-(k+1)) ≤ 56000) :
    firstSlabIndex i ≤ k ∧ k ≤ lastSlabIndex i := by
  unfold firstSlabIndex lastSlabIndex
  refine ⟨?_,le_min hk (by omega)⟩
  by_cases hi : i=0
  · subst i; simp
  have H := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hi)).mpr ((Nat.mul_comm _ _).le.trans ha)
  omega

set_option maxHeartbeats 0 in
theorem slab_monotone_limits : ∀ i j : Fin 64, 6 ≤ i.val → i.val ≤ j.val →
    slabHeight j.val ≤ slabHeight i.val ∧ slabArea j.val ≤ slabArea i.val := by decide +kernel

end LonelyRunner
