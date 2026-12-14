module

public import Height.Contracts
public import Height.Task3.Rank
public import Height.Task3.Growth
public import Height.Task3.Substitute
public import Height.Task3.Cap

/-! Design rank and bounded recovery for Proposition 5.1. -/
public section
namespace Height.Work3
open Matrix

theorem recoveryBound : RecoveryGoal := by
  intro n m r d x γ B C v b hg _ hm hmn hx hlog hxg D hB hC hsol
  have hx' : 128 ≤ x := le_trans (by decide : 128 ≤ 2^32) hx
  have hmx : m < 2^x := by
    have ht : m < 2*n := by omega
    exact ht.trans_le ((Nat.le_self_pow (by decide : 32 ≠ 0) (2*n)).trans hlog)
  have run := shortRun D hm hmn hxg hx' hmx
  let T : ℕ := 2^(x^114)
  have ht : 1 ≤ T := Nat.pow_pos (by decide)
  obtain ⟨S, hs, ⟨p⟩⟩ := chartFromRun ht hB hC run
  have hv : B *ᵥ (fun j => (v j : ℤ)) = C *ᵥ (fun l => (b l : ℤ)) := funext hsol
  obtain ⟨he, hf⟩ := p.bounds D hB hC
  have hk : (rat p.E).rank ≤ S.card := by
    simpa only [Fintype.card_coe] using (rat p.E).rank_le_card_width
  exact recoverChart p hv he hf (rankBound B hg hm hmn D) (heightCap hx' hk hs)

theorem result : Height.Task3 := ⟨rankBound, recoveryBound⟩

end Height.Work3
