module

public import LonelyRunner.PrimeBlocks

@[expose] public section

namespace LonelyRunner

open Finset

/-- The two consequences of reference-level concentration used in the arithmetic certificates. -/
def FeasibleMissing (p : ℕ) (t : ℝ) : Prop :=
  let x := primeDecay p
  0 ≤ t ∧ t ≤ 1-(1-(2*Real.sqrt x/(1-Real.sqrt x))^(6/10:ℝ))^(5/2:ℝ) ∧
    ∀ T, t ≤ T → 0 < 14/10-4/10*T-T^(4/10:ℝ) →
       t ≤ (2*(2*x/(1-x))^(3/10:ℝ)/(14/10-4/10*T-T^(4/10:ℝ)))^(10/3:ℝ)

def primeChain (finish : ℕ) : ℕ → List PrimeBlock → Bool
  | start, [] => decide (start=finish)
  | start,b::bs => decide (b.lower=start) && primeChain finish b.upper bs

def relNumerator (bs : List PrimeBlock) := (bs.map (fun b => b.count*b.rel)).sum
def absNumerator (bs : List PrimeBlock) := (bs.map (fun b => b.count*b.absCost)).sum

private theorem block_sum {b : PrimeBlock} (hn : b.Numeric) (hc : b.Counted) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ b.lower ≤ p ∧ p < b.upper) (t : ℕ → ℝ)
    (ht : ∀ p ∈ P, FeasibleMissing p (t p)) :
    (∑ p ∈ P,(t p)^(14/10:ℝ)) ≤ (b.count:ℝ)*(PrimeBlock.q b.rel:ℝ) ∧
    (∑ p ∈ P,(t p)^2) ≤ (b.count:ℝ)*(PrimeBlock.q b.absCost:ℝ) := by
  have H (p : ℕ) (hm : p ∈ P) := b.costs hn (hp p hm).2.1 (ht p hm).1 (ht p hm).2.1 (ht p hm).2.2
  have hcard : (P.card:ℝ) ≤ b.count := by
    exact_mod_cast (Finset.card_le_card (show P ⊆ (Finset.Ico b.lower b.upper).filter Nat.Prime from fun p hm =>
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (hp p hm).2,(hp p hm).1⟩)).trans (b.card hc)
  constructor
  · have HH := Finset.sum_le_sum (s := P) (fun p hp => (H p hp).1)
    rw [Finset.sum_const,nsmul_eq_mul] at HH
    exact HH.trans (mul_le_mul_of_nonneg_right hcard (by dsimp [PrimeBlock.q]; positivity))
  · have HH := Finset.sum_le_sum (s := P) (fun p hp => (H p hp).2)
    rw [Finset.sum_const,nsmul_eq_mul] at HH
    exact HH.trans (mul_le_mul_of_nonneg_right hcard (by dsimp [PrimeBlock.q]; positivity))

/-- The certified two-cost envelope on a whole prime band, summed over an arbitrary set of primes. -/
theorem prime_band_cost (bs : List PrimeBlock) (lo hi : ℕ) (P : Finset ℕ) (t : ℕ → ℝ)
    (hchain : primeChain hi lo bs=true) (hv : ∀ b ∈ bs,b.Numeric ∧ b.Counted)
    (hp : ∀ p ∈ P,p.Prime ∧ lo ≤ p ∧ p < hi) (ht : ∀ p ∈ P, FeasibleMissing p (t p)) :
    (∑ p ∈ P,(t p)^(14/10:ℝ)) ≤ (relNumerator bs:ℝ)/2^64 ∧
    (∑ p ∈ P,(t p)^2) ≤ (absNumerator bs:ℝ)/2^64 := by
  induction bs generalizing P lo with
  | nil =>
    have H : lo=hi := of_decide_eq_true hchain
    have H' : P=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun p hm => (hp p hm).2.2.not_ge (H ▸ (hp p hm).2.1))
    simp [H',relNumerator,absNumerator]
  | cons b bs ih =>
    obtain ⟨hb,hbs⟩ := Bool.and_eq_true_iff.mp hchain
    have heq : b.lower=lo := of_decide_eq_true hb
    let A := P.filter (· < b.upper)
    let B := P.filter (fun p => ¬p < b.upper)
    have hA := block_sum (hv b (List.mem_cons_self ..)).1 (hv b (List.mem_cons_self ..)).2 A
      (fun p hm => ⟨(hp p (Finset.mem_filter.mp hm).1).1,heq ▸ (hp p (Finset.mem_filter.mp hm).1).2.1,(Finset.mem_filter.mp hm).2⟩)
      t (fun p hm => ht p (Finset.mem_filter.mp hm).1)
    have hB := ih b.upper B hbs (fun b' h => hv b' (List.mem_cons_of_mem _ h))
      (fun p hm => ⟨(hp p (Finset.mem_filter.mp hm).1).1,le_of_not_gt (Finset.mem_filter.mp hm).2,(hp p (Finset.mem_filter.mp hm).1).2.2⟩)
      (fun p hm => ht p (Finset.mem_filter.mp hm).1)
    have hsplit (f : ℕ → ℝ) : (∑ p ∈ P,f p) = (∑ p ∈ A,f p)+(∑ p ∈ B,f p) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    constructor
    · rw [hsplit]; apply (add_le_add hA.1 hB.1).trans_eq
      simp only [relNumerator,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,PrimeBlock.q,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat]; ring
    · rw [hsplit]; apply (add_le_add hA.2 hB.2).trans_eq
      simp only [absNumerator,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,PrimeBlock.q,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat]; ring

theorem primeBlock_cons {b : PrimeBlock} {bs : List PrimeBlock} (h : b.Numeric ∧ b.Counted)
    (hs : ∀ c ∈ bs, c.Numeric ∧ c.Counted) : ∀ c ∈ b::bs,c.Numeric ∧ c.Counted :=
  List.forall_mem_cons.mpr ⟨h,hs⟩

end LonelyRunner
