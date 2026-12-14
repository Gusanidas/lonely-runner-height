module

public import LonelyRunner.PrimeIteration
public import LonelyRunner.PrimeBlockCount

@[expose] public section

namespace LonelyRunner

def stepsValid (arm T : ℚ) : List PrimeStep → Bool
  | [] => true
  | s::ss => decide (s.Valid arm T) && stepsValid arm s.next ss

def lastStep (T : ℚ) : List PrimeStep → ℚ
  | [] => T
  | s::ss => lastStep s.next ss

private theorem iterate_list {t h : ℝ} (hh : 0 ≤ h) (arm : ℚ) (hhb : h ≤ arm)
    (hu : ∀ U, t ≤ U → 0 < 14/10-4/10*U-U^(4/10:ℝ) →
       t ≤ (2*h/(14/10-4/10*U-U^(4/10:ℝ)))^(10/3:ℝ)) :
    ∀ (steps : List PrimeStep) (T : ℚ), t ≤ T → stepsValid arm T steps=true → t ≤ (lastStep T steps:ℝ) := by
  intro steps
  induction steps with
  | nil => intro T hT _; exact hT
  | cons s ss ih =>
    intro T hT h
    obtain ⟨hs,hss⟩ := Bool.and_eq_true_iff.mp h
    exact ih s.next (s.bound (of_decide_eq_true hs) hT hh hhb hu) hss

/-- All rational fields are numerators with denominator `2^64`. Each block supplies explicit
bounds for the seed, its decreasing iterates, and the two discarded-mass costs. -/
structure PrimeBlock where
  lower : ℕ
  upper : ℕ
  count : ℕ
  decay : ℕ
  root : ℕ
  off : ℕ
  arm : ℕ
  start : ℕ
  rel : ℕ
  absCost : ℕ
  iterates : List (ℕ × ℕ)
  chunks : List (ℕ × ℕ)
  deriving Inhabited

def PrimeBlock.q (n : ℕ) : ℚ := (n:ℚ)/2^64
def PrimeBlock.seed (b : PrimeBlock) : PrimeSeed := ⟨b.lower,q b.decay,q b.root,q b.off,q b.arm,q b.start⟩
def PrimeBlock.steps (b : PrimeBlock) := b.iterates.map (fun v => (⟨q v.1,q v.2⟩:PrimeStep))
def PrimeBlock.bound (b : PrimeBlock) := lastStep (q b.start) b.steps

def PrimeBlock.Numeric (b : PrimeBlock) : Prop :=
  b.seed.Valid ∧ stepsValid (q b.arm) (q b.start) b.steps = true ∧
    0 ≤ b.bound ∧ b.bound^7 ≤ (q b.rel)^5 ∧ b.bound^2 ≤ q b.absCost

instance (b : PrimeBlock) : Decidable b.Numeric := by unfold PrimeBlock.Numeric; infer_instance

def PrimeBlock.Counted (b : PrimeBlock) : Prop :=
  1270 < b.lower ∧ b.lower+coveredWidth b.chunks=b.upper ∧ coveredCount b.lower b.chunks ≤ b.count

instance (b : PrimeBlock) : Decidable b.Counted := by unfold PrimeBlock.Counted; infer_instance

theorem PrimeBlock.card {b : PrimeBlock} (h : b.Counted) :
    ((Finset.Ico b.lower b.upper).filter Nat.Prime).card ≤ b.count := by
  exact (covered_prime_count b.chunks h.1 h.2.1).trans h.2.2

/-- Numerical witnesses for a block apply to every feasible reference law at its primes. -/
theorem PrimeBlock.iterated {b : PrimeBlock} (h : b.Numeric) {p : ℕ} (hp : b.lower ≤ p) {t : ℝ} 
    (hs : t ≤ 1-(1-(2*Real.sqrt (primeDecay p)/(1-Real.sqrt (primeDecay p)))^(6/10:ℝ))^(5/2:ℝ))
    (hi : ∀ T, t ≤ T → 0 < 14/10-4/10*T-T^(4/10:ℝ) →
        t ≤ (2*(2*primeDecay p/(1-primeDecay p))^(3/10:ℝ)/(14/10-4/10*T-T^(4/10:ℝ)))^(10/3:ℝ)) :
    t ≤ (b.bound:ℝ) := by
  obtain ⟨hv,hs',_⟩ := h
  have H := PrimeSeed.bounds hv hp
  have hpos : 0 ≤ (2*primeDecay p/(1-primeDecay p))^(3/10:ℝ) :=
    Real.rpow_nonneg (div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg p) _)) (sub_nonneg.mpr (H.1.trans
      (by exact_mod_cast hv.2.2.1.le : (b.seed.decay:ℝ) ≤ 1)))) _
  have hbound := iterate_list hpos (q b.arm) H.2.1 hi b.steps (q b.start) (hs.trans H.2.2) hs'
  change t ≤ (b.bound:ℝ) at hbound
  exact hbound

theorem PrimeBlock.costs {b : PrimeBlock} (h : b.Numeric) {p : ℕ} (hp : b.lower ≤ p) {t : ℝ} (ht : 0 ≤ t)
    (hs : t ≤ 1-(1-(2*Real.sqrt (primeDecay p)/(1-Real.sqrt (primeDecay p)))^(6/10:ℝ))^(5/2:ℝ))
    (hi : ∀ T, t ≤ T → 0 < 14/10-4/10*T-T^(4/10:ℝ) →
        t ≤ (2*(2*primeDecay p/(1-primeDecay p))^(3/10:ℝ)/(14/10-4/10*T-T^(4/10:ℝ)))^(10/3:ℝ)) :
    t^(14/10:ℝ) ≤ (q b.rel:ℝ) ∧ t^2 ≤ (q b.absCost:ℝ) := by
  have hbound := b.iterated h hp hs hi
  obtain ⟨_,_,hb,hr,ha⟩ := h
  have hb' : (0:ℝ) ≤ b.bound := by exact_mod_cast hb
  have hrel : (0:ℝ) ≤ (q b.rel:ℝ) := by dsimp [q]; positivity
  have hh := rpow_upper_witness (a := 7) (b := 5) hb' hrel (by decide) (by exact_mod_cast hr)
  have H1 := Real.rpow_le_rpow ht hbound (by norm_num : (0:ℝ) ≤ 14/10)
  exact ⟨H1.trans (by norm_num at hh ⊢; exact hh),(pow_le_pow_left₀ ht hbound 2).trans (by exact_mod_cast ha)⟩

end LonelyRunner
