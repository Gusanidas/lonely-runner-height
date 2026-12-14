module

public import LonelyRunner.PrimeProducts
public import Mathlib.Data.List.Intervals
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace LonelyRunner

/-- Count a prime candidate only when no available trial divisor excludes it. -/
def primePossible (n : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => if n < p*p then true else if n%p=0 then false else primePossible n ps

private theorem prime_possible {n : ℕ} (hn : n.Prime) (hl : 1270 < n) :
    ∀ ps : List ℕ, (∀ p ∈ ps, 2 ≤ p ∧ p ≤ 1270) → primePossible n ps = true := by
  intro ps; induction ps with
  | nil => simp [primePossible]
  | cons p ps ih =>
    intro h
    obtain ⟨hp,hp'⟩ := h p (List.mem_cons_self ..)
    have hmod : n%p ≠ 0 := by
      intro hd
      rcases (Nat.dvd_prime hn).mp (Nat.dvd_of_mod_eq_zero hd) with he|he <;> omega
    simp [primePossible,hmod,ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    
def smallDivisors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31]

/-- A base-1024 digit gives one trial divisor for each candidate left by the small wheel.
An invalid digit counts the candidate. A prime is always counted. -/
def witnessCount : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | width+1, n, digits =>
    if primePossible n smallDivisors then
      let d := digits%1024
      (if 1 < d ∧ n%d=0 then 0 else 1) + witnessCount width (n+1) (digits/1024)
    else witnessCount width (n+1) digits

private def actual (n w : ℕ) := (List.range' n w).countP (fun p => decide p.Prime)

private theorem witnessCount_upper (width n digits : ℕ) (hl : 1270 < n) :
    actual n width ≤ witnessCount width n digits := by
  induction width generalizing n digits with
  | zero => simp [actual,witnessCount]
  | succ w ih =>
    rw [actual,List.range'_succ,List.countP_cons,witnessCount]
    have hn' : 1270 < n+1 := by omega
    by_cases h : n.Prime
    · have hsmall : ∀ p ∈ smallDivisors, 2 ≤ p ∧ p ≤ 1270 := by decide +kernel
      have H := prime_possible h hl _ hsmall
      have hd : ¬(1 < digits%1024 ∧ n%(digits%1024)=0) := by
        intro hd
        have hle := Nat.mod_lt digits (by decide : 0 < 1024)
        rcases (Nat.dvd_prime h).mp (Nat.dvd_of_mod_eq_zero hd.2) with e|e <;> omega
      simp only [h,decide_true,ite_true,H,hd,ite_false]
      have HH := ih (n+1) (digits/1024) hn'; dsimp [actual] at HH; omega
    · by_cases hh : primePossible n smallDivisors = true
      · simpa [actual,h,hh] using (ih (n+1) (digits/1024) hn').trans
          (Nat.le_add_left _ (if 1 < digits%1024 ∧ n%(digits%1024)=0 then 0 else 1))
      · simpa [actual,h,hh] using ih (n+1) digits hn'

/-- Consecutive short blocks keep the witness integers and kernel recursion bounded. -/
def coveredWidth (chunks : List (ℕ × ℕ)) := (chunks.map Prod.fst).sum

def coveredCount (n : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (width,digits)::rest => witnessCount width n digits+coveredCount (n+width) rest

private theorem cover_upper (n : ℕ) (cs : List (ℕ × ℕ)) (hn : 1270 < n) :
    actual n (coveredWidth cs) ≤ coveredCount n cs := by
  induction cs generalizing n with
  | nil => simp [actual,coveredWidth,coveredCount]
  | cons c cs ih =>
    obtain ⟨w,d⟩ := c
    change (List.range' n (w+coveredWidth cs)).countP _ ≤ witnessCount w n d+coveredCount (n+w) cs
    rw [← List.range'_append_1,List.countP_append]
    exact Nat.add_le_add (witnessCount_upper w n d hn) (ih (n+w) (by omega))

theorem covered_prime_count {lo hi : ℕ} (chunks : List (ℕ × ℕ)) (hl : 1270 < lo)
    (hw : lo+coveredWidth chunks=hi) :
    ((Finset.Ico lo hi).filter Nat.Prime).card ≤ coveredCount lo chunks := by
  let L := (List.range' lo (coveredWidth chunks)).filter (fun n => decide n.Prime)
  have hsub : (Finset.Ico lo hi).filter Nat.Prime ⊆ L.toFinset := by
    intro n hn
    obtain ⟨hn,hp⟩ := Finset.mem_filter.mp hn
    have H := Finset.mem_Ico.mp hn
    apply List.mem_toFinset.mpr; apply List.mem_filter.mpr
    exact ⟨List.mem_range'_1.mpr ⟨H.1,hw ▸ H.2⟩,decide_eq_true hp⟩
  have H := Finset.card_le_card hsub |>.trans_eq (List.toFinset_card_of_nodup ((List.nodup_range' ..).filter _))
  apply H.trans; dsimp [L]; rw [← List.countP_eq_length_filter]; exact cover_upper _ _ hl

end LonelyRunner
