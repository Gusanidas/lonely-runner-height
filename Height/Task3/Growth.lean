module

public import Height.Task3.Matching
import Mathlib.Tactic.Linarith

/-! Growth inside a peeled core and decay of the global unreached set. -/
public section
namespace Height.Work3
open Finset
open scoped Classical
variable {n m r x a : ℕ} {γ : ℝ} {B : Matrix (Fin r) (Fin m) ℤ}

private lemma degree_split (B : Matrix (Fin r) (Fin m) ℤ)
    {S R : Finset (Fin m)} (h : R ⊆ S) (j : Fin m) :
    deg B (S \ R) j + deg B R j = deg B S j := by
  simp only [deg, card_filter]
  exact sum_sdiff h

/-- Remove a low-degree vertex while retaining positive excess. Edges are directed. -/
private lemma peel (B : Matrix (Fin r) (Fin m) ℤ) (x : ℕ) (U : Finset (Fin m))
    (h : m * U.card < 2*x * edges B U U) :
    ∃ W ⊆ U, W.Nonempty ∧ ∀ j ∈ W, m ≤ 4*x * deg B W j := by
  by_cases hd : ∀ j ∈ U, m ≤ 4*x * deg B U j
  · refine ⟨U, Subset.rfl, nonempty_iff_ne_empty.mpr ?_, hd⟩
    rintro rfl
    simp [edges] at h
  obtain ⟨j, hj⟩ := not_forall.mp hd
  obtain ⟨hjU, hjd⟩ := not_imp.mp hj
  let V := U.erase j
  have he (T) : edges B V T + deg B T j = edges B U T :=
    sum_erase_add _ _ hjU
  have hle : deg B V j ≤ deg B U j :=
    card_le_card (filter_subset_filter _ (erase_subset _ _))
  have hu : edges B U U ≤ edges B V V + 2 * deg B U j := by
    have := he V
    have huu := he U
    rw [edges_flip B U V] at this
    omega
  have hv : m * V.card < 2*x * edges B V V := by
    have hc : V.card + 1 = U.card := card_erase_add_one hjU
    rw [← hc, Nat.mul_add, Nat.mul_one] at h
    nlinarith only [h, Nat.lt_of_not_ge hjd, Nat.mul_le_mul_left (2*x) hu]
  obtain ⟨W, hw, hW⟩ := peel B x V hv
  exact ⟨W, hw.trans (erase_subset _ _), hW⟩
termination_by U.card
decreasing_by exact card_erase_lt_of_mem hjU

/-- A block of p multiplicative steps at rate 1+1/p doubles the count,
unless the threshold has already been reached. -/
private lemma amplify {P : ℕ → ℕ → Prop} {p : ℕ} (hp : 0 < p)
    (step : ∀ a k, P a k → ∃ l, P (a+1) l ∧ (m ≤ p*l ∨ p*k + k ≤ p*l))
    (base : P a 1) (t : ℕ) :
    ∃ k, P (a + t*p) k ∧ (m ≤ p*k ∨ 2^t ≤ k) := by
  induction t with
  | zero => exact ⟨1, by simpa using base, Or.inr (by simp)⟩
  | succ t ih =>
    obtain ⟨k, hk, h⟩ := ih
    have block (i : ℕ) : ∃ l, P (a + t*p + i) l ∧ (m ≤ p*l ∨ p*k + i*k ≤ p*l) := by
      induction i with
      | zero => exact ⟨k, hk, Or.inr (by simp)⟩
      | succ i ih =>
        obtain ⟨l, hl, hl'⟩ := ih
        obtain ⟨q, hq, hq'⟩ := step _ _ hl
        refine ⟨q, hq, ?_⟩
        rcases hq' with hh|hh
        · exact Or.inl hh
        rcases hl' with hh'|hh'
        · exact Or.inl (by omega)
        have hkl := Nat.le_of_mul_le_mul_left (show p*k ≤ p*l by omega) hp
        right
        rw [Nat.succ_mul]
        omega
    obtain ⟨l, hl, hl'⟩ := block p
    rw [Nat.succ_mul, ← add_assoc]
    refine ⟨l, hl, ?_⟩
    rcases hl' with e|e
    · exact Or.inl e
    rcases h with h|h
    · exact Or.inl (by omega)
    right
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [pow_succ, mul_two, Nat.mul_add]
    have := Nat.mul_le_mul_left p h
    omega

/-- The reverse estimate for steps of cost b. -/
private lemma shrink {P : ℕ → ℕ → Prop} {p b : ℕ} (hp : 0 < p)
    (step : ∀ a k, P a k → ∃ l, P (a+b) l ∧ p*l + l ≤ p*k)
    (base : P 0 m) (t : ℕ) :
    ∃ k, P (t*p*b) k ∧ 2^t * k ≤ m := by
  induction t with
  | zero => exact ⟨m, by simpa using base, by simp⟩
  | succ t ih =>
    obtain ⟨k, hk, h⟩ := ih
    have block (i : ℕ) : ∃ l, P (t*p*b + i*b) l ∧ p*l + i*l ≤ p*k := by
      induction i with
      | zero => exact ⟨k, by simpa using hk, by simp⟩
      | succ i ih =>
        obtain ⟨l, hl, hl'⟩ := ih
        obtain ⟨q, hq, hq'⟩ := step _ _ hl
        have hql := Nat.le_of_mul_le_mul_left (show p*q ≤ p*l by omega) hp
        rw [Nat.succ_mul, ← add_assoc]
        refine ⟨q, hq, ?_⟩
        rw [Nat.succ_mul]
        have := Nat.mul_le_mul_left i hql
        omega
    obtain ⟨l, hl, hl'⟩ := block p
    rw [Nat.succ_mul, Nat.add_mul]
    refine ⟨l, hl, ?_⟩
    rw [pow_succ, mul_assoc]
    apply le_trans _ h
    apply Nat.mul_le_mul_left
    apply Nat.le_of_mul_le_mul_left _ hp
    rwa [two_mul, Nat.mul_add]

private lemma card_bound (S : Finset (Fin m)) : S.card ≤ m := by
  simpa using card_le_univ S

/-- Seed the core, then repeatedly use a single opposite label on its internal cut. -/
private lemma core (D : Design n γ B) (hm : 0 < m) (hx : 0 < x) (hmx : m ≤ 2^x)
    {R W : Finset (Fin m)} (hR : Can B a R) (hw : W.Nonempty)
    (hd : ∀ j ∈ W, m ≤ 4*x * deg B W j) :
    ∃ S ⊆ W, Can B (a+1 + x*(8*x)) (R ∪ S) ∧ m ≤ 8*x * S.card := by
  let P (c k : ℕ) := ∃ S ⊆ W, Can B c (R ∪ S) ∧ S.card = k
  obtain ⟨j, hj⟩ := hw
  have hbase : P (a+1) 1 := by
    refine ⟨{j}, singleton_subset_iff.mpr hj, hR.step j ?_, card_singleton _⟩
    intro i hi
    simpa only [mem_union, mem_singleton] using
      (show i ∈ R ∨ i = j ∨ ∃ k ∈ R, Link B i k j from
        (mem_union.mp hi).imp_right fun he => Or.inl (mem_singleton.mp he))
  have step (c k : ℕ) (h : P c k) : ∃ l, P (c+1) l ∧
      (m ≤ 8*x*l ∨ 8*x*k + k ≤ 8*x*l) := by
    obtain ⟨S, hS, hcan, rfl⟩ := h
    by_cases he : m ≤ 8*x*S.card
    · exact ⟨_, ⟨S, hS, hcan.weaken (Nat.le_succ _), rfl⟩, Or.inl he⟩
    have hdeg (v) (hv : v ∈ S) : m ≤ 8*x * deg B (W \ S) v := by
      have hh := hd v (hS hv)
      rw [← degree_split B hS v, Nat.mul_add] at hh
      have hs : deg B S v ≤ S.card := card_filter_le _ _
      nlinarith only [hh, Nat.lt_of_not_ge he, Nat.mul_le_mul_left (8*x) hs]
    have ht : m*S.card ≤ 8*x * edges B S (W \ S) := by
      unfold edges
      rw [mul_sum]
      simpa [mul_comm] using sum_le_sum hdeg
    obtain ⟨z, H, hH, hcount, hh⟩ := oneLabel D hm S (W \ S)
    rw [edges_flip] at hcount
    have hk : S.card ≤ 8*x*H.card := by
      apply Nat.le_of_mul_le_mul_left _ hm
      exact ht.trans ((Nat.mul_le_mul_left _ hcount).trans_eq (by ring))
    have hcan' : Can B (c+1) (R ∪ (S ∪ H)) := by
      refine hcan.step z ?_
      intro i hi
      rcases mem_union.mp hi with hi|hi
      · exact Or.inl (mem_union_left _ hi)
      rcases mem_union.mp hi with hi|hi
      · exact Or.inl (mem_union_right _ hi)
      obtain ⟨v, hv, hlink⟩ := hh i hi
      exact Or.inr (Or.inr ⟨v, mem_union_right _ hv, hlink⟩)
    obtain ⟨h1, h2⟩ := subset_sdiff.mp hH
    refine ⟨_, ⟨S ∪ H, union_subset hS h1, hcan', rfl⟩, Or.inr ?_⟩
    rw [card_union_of_disjoint h2.symm, Nat.mul_add]
    omega
  obtain ⟨k, ⟨S, hs, hc, rfl⟩, he⟩ := amplify (by omega : 0 < 8*x) step hbase x
  refine ⟨S, hs, hc, he.elim id fun e => ?_⟩
  exact (hmx.trans e).trans (Nat.le_mul_of_pos_left _ (by omega))

/-- A crossing step or a whole core phase. Both remove at least a 1/(8x)
fraction of the currently unreached vertices. -/
private lemma phase (D : Design n γ B) (hm : 0 < m) (hmn : m ≤ n) (hg : 12 ≤ γ*x)
    (hx : 0 < x) (hmx : m ≤ 2^x) {R : Finset (Fin m)} (hR : Can B a R) :
    ∃ S ⊆ univ \ R, Can B (a + (1 + x*(8*x))) (R ∪ S) ∧
      (univ \ R).card ≤ 8*x*S.card := by
  let U := univ \ R
  by_cases he : m * U.card ≤ 2*x * edges B U R
  · obtain ⟨z, H, hh, hc, hl⟩ := oneLabel D hm R U
    refine ⟨H, hh, Can.weaken (hR.step z ?_) (by omega), ?_⟩
    · exact fun j hj => (mem_union.mp hj).imp_right fun h => Or.inr (hl j h)
    · apply Nat.le_of_mul_le_mul_left _ hm
      calc
        _ ≤ 2*x * (m * H.card) := he.trans (Nat.mul_le_mul_left _ hc)
        _ ≤ 8*x * (m * H.card) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
  have hed : m * U.card ≤ x * (edges B U U + edges B U R) := by
    have h := sum_le_sum (s := U) fun j _ => minDegree D hmn hg j
    unfold edges
    rw [← sum_add_distrib]
    unfold U
    simp_rw [degree_split B (subset_univ R), mul_sum]
    simpa [mul_comm] using h
  rw [Nat.mul_add] at hed
  have hi : m * U.card < 2*x * edges B U U := by
    rw [mul_assoc] at he ⊢
    omega
  obtain ⟨W, hw, hne, hd⟩ := peel B x U hi
  obtain ⟨S, hs, hc, hsize⟩ := core D hm hx hmx hR hne hd
  rw [add_assoc] at hc
  exact ⟨S, hs.trans hw, hc, (card_bound U).trans hsize⟩

theorem shortRun (D : Design n γ B) (hm : 0 < m) (hmn : m ≤ n) (hg : 12 ≤ γ*x)
    (hx : 128 ≤ x) (hmx : m < 2^x) : Can B (x^5) univ := by
  let P (a k : ℕ) := ∃ R, Can B a R ∧ (univ \ R).card = k
  have base : P 0 m := ⟨∅, ⟨[], le_rfl, .start⟩, by simp⟩
  have step (a k : ℕ) (h : P a k) :
      ∃ l, P (a + (1 + x*(8*x))) l ∧ 8*x*l + l ≤ 8*x*k := by
    obtain ⟨R, hr, rfl⟩ := h
    obtain ⟨S, hs, hc, he⟩ := phase D hm hmn hg (by omega) hmx.le hr
    refine ⟨_, ⟨R ∪ S, hc, rfl⟩, ?_⟩
    have hsub : univ \ (R ∪ S) = (univ \ R) \ S := by ext; simp
    have hsum : (univ \ (R ∪ S)).card + S.card = (univ \ R).card := by
      rw [hsub, card_sdiff_of_subset hs, Nat.sub_add_cancel (card_le_card hs)]
    conv => rhs; rw [← hsum, Nat.mul_add]
    omega
  obtain ⟨k, ⟨R, hr, hk⟩, h⟩ := shrink (by omega : 0 < 8*x) step base x
  have hk0 : k = 0 := by
    by_contra hne
    exact (Nat.not_le.mpr hmx) ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)).trans h)
  have he : R = univ := by
    apply eq_univ_of_forall
    intro j
    by_contra hj
    have := card_pos.mpr (show (univ \ R).Nonempty from
      ⟨j, mem_sdiff.mpr ⟨mem_univ _, hj⟩⟩)
    omega
  rw [← he]
  refine hr.weaken ?_
  have hx2 : 1 ≤ x^2 := Nat.one_le_pow _ _ (by omega)
  nlinarith only [Nat.mul_le_mul_right (x^4) hx, Nat.mul_le_mul_right (x^2) hx2,
    Nat.zero_le (x^4)]

end Height.Work3
