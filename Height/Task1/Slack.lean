module

public import Height.Task1.Period
public import PrimeRow

@[expose] public section

namespace Height.Work1
open Finset LonelyRunner.FirstFailure.ThreeSpeed
noncomputable section

variable {V S : Speeds} {N D : ℕ} {σ : ℝ}

lemma norm_lift (v : ℕ) (t : ℝ) :
    ‖v • (t : UnitAddCircle)‖ = |v*t - round (v*t)| := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, UnitAddCircle.norm_eq]

lemma cover_hit (h : WeakCover N V) (t : ℝ) : ∃ v ∈ V, Hit N (v*t) := by
  obtain ⟨v,hv,hit⟩ := h (t : UnitAddCircle)
  rw [norm_lift] at hit
  exact ⟨v,hv,_,hit⟩

lemma slack_numeric {n k m : ℝ} (hm : 0 < m) (hk : 0 < k) (h : m + k/2 ≤ n) :
    1/n + k/(2*n^2) ≤ 1/m := by
  have hn : 0 < n := by linarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h hn.le]

/-- Allow arbitrary positive tests, including duplicates of the kept
speeds. The exact fixed majority is retained. -/
theorem slack (H : GrowthInput σ N V S) {W U : Speeds} (hw : W ⊆ V) (hs : S ⊆ W)
    (hu : Positive U) (hk : 0 < (V \ W).card) (cost : 2*U.card ≤ (V \ W).card) :
    ∃ t : ℝ, ∀ v ∈ W ∪ U, ∀ m : ℤ,
      1/(N:ℝ) + ((V \ W).card:ℝ)/(2*N^2) ≤ |v*t - m| := by
  have size := card_union_le W U
  have sub := card_sdiff_of_subset hw
  have pos : Positive (W ∪ U) := by
    intro v hv
    exact (mem_union.mp hv).elim (fun h => H.valid.1 v (hw h)) (hu v)
  obtain ⟨x,hx⟩ := H.smaller (W ∪ U) pos (hs.trans subset_union_left) (by omega)
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨t,?_⟩
  intro v hv m
  have h := hx v hv
  change 1/((↑((W ∪ U).card+1 : ℕ)):ℝ) ≤ ‖v • (t : UnitAddCircle)‖ at h
  rw [norm_lift] at h
  refine le_trans (slack_numeric (by positivity) (by exact_mod_cast hk) ?_)
    (h.trans (round_le _ m))
  have hN := H.valid.2
  have a : (2:ℝ)*((↑((W ∪ U).card+1 : ℕ)):ℝ) + (V \ W).card ≤ 2*N := by
    exact_mod_cast (by omega : 2*((W ∪ U).card+1) + (V \ W).card ≤ 2*N)
  linarith

def moving (V : Speeds) (D : ℕ) := V.filter fun v => ¬D ∣ v

@[simp] lemma mem_moving {v : ℕ} : v ∈ moving V D ↔ v ∈ V ∧ ¬D ∣ v := mem_filter

lemma moving_subset (hd : D ∣ divisor S) : moving V D ⊆ V \ S := by
  intro v hv
  obtain ⟨hv,nd⟩ := mem_moving.mp hv
  exact mem_sdiff.mpr ⟨hv,fun h => nd (hd.trans (gcd_dvd (f := id) h))⟩

lemma moving_pos (prim : divisor V = 1) (hd : 1 < D) : 0 < (moving V D).card := by
  by_contra! h
  have h1 : D ∣ divisor V := by
    apply Finset.dvd_gcd
    intro v hv
    change D ∣ v
    by_contra nd
    exact h.not_gt (card_pos.mpr ⟨v,mem_moving.mpr ⟨hv,nd⟩⟩)
  rw [prim, Nat.dvd_one] at h1
  omega

lemma moving_witness [NeZero D] (H : GrowthInput σ N V S) (hd : D ∣ divisor S)
    (hk : 0 < (moving V D).card) {U : Speeds} (hu : Positive U)
    (cost : 2*U.card ≤ (moving V D).card) :
    ∃ t : ℝ, Pass U N t ∧ ∀ z : ZMod D, ∃ v ∈ moving V D, z ∈ hits D v N t := by
  let W := V \ moving V D
  have hs : S ⊆ W := fun v hv => mem_sdiff.mpr
    ⟨H.subset hv, fun h => (mem_sdiff.mp (moving_subset hd h)).2 hv⟩
  have eq : V \ W = moving V D := by
    ext v
    simp [W]
  obtain ⟨t,ht⟩ := slack H (sdiff_subset (s := V) (t := moving V D)) hs hu
    (by rwa [eq]) (by rwa [eq])
  rw [eq] at ht
  have hn : 0 < N := by have := H.valid.2; omega
  have pass : Pass (W ∪ U) N t := fun v hv m =>
    lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) (ht v hv m)
  refine ⟨t,fun v hv => pass v (mem_union_right _ hv),?_⟩
  intro z
  obtain ⟨v,hv,hit⟩ := cover_hit H.cover (t + z.val/(D:ℝ))
  have mv : v ∈ moving V D := by
    by_contra nm
    have dv : D ∣ v := by_contra fun h => nm (mem_moving.mpr ⟨hv,h⟩)
    have e : z.val ≡ 0 [MOD period D v] := by rw [(period_one v).mpr dv]; exact Nat.modEq_one
    obtain ⟨m,hm⟩ := (hit_mod (t := t) e).mp hit
    simp only [phase,Nat.cast_zero,zero_div,add_zero] at hm
    exact (pass v (mem_union_left _ (mem_sdiff.mpr ⟨hv,nm⟩)) m).not_ge hm
  exact ⟨v,mv,mem_hits.mpr hit⟩

/-- Already the unconditioned grid count bounds every prime divisor. -/
theorem prime_le (H : GrowthInput σ N V S) (prim : divisor V = 1)
    (hσ : 0 < σ) {p : ℕ} (hp : p.Prime) (hd : p ∣ divisor S) :
    (p:ℝ) ≤ missing V S / σ := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hk := moving_pos prim hp.one_lt
  obtain ⟨t,_,ht⟩ := moving_witness H hd hk (U := ∅) (by simp [Positive]) (by simp)
  have hn : 0 < N := by have := H.valid.2; omega
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  have pp : (0:ℝ) < p := by exact_mod_cast hp.pos
  have bound (v) (hv : v ∈ moving V p) :
      ((hits p v N t).card:ℝ) ≤ (2/(N:ℝ) + 1/p)*p := by
    have e := ((Nat.dvd_prime hp).mp (period_dvd p v)).resolve_left
      (mt (period_one v).mp (mem_moving.mp hv).2)
    simpa only [e] using count_hits (D := p) hN v t
  have cnt := card_cover (G := univ) (A := moving V p) (F := fun v => hits p v N t)
    (fun z _ => ht z)
  rw [card_univ, ZMod.card] at cnt
  have h := cnt.trans (sum_le_card_nsmul _ _ _ bound)
  rw [nsmul_eq_mul] at h
  have le : ((moving V p).card:ℝ) ≤ missing V S :=
    Nat.cast_le.mpr (card_le_card (moving_subset hd))
  have h' := h.trans (mul_le_mul_of_nonneg_right le (by positivity))
  rw [le_div_iff₀ hσ]
  field_simp at h'
  apply le_of_mul_le_mul_right _ hN
  nlinarith only [h', mul_le_mul_of_nonneg_right H.margin pp.le]

end
end Height.Work1
