module

public import Height.Round2
public import Height.Task7.Recovery
public import Height.Task7.Rows

public section
namespace Height.Work7

open Finset Model
open scoped Classical
noncomputable section

variable {n X J : ℕ} {β : ℝ} {V : Speeds}

private lemma alpha_pos : 0 < alpha := by norm_num [alpha]
private lemma alpha_small : alpha ≤ 1/2 := by norm_num [alpha]

private lemma beta_le_alpha (hp : Params n X J β) : β ≤ alpha := by
  have h := hp.small
  unfold eta at h
  unfold alpha
  linarith

private lemma alpha_ceil : ⌈72/alpha⌉₊ = 720000 := by
  have h : 72/alpha = ((720000:ℕ):ℝ) := by norm_num [alpha]
  rw [h, Nat.ceil_natCast]

private def complexity (X i : ℕ) := X ^ (128 ^ (i + 1))

private lemma complexity_step (X i : ℕ) : complexity X i ^ 128 = complexity X (i+1) := by
  simp only [complexity, ← pow_mul, pow_succ 128 (i+1)]

/-- Each elimination spends a generator previously added. The first block
contributes the separate alpha allowance to both counters. -/
private structure Stage (n X J : ℕ) (β : ℝ) (V : Speeds) where
  k : ℕ
  e : ℕ
  B : Speeds
  d : ℕ
  b : Vec d
  subset : B ⊆ V
  progress : alpha * n + (k:ℝ) * (β * n) ≤ B.card
  generators : d + e ≤ 720000 + k * ⌈72/β⌉₊
  represents : Represents B b (complexity X (k+e))

private abbrev Stage.x (s : Stage n X J β V) : ℕ := complexity X (s.k+s.e)

private lemma Stage.nonempty (s : Stage n X J β V) (hp : Params n X J β) : s.B.Nonempty := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := hp.large; omega)
  have hz : 0 ≤ (s.k:ℝ) * (β * n) := by have := hp.beta; positivity
  have h := (mul_pos alpha_pos hn).trans_le (le_trans (le_add_of_nonneg_right hz) s.progress)
  exact card_pos.mp (by exact_mod_cast h)

private lemma Stage.bounds (s : Stage n X J β V) (hp : Params n X J β)
    (hV : Valid (n+1) V) :
    s.d ≤ dim β J ∧ s.k+s.e ≤ dim β J + J ∧ X ≤ s.x ∧ s.x ≤ cap β J X := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := hp.large; omega)
  have hc : (s.B.card : ℝ) ≤ n := by
    exact_mod_cast (card_le_card s.subset).trans (show V.card ≤ n by have := hV.2; omega)
  have hk : s.k ≤ J := by
    by_contra! he
    have he' : (J:ℝ) ≤ s.k := by exact_mod_cast he.le
    have h : 1 ≤ β * (s.k:ℝ) :=
      hp.rounds.trans (mul_le_mul_of_nonneg_left he' hp.beta.le)
    have hg := mul_le_mul_of_nonneg_right h hn.le
    have ha := mul_pos alpha_pos hn
    nlinarith only [hg, ha, s.progress, hc]
  have hde : s.d + s.e ≤ dim β J :=
    s.generators.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)
  have hu : s.k+s.e ≤ dim β J + J := by omega
  have hx : X ≤ s.x := Nat.le_self_pow (by positivity) _
  have hX : 0 < X := by have := hp.scale; omega
  have hcap : s.x ≤ cap β J X :=
    Nat.pow_le_pow_right hX (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨by omega, hu, hx, hcap⟩

private lemma first_stage (density : DensityGoal) (hp : Params n X J β)
    (hV : Valid (n+1) V) (hw : WeakCover (n+1) V) : Nonempty (Stage n X J β V) := by
  let b : Vec 0 := 0
  have hr : Represents ∅ b X := ⟨fun i => Fin.elim0 i, by simp⟩
  have hf : FreeTo b (2^(X^114)) := fun a _ _ => funext fun i => Fin.elim0 i
  have hR := (density b hp hV hw (empty_subset V) hr (Nat.zero_le _) le_rfl hf).1 rfl
  have hs (v : ℕ) (hv : v ∈ V) : ¬ Exceptional b X {v} := by
    rintro ⟨a, c, hne, _, _, hr⟩
    have he : a v * (v:ℤ) = 0 := by simpa [dot] using hr
    exact (show a v ≠ 0 by simpa using hne)
      ((mul_eq_zero.mp he).resolve_right (by exact_mod_cast (hV.1 v hv).ne'))
  have hn : 0 < n := by have := hp.large; omega
  have hn' : V.card ≤ n := by have := hV.2; omega
  have hscale := hp.betaX.trans (mul_le_mul_of_nonneg_right (beta_le_alpha hp) (by positivity : (0:ℝ) ≤ X))
  obtain ⟨A, hA, k, hk, g, hsize, hrep⟩ :=
    adjoin_rich hr hn' hn alpha_pos alpha_small hp.scale hp.length hscale hs hR
  rw [alpha_ceil] at hk
  refine ⟨⟨0, 0, A, 0+k, g, hA, by simpa using hsize, by simpa using hk, ?_⟩⟩
  simpa [complexity] using hrep

private lemma Stage.eliminate (s : Stage n X J β V) (hx : 4 ≤ s.x)
    (hf : ¬ FreeTo s.b (2^(s.x^114))) :
    ∃ t : Stage n X J β V, s.k+s.e < t.k+t.e := by
  obtain ⟨d', hd', b', hr⟩ := Work7.eliminate hx s.represents hf
  have he : complexity X (s.k+(s.e+1)) = s.x^128 := by
    rw [complexity_step, Nat.add_assoc]
  have hg := s.generators
  refine ⟨⟨s.k, s.e+1, s.B, d', b', s.subset, s.progress, by omega, ?_⟩, by simp⟩
  simpa only [he] using hr

private lemma Stage.add (s : Stage n X J β V) {A : Speeds} {k' : ℕ} {b' : Vec (s.d+k')}
    (hA : A ⊆ V \ s.B) (hg : k' ≤ ⌈72/β⌉₊) (hsize : β * n ≤ A.card)
    (hr : Represents (s.B ∪ A) b' (s.x^128)) :
    ∃ t : Stage n X J β V, s.k+s.e < t.k+t.e := by
  have hsub : s.B ∪ A ⊆ V := union_subset s.subset (hA.trans sdiff_subset)
  have hd : Disjoint s.B A := disjoint_left.mpr (fun _ hv hvA => (mem_sdiff.mp (hA hvA)).2 hv)
  have hpr : alpha * n + ((s.k+1 : ℕ):ℝ) * (β * n) ≤ (s.B ∪ A).card := by
    rw [card_union_of_disjoint hd]
    push_cast
    nlinarith only [hsize, s.progress]
  have hgn : s.d + k' + s.e ≤ 720000 + (s.k+1) * ⌈72/β⌉₊ := by
    rw [Nat.add_mul, one_mul]
    have := s.generators
    omega
  have he : complexity X (s.k+1+s.e) = s.x^128 := by
    rw [complexity_step, Nat.add_right_comm s.k 1 s.e]
  refine ⟨⟨s.k+1, s.e, _, _, b', hsub, hpr, hgn, ?_⟩, by simp⟩
  simpa only [he] using hr

private lemma Stage.advance (s : Stage n X J β V) (density : DensityGoal)
    (hp : Params n X J β) (hV : Valid (n+1) V) (hw : WeakCover (n+1) V)
    (hd : s.d ≤ dim β J) (hx : X ≤ s.x) (hf : FreeTo s.b (2^(s.x^114)))
    (hav : eta β < avoidance (n+1) s.B) :
    ∃ t : Stage n X J β V, s.k+s.e < t.k+t.e := by
  have hb : alpha * n ≤ (s.B.card : ℝ) :=
    (le_add_of_nonneg_right (by have := hp.beta; positivity)).trans s.progress
  let U := V \ s.B
  let A := singles s.b s.x U
  have hA : A ⊆ U := filter_subset _ _
  have hs' : 2^32 ≤ s.x := hp.scale.trans hx
  rcases (density s.b hp hV hw s.subset s.represents hd hx hf).2 hb hav with hsing | hrich
  · obtain ⟨b', hr⟩ := adjoin_singles ((by decide : 4 ≤ 2^32).trans hs') s.represents
      (fun v (hv : v ∈ A) => (mem_filter.mp hv).2)
    have hsize : β * n ≤ (A.card : ℝ) := by
      change 10 * β * n ≤ (A.card : ℝ) at hsing
      have hz : 0 ≤ β * (n:ℝ) := by have := hp.beta; positivity
      linarith
    exact s.add (k' := 0) hA (Nat.zero_le _) hsize hr
  · have hUn : (U \ A).card ≤ n := (card_le_card (sdiff_subset.trans sdiff_subset)).trans
      (show V.card ≤ n by have := hV.2; omega)
    have hn : 0 < n := by have := hp.large; omega
    have hlog := hp.length.trans (Nat.pow_le_pow_right (by decide) hx)
    have hxR : (X:ℝ) ≤ (s.x:ℝ) := by exact_mod_cast hx
    have hscale := hp.betaX.trans (mul_le_mul_of_nonneg_left hxR hp.beta.le)
    have hnone : ∀ v ∈ U \ A, ¬ Exceptional s.b s.x {v} := by
      intro v hv he
      obtain ⟨hvU, hvA⟩ := mem_sdiff.mp hv
      exact hvA (mem_filter.mpr ⟨hvU, he⟩)
    obtain ⟨D, hD, k', hk', b', hsize, hr⟩ :=
      adjoin_rich s.represents hUn hn hp.beta ((beta_le_alpha hp).trans alpha_small)
        hs' hlog hscale hnone hrich
    exact s.add (hD.trans sdiff_subset) hk' hsize hr

theorem result : Height.Task7 := by
  intro density n X J β V hp hV hw
  let reachable : Finset ℕ := (range (dim β J + J + 1)).filter fun i =>
    ∃ s : Stage n X J β V, i = s.k+s.e
  have mem_reachable (s : Stage n X J β V) : s.k+s.e ∈ reachable := by
    have h := (s.bounds hp hV).2.1
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨s, rfl⟩⟩
  obtain ⟨s₀⟩ := first_stage density hp hV hw
  obtain ⟨i, hi, hmax⟩ := reachable.exists_max_image id ⟨_, mem_reachable s₀⟩
  obtain ⟨s, hs⟩ := (mem_filter.mp hi).2
  obtain ⟨hd, _, hx, hcap⟩ := s.bounds hp hV
  have no_advance : ¬ ∃ t : Stage n X J β V, s.k+s.e < t.k+t.e := by
    rintro ⟨t, ht⟩
    have hh := hmax _ (mem_reachable t)
    exact ht.not_ge (hs ▸ hh)
  have hf : FreeTo s.b (2^(s.x^114)) := by
    by_contra hf
    have hscale := hp.scale.trans hx
    exact no_advance (s.eliminate (by omega) hf)
  have hav : avoidance (n+1) s.B ≤ eta β := by
    by_contra! h
    exact no_advance (s.advance density hp hV hw hd hx hf h)
  exact finish hp hV s.subset (s.nonempty hp) s.represents hd hx hcap hf hav

end
end Height.Work7
