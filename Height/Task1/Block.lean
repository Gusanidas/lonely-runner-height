module

public import Height.Task1.LevelLower

@[expose] public section

namespace Height.Work1
open Finset Real LonelyRunner.FirstFailure.ThreeSpeed
noncomputable section

private lemma sqrt_jump {u v r : ℝ} (hu : 0 ≤ u) (hv : 1 ≤ v-u)
    (hr : 1 ≤ r) (bound : u ≤ 2*(r*(v-u))^2) :
    1 ≤ 5*r*(√v - √u) := by
  have hp : 0 ≤ v := by linarith
  have rp : 0 ≤ r*(v-u) := mul_nonneg (by linarith) (by linarith)
  have a : √u ≤ 2*(r*(v-u)) := (sqrt_le_left (by linarith)).mpr (by nlinarith)
  have b : √v ≤ √u+(v-u) := by
    rw [sqrt_le_left (by linarith [sqrt_nonneg u])]
    nlinarith [sq_sqrt hu, mul_nonneg (sqrt_nonneg u) (show 0 ≤ v-u by linarith)]
  have c : √v+√u ≤ 5*r*(v-u) := by nlinarith
  apply le_of_mul_le_mul_right _ (show 0 < v-u by linarith)
  have d := mul_le_mul_of_nonneg_right c (sub_nonneg.mpr
    (sqrt_le_sqrt (show u ≤ v by linarith)))
  linarith only [d,sq_sqrt hu,sq_sqrt hp]

/-- Each block starts with r levels of padding. A short-period hit in
the following b levels then comes from a speed newly moving in the block. -/
lemma block_jump {σ : ℝ} {V S : Speeds} {N p r b a e : ℕ} (H : GrowthInput σ N V S)
    (sig : 0 < σ) (prim : divisor V = 1) (hp : p.Prime) (hr : 1 ≤ r)
    (cut : 2*(missing V S:ℝ)/σ < (p:ℝ)^(r+1)) (hb : (r:ℝ) < b*(σ/2))
    (ee : e = a + (r+b)) (hd : p^e ∣ divisor S) :
    1 ≤ 5*(r:ℝ)*(√((moving V (p^e)).card:ℝ) - √((moving V (p^a)).card:ℝ)) := by
  let W := moving V (p^e) \ moving V (p^a)
  let M := moving V (p^(a+1))
  have sub : moving V (p^a) ⊆ moving V (p^e) := moving_mono (pow_dvd_pow p (by omega))
  have e1 : a+1 ≤ e := by omega
  have dv : p^(a+1) ∣ divisor S := (pow_dvd_pow p e1).trans hd
  have mk : 0 < M.card := moving_pos prim (Nat.one_lt_pow (by omega) hp.one_lt)
  have jump : M.card < 2*(r*W.card)^2 := by
    by_contra! small
    let U := frequencies p r W
    have up : Positive U := frequencies_pos hp
      (fun _ h => H.valid.1 _ (mem_moving.mp (mem_sdiff.mp h).1).1)
    have budget : 2*(squareList U).card ≤ M.card :=
      (Nat.mul_le_mul_left 2 ((square_cost U).trans
        (Nat.pow_le_pow_left (frequencies_card p r W) 2))).trans small
    have hs : S ⊆ V \ M := fun v hv => mem_sdiff.mpr
      ⟨H.subset hv,fun hm => (mem_sdiff.mp (moving_subset dv hm)).2 hv⟩
    have eq : V \ (V \ M) = M := by ext v; simp [M]
    obtain ⟨t,ht⟩ := slack H sdiff_subset hs (square_pos up) (by rwa [eq]) (by rwa [eq])
    rw [eq] at ht
    have hn : 0 < N := by have := H.valid.2; omega
    have hn' : (0:ℝ) < N := by exact_mod_cast hn
    have pass : Pass ((V \ M) ∪ squareList U) N t := fun v hv m =>
      lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) (ht v hv m)
    let J := Ioc (a+r) e
    have jc : J.card = b := by rw [show J = Ioc (a+r) e from rfl,Nat.card_Ioc]; omega
    have low (j) (hj : j ∈ J) : σ/2 ≤ ∑ v ∈ W, charge (error N t) p r j v := by
      obtain ⟨ja,je⟩ := mem_Ioc.mp hj
      exact level_lower H sig hp ((pow_dvd_pow p je).trans hd) ja je cut
        (fun _ hv => pass _ (mem_union_left _ hv))
    have hi := block_upper hp (square_separated (W := U) hn'
      (fun _ hv => pass _ (mem_union_right _ hv))) J
    have total := (sum_le_sum low).trans hi
    rw [sum_const, nsmul_eq_mul, jc] at total
    exact hb.not_ge total
  have wp : 1 ≤ W.card := by
    by_contra! h
    rw [show W.card = 0 by omega] at jump
    simp at jump
  have ge := card_le_card (moving_mono (V := V) (pow_dvd_pow p (show a ≤ a+1 by omega)))
  have dif : ((moving V (p^e)).card:ℝ) - (moving V (p^a)).card = W.card := by
    rw [sub_eq_iff_eq_add]
    exact_mod_cast (card_sdiff_add_card_eq_card sub).symm
  refine sqrt_jump (by positivity) ?_ (by exact_mod_cast hr) ?_
  · rw [dif]; exact_mod_cast wp
  · rw [dif]
    exact_mod_cast ge.trans jump.le

lemma count_levels {p r w n : ℕ} {V : Speeds} (hw : 0 < w)
    (step : ∀ a e, e ≤ n → e = a+w →
      1 ≤ 5*(r:ℝ)*(√((moving V (p^e)).card:ℝ) - √((moving V (p^a)).card:ℝ))) :
    (n:ℝ) ≤ w*(1 + 5*(r:ℝ)*√((moving V (p^n)).card:ℝ)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : w ≤ n
    · have prev := ih (n-w) (by omega) fun a e he eq => step a e (by omega) eq
      rw [Nat.cast_sub h] at prev
      have grow := step (n-w) n le_rfl (by omega)
      linarith only [prev,mul_le_mul_of_nonneg_left grow (Nat.cast_nonneg (α := ℝ) w)]
    · exact (Nat.cast_le.mpr (not_le.mp h).le).trans
        (le_mul_of_one_le_right (by positivity) (by simp; positivity))

end
end Height.Work1
