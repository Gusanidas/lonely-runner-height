module

public import Height.Task1.Slack

@[expose] public section

namespace Height.Work1
open Finset
noncomputable section

lemma divisor_pos {V : Speeds} (hv : Positive V) (h : V.Nonempty) :
    0 < divisor V := by
  obtain ⟨v,mem⟩ := h
  exact Nat.pos_of_dvd_of_pos (Finset.gcd_dvd (f := id) mem) (hv v mem)

def dilate (g : ℕ) (W : Speeds) : Speeds := W.image (fun v => g*v)

lemma dilate_card {g : ℕ} (h : 0 < g) (W : Speeds) : (dilate g W).card = W.card :=
  card_image_of_injective _ (fun _ _ => Nat.eq_of_mul_eq_mul_left h)

lemma dilate_gcd (g : ℕ) (W : Speeds) : divisor (dilate g W) = g * divisor W := by
  unfold divisor dilate
  rw [gcd_image]
  exact (Finset.gcd_mul_left (s := W) (f := id) (a := g)).trans (by simp)

lemma dilate_div {g : ℕ} {W : Speeds} (hd : g ∣ divisor W) :
    dilate g (W.image (fun v => v/g)) = W := by
  rw [dilate,image_image]
  exact image_congr (g := id) (fun _ h => Nat.mul_div_cancel'
    (hd.trans (gcd_dvd (f := id) h))) |>.trans image_id

/-- Normalize the restricted hypothesis, scaling every auxiliary speed
in a smaller tuple by the same original gcd. -/
theorem normalize_input {σ : ℝ} {N : ℕ} {V S : Speeds} (H : GrowthInput σ N V S) :
    ∃ V' S', GrowthInput σ N V' S' ∧ divisor V' = 1 ∧
      missing V' S' = missing V S ∧ (divisor S:ℝ)/divisor V = divisor S' := by
  let g := divisor V
  let f := fun v : ℕ => v/g
  let V' := V.image f
  let S' := S.image f
  have gp : 0 < g := divisor_pos H.valid.1 (H.nonempty.mono H.subset)
  have vEq : dilate g V' = V := dilate_div (dvd_refl _)
  have sEq : dilate g S' = S := dilate_div (Finset.gcd_mono H.subset)
  have vc : V'.card = V.card := (dilate_card gp _).symm.trans (congrArg card vEq)
  have sc : S'.card = S.card := (dilate_card gp _).symm.trans (congrArg card sEq)
  have sub : S' ⊆ V' := image_subset_image H.subset
  have miss : missing V' S' = missing V S := by
    rw [missing,missing,card_sdiff_of_subset sub,card_sdiff_of_subset H.subset,vc,sc]
  have pv : Positive V' := by
    intro v hv
    have h : g*v ∈ V := vEq ▸ mem_image_of_mem (fun v => g*v) hv
    exact Nat.pos_of_mul_pos_left (H.valid.1 _ h)
  have cv : WeakCover N V' := by
    intro x
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨v,hv,hit⟩ := H.cover ((t/(g:ℝ):ℝ) : UnitAddCircle)
    rw [← vEq] at hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    refine ⟨u,hu,?_⟩
    have e : g • ((t/(g:ℝ):ℝ) : UnitAddCircle) = (t:UnitAddCircle) := by
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
    rwa [mul_comm,mul_smul,e] at hit
  have sm : Restricted V' S' := by
    intro W hw sw cw
    have pw : Positive (dilate g W) := by
      intro x hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      exact Nat.mul_pos gp (hw _ hu)
    have inc : S ⊆ dilate g W := sEq ▸ image_subset_image sw
    obtain ⟨t,ht⟩ := H.smaller (dilate g W) pw inc (by rwa [dilate_card gp,← vc])
    rw [dilate_card gp] at ht
    refine ⟨g • t,fun v hv => ?_⟩
    have h := ht (g*v) (mem_image_of_mem (fun v => g*v) hv)
    rwa [mul_comm g v,mul_smul] at h
  refine ⟨V',S',⟨H.large,⟨pv,by rw [vc]; exact H.valid.2⟩,cv,sub,
    H.nonempty.image f,by rw [miss]; exact H.deficit,by rw [miss]; exact H.margin,sm⟩,
    ?_,miss,?_⟩
  · apply Nat.eq_of_mul_eq_mul_left gp
    rw [← dilate_gcd,vEq,mul_one]
  · have h : divisor S = g * divisor S' := by rw [← dilate_gcd,sEq]
    change (divisor S:ℝ)/g = _
    rw [h,Nat.cast_mul,mul_div_cancel_left₀ _ (by positivity)]

end
end Height.Work1
