module

public import Height.Assembly.Cutoff

@[expose] public section

/-! A finite integer decision procedure for the primitive tuples at one count.
Left endpoints alone suffice, even for a single isolated safe time. -/
namespace Height.Checking
open Finset

def pass (j v k u : ℕ) : Prop :=
  let r := u * (j*k+1) % (j*v)
  v ≤ min r (j*v-r)

instance (j v k u : ℕ) : Decidable (pass j v k u) := by unfold pass; infer_instance

def tuple (j : ℕ) (V : Speeds) : Bool :=
  decide (∃ v ∈ V, ∃ k ∈ range v, ∀ u ∈ V, pass j v k u)

def every {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :=
  decide (∀ i ∈ s, p i)

def test (j B : ℕ) : Bool :=
  every (powersetCard (j-1) (Icc 1 B)) (fun V => divisor V = 1 → tuple j V = true)

noncomputable def leftEnd (j v k : ℕ) : ℝ := ((k:ℝ) + 1/j)/v

theorem pass_iff {j v : ℕ} (hj : 0 < j) (hv : 0 < v) (k u : ℕ) :
    pass j v k u ↔ 1/(j:ℝ) ≤ ‖u • (leftEnd j v k : UnitAddCircle)‖ := by
  have e : (u:ℝ) * leftEnd j v k = ((u * (j*k+1):ℕ):ℝ) / ((j*v:ℕ):ℝ) := by
    unfold leftEnd
    push_cast
    field_simp
  rw [Work1.norm_lift,e,abs_sub_round_div_natCast_eq]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,Nat.cast_mul,mul_comm (j:ℝ),
    mul_le_mul_iff_left₀ (by positivity : (0:ℝ) < j)]
  exact (Nat.cast_le (α := ℝ)).symm

lemma exists_endpoint {V : Speeds} {j : ℕ} (hp : Positive V) (ne : V.Nonempty)
    (hj : 0 < j) (safe : Safe j V) :
    ∃ v ∈ V, ∃ k ∈ range v, ∀ u ∈ V, 1/(j:ℝ) ≤ ‖u • (leftEnd j v k : UnitAddCircle)‖ := by
  obtain ⟨t,ht⟩ := safe
  obtain ⟨x,hx,rfl⟩ := AddCircle.eq_coe_Ico t
  let k (u : ℕ) := ⌊u*x⌋₊
  let L (u : ℕ) := leftEnd j u (k u)
  have hx0 := hx.1
  have hi (u : ℕ) : ((k u:ℕ):ℝ) = (⌊u*x⌋:ℝ) := by
    rw [show k u = ⌊u*x⌋.toNat from (Int.floor_toNat _).symm,
      ← Int.cast_natCast (R := ℝ),Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))]
  have bounds (u : ℕ) (hu : u ∈ V) :
      L u ≤ x ∧ (u:ℝ)*x ≤ ⌊u*x⌋ + 1 - 1/(j:ℝ) := by
    have h := ht u hu
    rw [Work1.norm_lift,abs_sub_round_eq_min,le_min_iff] at h
    unfold Int.fract at h
    have p := hp _ hu
    unfold L leftEnd
    rw [hi,div_le_iff₀ (by positivity)]
    constructor <;> linarith
  obtain ⟨v,hv,hm⟩ := V.exists_max_image L ne
  have vp := hp _ hv
  have km : k v < v :=
    (Nat.floor_lt (by positivity)).mpr (by simpa using mul_lt_mul_of_pos_left hx.2 (by positivity : 0 < (v:ℝ)))
  refine ⟨v,hv,k v,mem_range.mpr km,?_⟩
  intro u hu
  have up := hp _ hu
  have lower := hm u hu
  change ((k u:ℝ) + 1/j)/u ≤ L v at lower
  rw [hi,div_le_iff₀ (by positivity)] at lower
  have upper := (mul_le_mul_of_nonneg_left (bounds v hv).1 (Nat.cast_nonneg (α := ℝ) u)).trans
    (bounds u hu).2
  have hjp : 0 < 1/(j:ℝ) := by positivity
  have eq : ⌊(u:ℝ) * L v⌋ = ⌊(u:ℝ)*x⌋ :=
    Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
  change 1/(j:ℝ) ≤ ‖u • (L v : UnitAddCircle)‖
  rw [Work1.norm_lift,abs_sub_round_eq_min,le_min_iff]
  unfold Int.fract
  rw [eq]
  constructor <;> linarith

theorem tuple_iff {j : ℕ} {V : Speeds} (hj : 2 ≤ j) (hv : Valid j V) :
    tuple j V = true ↔ Safe j V := by
  rw [tuple,decide_eq_true_eq]
  have jp : 0 < j := by omega
  constructor
  · rintro ⟨v,hv',k,_,h⟩
    exact ⟨(leftEnd j v k : UnitAddCircle), fun u hu =>
      (pass_iff jp (hv.1 v hv') k u).mp (h u hu)⟩
  · intro h
    obtain ⟨v,hv',k,hk,a⟩ := exists_endpoint hv.1 (card_pos.mp (by have := hv.2; omega)) jp h
    exact ⟨v,hv',k,hk,fun u hu => (pass_iff jp (hv.1 v hv') k u).mpr (a u hu)⟩

theorem test_iff {j B : ℕ} (hj : 2 ≤ j) : test j B = true ↔ Checked j B := by
  rw [test,every,decide_eq_true_eq]
  constructor
  · intro h V hv prim top
    have sub : V ⊆ Icc 1 B := fun u hu =>
      mem_Icc.mpr ⟨hv.1 _ hu,(le_sup (f := id) hu).trans top⟩
    apply (tuple_iff hj hv).mp
    exact h V (mem_powersetCard.mpr ⟨sub,by have := hv.2; omega⟩) prim
  · intro h V mem prim
    obtain ⟨sub,card⟩ := mem_powersetCard.mp mem
    have valid : Valid j V := ⟨fun _ hu => (mem_Icc.mp (sub hu)).1,by omega⟩
    exact (tuple_iff hj valid).mpr (h V valid prim (Finset.sup_le fun _ hu => (mem_Icc.mp (sub hu)).2))

def checkThrough (C : ℚ) (N₀ N : ℕ) : Bool :=
  every (Icc 3 N) (fun j => test j (cutoff C N₀ j) = true)

theorem checkThrough_iff {C : ℚ} {N₀ N : ℕ} (hh : HeightGoal C N₀) (old : ClassicalReduction) :
    checkThrough C N₀ N = true ↔ Through N := by
  rw [checkThrough,every,decide_eq_true_eq,through_iff hh old]
  exact ⟨fun h j hj hN => (test_iff (by omega)).mp (h j (mem_Icc.mpr ⟨hj,hN⟩)),
    fun h j hj => (test_iff (by have := (mem_Icc.mp hj).1; omega)).mpr
      (h j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2)⟩

end Height.Checking
