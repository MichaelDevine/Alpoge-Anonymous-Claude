import Proofs.NumberField.NumberFieldMvpolyMatrixLe49
import Proofs.MvPolynomial.MvpolyMatrixFinrankLe6
import Proofs.MvPolynomial.MvpolyMatrixFinrankNeZero3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.Z.aux_sym_1601
open Matrix MvPolynomial Filter Topology aux_sym_6671.H
open aux_sym_9078.F (aux_sym_4014 aux_sym_138)
open aux_sym_2832 (AuxNs6773)
open aux_sym_2832.aux_sym_7288 (complexDef_631 finrankLogDef_3)
open Module (finrank)

theorem aux_lem_12892 : auxDef_525 := fun lim h0 dq aux_sym_2616 aux_sym_5449 plus aux_sym_5807 aux_sym_4978 S D => by
  classical
  generalize S.C D = C
  refine by_contra fun h => ?_
  have h' : ∀ m : ℕ, ∃ (y : aux_sym_3583 D.n ℝ) (k : AuxStruct297) (_ : NumberField k) (R : ℝ), C.AuxStruct101 k y ∧ aux_sym_644 C k y R ∧
      ¬ C.AuxNs211 k y ((finrank ℚ k + 2) ^ m * (R + 1)) :=
    fun m => by_contra fun n => h ⟨m, fun y k aux_sym_1319 R a b => by_contra fun c => n ⟨y, k, aux_sym_1319, R, a, b, c⟩⟩
  choose y k aux_sym_1319 R hi hr hh using h'
  have aux_sym_7579 : ∀ m, 0 ≤ R m := fun m => by simpa using hr m ∅ (by simp)
  have ne : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ∃ c, C.θ 3 (y m) c ≠ 0 := .of_forall fun m =>
    Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne _ (hi m).1)
  obtain ⟨c₁, n⟩ := Ultrafilter.eventually_exists_iff.1 ne
  obtain ⟨ξ, l⟩ := (lim _ aux_sym_4014 (hyperfilter ℕ) (fun m => aux_sym_138 (C.θ 3) c₁ (y m)) aux_lem_22399).1
  obtain ⟨p, hp, p1, rfl⟩ := ne_zero_of_complex_eventually_lem_2 C dq (fun m => (hi m).1) n l
  obtain ⟨M, a, s, 𝒜, c₀, I, aux_sym_2105, lv, p0, bas, aux_sym_3187⟩ := plus D C p hp c₁ p1
  obtain ⟨x, aux_sym_1247, hx⟩ := lift C lim aux_sym_5807 n hp p1 l aux_sym_2105 lv p0
  obtain ⟨c, hc⟩ := aux_sym_4978 D C M _ 𝒜 lv
  have e1 : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ∃ k' : {k' : AuxStruct297 // NumberField k'}, (∀ j, aux_sym_36 C M 𝒜 c₀ (x m) j ∈ k'.1) ∧
      @finrankLogDef_3 k'.1 k'.2 + finrank ℚ k'.1 ≤ (finrank ℚ (k m) + 2) ^ c * (R m + 1) := hx.mono fun m b =>
    let ⟨k', h_step_8102, u⟩ := hc (y m) (k m) (R m) (hi m) (hr m) (x m) b.1 b.2.2 c₀
    ⟨⟨k', h_step_8102⟩, u⟩
  obtain ⟨k', hk⟩ := e1.choice
  have e2 : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), 1 ≤ complexDef_631 (aux_sym_138 (C.θ 3) c₁ (y m)) ∧
      (@finrankLogDef_3 (k' m).1 (k' m).2 + finrank ℚ (k' m).1) / complexDef_631 (aux_sym_138 (C.θ 3) c₁ (y m)) ≤ (1 / 2) ^ (m - (c + 1)) := by
    filter_upwards [hk, n, Nat.hyperfilter_le_atTop (eventually_ge_atTop (c + 1))] with m aux_sym_8407 aux_sym_6691 aux_sym_5404
    have := aux_sym_7579 m
    exact aux_sym_373 (aux_sym_7579 m) (not_le.1 fun b => hh m (aux_lem_484 h0 aux_sym_2616 (hi m) aux_sym_6691 (by positivity) b)) aux_sym_5404 aux_sym_8407.2
  have pos : ∀ m, 0 < max 1 (complexDef_631 (aux_sym_138 (C.θ 3) c₁ (y m))) := fun m => lt_max_of_lt_left one_pos
  let T : aux_sym_2832.aux_sym_7288.AuxNs2700 := ⟨hyperfilter ℕ, fun m => (k' m).1, fun m => (k' m).2, fun m => max 1 (complexDef_631 (aux_sym_138 (C.θ 3) c₁ (y m))), pos,
    squeeze_zero' (.of_forall fun m => div_nonneg (add_nonneg (@le_of_number_field_lem_77 _ (k' m).2) (Nat.cast_nonneg _)) (pos m).le)
      (e2.mono fun m b => by rw [max_eq_right b.1]; exact b.2)
      (((tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one).comp (tendsto_sub_atTop_nat (c + 1))).mono_left
        Nat.hyperfilter_le_atTop)⟩
  obtain ⟨w, hw⟩ : ∃ w : _ → ∀ m, (k' m).1, ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), aux_sym_36 C M 𝒜 c₀ (x m) = fun j => (w j m : ℂ) :=
    ⟨fun j m => if b : aux_sym_36 C M 𝒜 c₀ (x m) j ∈ (k' m).1 then ⟨_, b⟩ else 0, hk.mono fun m b => funext fun j => by
      simp only [dif_pos (b.1 j)]⟩
  have aux_sym_7858 : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), (fun i => (w (.inr (0, c₁, i)) m : ℂ)) = aux_sym_138 (C.θ 3) c₁ (y m) := by
    filter_upwards [hw, hx] with m aux_sym_8407 aux_sym_6691
    exact funext fun i => (congrFun aux_sym_8407 _).symm.trans ((aux_decl_786 C aux_sym_2105 c₀ (x m) i).trans (congrFun aux_sym_6691.2.1 i))
  have key := aux_sym_5449 T s _ _ w _ _ _ (fun b => ⟨_, 1, rfl, ?_⟩) (of_eventually_filter_lem_10 aux_sym_1247 hw) bas ⟨c₁, (aux_decl_786 C aux_sym_2105 c₀ p c₁).trans (div_self p1)⟩ aux_sym_3187
    (1 / 2) one_half_pos
  · obtain ⟨m, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := (Eventually.and (f := (hyperfilter ℕ : Filter ℕ)) key (aux_sym_7858.and e2)).exists
    replace aux_sym_8407 : complexDef_631 (fun i => (w (.inr (0, c₁, i)) m : ℂ)) ≤ 1 / 2 * max 1 (complexDef_631 (aux_sym_138 (C.θ 3) c₁ (y m))) := aux_sym_8407
    rw [aux_sym_6691, max_eq_right aux_sym_5404.1] at aux_sym_8407
    linarith [aux_sym_5404.1]
  refine (aux_sym_7858.and n).mono fun m u => (div_le_one (pos m)).2 (le_max_of_le_right ?_)
  haveI := (k' m).2
  rw [← u.1]
  exact aux_sym_2116 h0 (w := fun i => w (.inr (0, c₁, i)) m) (Subtype.ext ((congrFun u.1 c₁).trans (div_self u.2))) (I b)

end aux_sym_6671.Z.aux_sym_1601
