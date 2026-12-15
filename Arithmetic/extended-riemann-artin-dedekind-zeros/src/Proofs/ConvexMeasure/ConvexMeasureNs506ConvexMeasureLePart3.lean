module

public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticIffPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506
open CoreArithmeticNs3666

variable {Γ Δ Θ : Type}

theorem convex_measure_le_lem_3616 (A : towerBound → Prop) : 0 ≤ card_abs_prod_le_lem A := measureReal_nonneg
theorem convex_measure_iff_lem_124 {A B : towerBound → Prop} (h : ∀ ω, A ω → B ω) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B := measureReal_mono h
theorem convex_measure_eq_zero_lem_322 {A B : towerBound → Prop} (h : ∀ ω, A ω ↔ B ω) : card_abs_prod_le_lem A = card_abs_prod_le_lem B :=
  congrArg card_abs_prod_le_lem (funext fun ω => propext (h ω))
theorem abs_eq_zero_lem_78 {A : towerBound → Prop} (h : ∀ ω, ¬A ω) : card_abs_prod_le_lem A = 0 := by simp [card_abs_prod_le_lem, h]
theorem convex_measure_le_lem_1206 {A B C : towerBound → Prop} {b c : ℝ} (hb : card_abs_prod_le_lem B ≤ b) (hc : card_abs_prod_le_lem C ≤ c)
    (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) : card_abs_prod_le_lem A ≤ b + c :=
  calc card_abs_prod_le_lem A ≤ card_abs_prod_le_lem fun ω => B ω ∨ C ω :=
        convex_measure_iff_lem_124 fun ω hA => or_iff_not_imp_left.2 fun hB => not_not.1 fun hC => h ω hB hC hA
    _ ≤ card_abs_prod_le_lem B + card_abs_prod_le_lem C := measureReal_union_le _ _
    _ ≤ b + c := add_le_add hb hc
theorem convex_measure_ne_lem_36 {B C : towerBound → Prop} {b c : ℝ} (hb : card_abs_prod_le_lem B ≤ b) (hc : card_abs_prod_le_lem C ≤ c) :
    card_abs_prod_le_lem (fun ω => B ω ∨ C ω) ≤ b + c :=
  convex_measure_le_lem_1206 hb hc fun _ hB hC h => h.elim hB hC
theorem abs_ne_lem_74 (Z Z' : towerBound → Γ) : card_abs_prod_le_lem (fun ω => Z ω ≠ Z' ω) = card_abs_prod_le_lem fun ω => Z' ω ≠ Z ω :=
  convex_measure_eq_zero_lem_322 fun _ => ne_comm

macro "tac_step_22" : tactic =>
  `(tactic| (intro ω ω' h
             simp only [mvpoly_poly_eq_lem_28, mvpolyPolyDef_12, core_arithmetic_iff_lem_206, matrixLinearDef_666, Prod.mk.injEq, Nat.cast_inj] at h ⊢
             simp [h]))
theorem core_arithmetic_eq_lem_17244 (Z : towerBound → Γ) : IsConvexMeasureEqPred184 Z Z := fun _ _ e => e
theorem convex_measure_eq_lem_7102 (Z : towerBound → Γ) (Z' : towerBound → Δ) : IsConvexMeasureEqPred184 Z (mvpoly_poly_eq_lem_28 Z Z') := fun _ _ e => (Prod.mk.inj e).1
theorem inj_eq_lem_156 (Z : towerBound → Γ) (Z' : towerBound → Δ) : IsConvexMeasureEqPred184 Z' (mvpoly_poly_eq_lem_28 Z Z') :=
  fun _ _ e => (Prod.mk.inj e).2
theorem convex_measure_eq_lem_1398 {Z : towerBound → Γ} {Z' : towerBound → Δ} {Z'' : towerBound → Θ} (h : IsConvexMeasureEqPred184 Z Z')
    (h' : IsConvexMeasureEqPred184 Z' Z'') : IsConvexMeasureEqPred184 Z Z'' := fun ω ω' e => h ω ω' (h' ω ω' e)
theorem core_arithmetic_eq_lem_21136 {Z : towerBound → Γ} {Z' : towerBound → Δ} {Z'' : towerBound → Θ} (h : IsConvexMeasureEqPred184 Z Z'')
    (h' : IsConvexMeasureEqPred184 Z' Z'') : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 Z Z') Z'' := fun ω ω' e => Prod.ext (h ω ω' e) (h' ω ω' e)
theorem tot_deg_exists_of_mvpoly_poly_lem_2 [Nonempty Γ] {f : towerBound → Γ} {Z : towerBound → Δ} (h : IsConvexMeasureEqPred184 f Z) :
    ∃ κ : Δ → Γ, ∀ ω, f ω = κ (Z ω) :=
  ⟨Function.extend Z f fun _ => Classical.arbitrary Γ,
    fun ω => (Function.FactorsThrough.extend_apply h _ ω).symm⟩
theorem zmod_eq_lem_1072 {q : ℕ} [NeZero q] (X : towerBound → ZMod q) : IsConvexMeasureEqPred184 X (core_arithmetic_iff_lem_206 X) :=
  fun _ _ e => ZMod.val_injective q (Nat.cast_inj.1 e)

theorem convex_measure_eq_lem_6492 {Z : towerBound → Γ} {Z' : towerBound → Δ} {Y : towerBound → Θ} (h : Indep Z Z') (hY : IsConvexMeasureEqPred184 Y Z) :
    Indep Y Z' := h.mono hY (core_arithmetic_eq_lem_17244 Z')
theorem convex_measure_eq_lem_5114 {Z : towerBound → Γ} {Z' : towerBound → Δ} {Y : towerBound → Θ} (h : Indep Z Z') (hY : IsConvexMeasureEqPred184 Y Z') :
    Indep Z Y := (convex_measure_eq_lem_6492 h.symm hY).symm
theorem convex_measure_prop_lem_478 {Z₁ : towerBound → Γ} {Z₂ : towerBound → Δ} {Z₃ : towerBound → Θ} (h : Indep Z₁ (mvpoly_poly_eq_lem_28 Z₂ Z₃))
    (h' : Indep Z₂ Z₃) : Indep Z₃ (mvpoly_poly_eq_lem_28 Z₁ Z₂) := (h.convex_measure_eq_lem_18 h').1.symm
theorem matrix_linear_prop_of_lin_indep_zmod_lem_2 [Fintype Γ] [Fintype Δ] {E : towerBound → Γ} {E' : towerBound → Δ} (h : MatrixLinearNs1134 E) (h' : MatrixLinearNs1134 E')
    (hi : Indep E E') : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E') := convex_measure_iff_lem_102.2 ⟨h, h', hi⟩
theorem shift [Fintype Γ] [AddCommGroup Γ] {E f : towerBound → Γ} {Z : towerBound → Δ} (hE : MatrixLinearNs1134 E)
    (h : Indep E Z) (hf : IsConvexMeasureEqPred184 f Z) :
    MatrixLinearNs1134 (fun ω => E ω + f ω) ∧ Indep (fun ω => E ω + f ω) Z := by
  obtain ⟨κ, hκ⟩ := tot_deg_exists_of_mvpoly_poly_lem_2 hf
  simpa only [Equiv.coe_addRight, ← hκ] using h.wittSubspaceDef_454 hE fun z => Equiv.addRight (κ z)
theorem convex_measure_eq_lem_2688 [Fintype Γ] [AddCommGroup Γ] {E f : towerBound → Γ} {Z : towerBound → Δ} (hE : MatrixLinearNs1134 E)
    (h : Indep E Z) (hf : IsConvexMeasureEqPred184 f Z) :
    MatrixLinearNs1134 (fun ω => E ω - f ω) ∧ Indep (fun ω => E ω - f ω) Z := by
  simpa only [sub_eq_add_neg] using
    shift hE h (f := fun ω => -f ω) fun ω ω' e => congrArg Neg.neg (hf ω ω' e)
theorem convex_measure_prop_of_zmod_lem_138 {q : ℕ} [NeZero q] {X : towerBound → ZMod q} {V : towerBound → ℤ} {Z : towerBound → Δ} (hX : MatrixLinearNs1134 X)
    (h : Indep X Z) (hV : IsConvexMeasureEqPred184 V Z) : MatrixLinearNs1134 (mvpolyPolyDef_12 X V) ∧ Indep (mvpolyPolyDef_12 X V) Z :=
  shift hX h (f := fun ω => (V ω : ZMod q)) fun ω ω' e => congrArg _ (hV ω ω' e)
theorem core_arithmetic_eq_lem_17486 [Fintype Γ] {E E' : towerBound → Γ} (h : MatrixLinearNs1134 E) (h' : MatrixLinearNs1134 E') :
    ConvexMeasureNs752 E E' := fun c => (h.2 c).trans (h'.2 c).symm
theorem convex_measure_prop_lem_1092 {A : towerBound → Γ} {B : towerBound → Δ} {E : towerBound → Θ} (h : Indep B A)
    (hE : IsConvexMeasureEqPred184 E A) : ConvexMeasureNs2060 A (mvpoly_poly_eq_lem_28 B E) E := by
  have h_step_hyp_4898 : Loc E := h.2.1.convex_measure_eq_lem_7476 hE
  refine ⟨h.2.1, h.1.mvpoly_poly_eq_lem_28 h_step_hyp_4898, h_step_hyp_4898, fun c ⟨b, e'⟩ e => ?_⟩
  by_cases he : e' = e
  · rw [he]
    have h₁ : card_abs_prod_le_lem (fun ω => B ω = b ∧ A ω = c ∧ E ω = e) =
        card_abs_prod_le_lem (fun ω => B ω = b) * card_abs_prod_le_lem fun ω => A ω = c ∧ E ω = e :=
      CombinatoricsGraphNs104.convex_measure_eq_lem_6808 (h.mono (core_arithmetic_eq_lem_17244 B) (core_arithmetic_eq_lem_21136 (core_arithmetic_eq_lem_17244 A) hE))
        (· = b) fun x => x.1 = c ∧ x.2 = e
    have h₂ := (h.mono (core_arithmetic_eq_lem_17244 B) hE).2.2 b e
    have l : card_abs_prod_le_lem (fun ω => A ω = c ∧ mvpoly_poly_eq_lem_28 B E ω = (b, e) ∧ E ω = e) =
        card_abs_prod_le_lem fun ω => B ω = b ∧ A ω = c ∧ E ω = e :=
      convex_measure_eq_zero_lem_322 fun ω => by simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq]; tauto
    have r : card_abs_prod_le_lem (fun ω => mvpoly_poly_eq_lem_28 B E ω = (b, e) ∧ E ω = e) = card_abs_prod_le_lem fun ω => B ω = b ∧ E ω = e :=
      convex_measure_eq_zero_lem_322 fun ω => by simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq]; tauto
    rw [l, r, h₁, h₂]
    ring
  · have z₁ : card_abs_prod_le_lem (fun ω => A ω = c ∧ mvpoly_poly_eq_lem_28 B E ω = (b, e') ∧ E ω = e) = 0 :=
      abs_eq_zero_lem_78 fun ω hω => he ((congrArg Prod.snd hω.2.1).symm.trans hω.2.2)
    have z₂ : card_abs_prod_le_lem (fun ω => mvpoly_poly_eq_lem_28 B E ω = (b, e') ∧ E ω = e) = 0 :=
      abs_eq_zero_lem_78 fun ω hω => he ((congrArg Prod.snd hω.1).symm.trans hω.2)
    rw [z₁, z₂, zero_mul, mul_zero]
theorem convex_measure_ne_lem_66 [Fintype Γ] {A : towerBound → Δ} {B : towerBound → Θ} {V E₀ : towerBound → Γ} (h : Indep A B)
    (hV : IsConvexMeasureEqPred184 V A) (h₀ : MatrixLinearNs1134 E₀) : ∃ E : towerBound → Γ, MatrixLinearNs1134 E ∧ Indep (mvpoly_poly_eq_lem_28 E A) B ∧
      card_abs_prod_le_lem (fun ω => E ω ≠ V ω) ≤ card_abs_prod_le_lem fun ω => E₀ ω ≠ V ω := by
  obtain ⟨I, hI⟩ := h.1.mvpoly_poly_eq_lem_28 h.2.1
  obtain ⟨I₀, hI₀⟩ := h₀.1
  have hc : Indep E₀ fun _ : towerBound => () :=
    convex_measure_prop_of_disjoint_lem_2 hI₀ (I' := ∅) (fun _ _ _ => rfl) (Finset.disjoint_empty_right _)
  obtain ⟨E, U, hU, hE, -, hle, hf⟩ := disjoint_exists_lem_30 (h.1.convex_measure_eq_lem_7476 hV) h₀ hc I
  have hAB : Indep (IsPrimeLePred116 U) (mvpoly_poly_eq_lem_28 A B) :=
    convex_measure_prop_of_disjoint_lem_2 (CombinatoricsGraphNs104.convex_measure_eq_lem_6710 U) hI hU.symm
  refine ⟨E, hE, (hAB.convex_measure_eq_lem_18 h).1.mono (fun ω ω' e => ?_) (core_arithmetic_eq_lem_17244 B), hle⟩
  have e₂ : A ω = A ω' := congrArg Prod.snd e
  exact Prod.ext (hf ω ω' (Prod.ext (Prod.ext rfl (hV ω ω' e₂)) (congrArg Prod.fst e))) e₂

theorem zmod_le_lem_2 {q : ℕ} [NeZero q] (X : towerBound → ZMod q) (ω : towerBound) :
    ((core_arithmetic_iff_lem_206 X ω : ℤ) : ZMod q) = X ω := by simp [core_arithmetic_iff_lem_206]
theorem zmod_le_lem_82 {q : ℕ} (X : towerBound → ZMod q) (ω : towerBound) : (0 : ℝ) ≤ (core_arithmetic_iff_lem_206 X ω : ℝ) := by
  unfold core_arithmetic_iff_lem_206; positivity
theorem abs_zmod_le_lem_10 {q : ℕ} [NeZero q] (X : towerBound → ZMod q) (ω : towerBound) : (core_arithmetic_iff_lem_206 X ω : ℝ) ≤ q := by
  unfold core_arithmetic_iff_lem_206; exact_mod_cast (ZMod.val_lt (X ω)).le
theorem abs_zmod_le_lem_14 {q : ℕ} [NeZero q] (X : towerBound → ZMod q) (ω : towerBound) : |(core_arithmetic_iff_lem_206 X ω : ℝ)| ≤ q :=
  (abs_of_nonneg (zmod_le_lem_82 X ω)).trans_le (abs_zmod_le_lem_10 X ω)

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506
