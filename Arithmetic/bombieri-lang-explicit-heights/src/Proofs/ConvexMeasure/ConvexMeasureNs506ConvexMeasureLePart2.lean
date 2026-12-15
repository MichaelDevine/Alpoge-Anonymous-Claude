module

public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticIff

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506
open CoreArithmeticNs3666

variable {Γ Δ Θ : Type}

theorem convex_measure_le_lem_3616 (A : towerBound → Prop) : 0 ≤ card_abs_prod_le_lem A := measureReal_nonneg
theorem convex_measure_iff_lem_124 {A B : towerBound → Prop} (h : ∀ ω, A ω → B ω) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B := measureReal_mono h
theorem convex_measure_eq_zero_lem_322 {A B : towerBound → Prop} (h : ∀ ω, A ω ↔ B ω) : card_abs_prod_le_lem A = card_abs_prod_le_lem B := congrArg card_abs_prod_le_lem (funext fun ω => propext (h ω))
theorem abs_eq_zero_lem_78 {A : towerBound → Prop} (h : ∀ ω, ¬A ω) : card_abs_prod_le_lem A = 0 := by
  rw [card_abs_prod_le_lem, show {ω | A ω} = ∅ from Set.eq_empty_of_forall_notMem h, measureReal_empty]
theorem convex_measure_le_lem_1206 {A B C : towerBound → Prop} {b c : ℝ} (hb : card_abs_prod_le_lem B ≤ b) (hc : card_abs_prod_le_lem C ≤ c) (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) :
    card_abs_prod_le_lem A ≤ b + c :=
  calc card_abs_prod_le_lem A ≤ card_abs_prod_le_lem fun ω => B ω ∨ C ω := convex_measure_iff_lem_124 fun ω hA => by_contra fun hn => h ω (hn ∘ .inl) (hn ∘ .inr) hA
    _ ≤ card_abs_prod_le_lem B + card_abs_prod_le_lem C := measureReal_union_le {ω | B ω} {ω | C ω}
    _ ≤ b + c := add_le_add hb hc
theorem convex_measure_ne_lem_36 {B C : towerBound → Prop} {b c : ℝ} (hb : card_abs_prod_le_lem B ≤ b) (hc : card_abs_prod_le_lem C ≤ c) : card_abs_prod_le_lem (fun ω => B ω ∨ C ω) ≤ b + c :=
  convex_measure_le_lem_1206 hb hc fun _ hB hC => not_or.2 ⟨hB, hC⟩
theorem abs_ne_lem_74 (Z Z' : towerBound → Γ) : card_abs_prod_le_lem (fun ω => Z ω ≠ Z' ω) = card_abs_prod_le_lem fun ω => Z' ω ≠ Z ω := convex_measure_eq_zero_lem_322 fun _ => ne_comm

macro "tac_step_22" : tactic =>
  `(tactic| (intro ω ω' h; simp only [mvpoly_poly_eq_lem_28, mvpolyPolyDef_12, core_arithmetic_iff_lem_206, matrixLinearDef_666, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))

theorem core_arithmetic_eq_lem_17244 (Z : towerBound → Γ) : IsConvexMeasureEqPred184 Z Z := fun _ _ h => h
theorem convex_measure_eq_lem_7102 (Z : towerBound → Γ) (Z' : towerBound → Δ) : IsConvexMeasureEqPred184 Z (mvpoly_poly_eq_lem_28 Z Z') := fun _ _ h => congrArg Prod.fst h
theorem inj_eq_lem_156 (Z : towerBound → Γ) (Z' : towerBound → Δ) : IsConvexMeasureEqPred184 Z' (mvpoly_poly_eq_lem_28 Z Z') := fun _ _ h => congrArg Prod.snd h
theorem convex_measure_eq_lem_1398 {Z : towerBound → Γ} {Z' : towerBound → Δ} {Z'' : towerBound → Θ} (h : IsConvexMeasureEqPred184 Z Z') (h' : IsConvexMeasureEqPred184 Z' Z'') : IsConvexMeasureEqPred184 Z Z'' :=
  fun ω ω' e => h ω ω' (h' ω ω' e)
theorem core_arithmetic_eq_lem_21136 {Z : towerBound → Γ} {Z' : towerBound → Δ} {Z'' : towerBound → Θ} (h : IsConvexMeasureEqPred184 Z Z'') (h' : IsConvexMeasureEqPred184 Z' Z'') :
    IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 Z Z') Z'' := fun ω ω' e => Prod.ext (h ω ω' e) (h' ω ω' e)
theorem tot_deg_exists_of_mvpoly_poly_lem_2 [Nonempty Γ] {f : towerBound → Γ} {Z : towerBound → Δ} (h : IsConvexMeasureEqPred184 f Z) : ∃ κ : Δ → Γ, ∀ ω, f ω = κ (Z ω) :=
  ⟨Function.extend Z f fun _ => Classical.arbitrary Γ, fun ω => (Function.FactorsThrough.extend_apply
    (fun a b e => h a b e) _ ω).symm⟩
theorem zmod_eq_lem_1072 {q : ℕ} [NeZero q] (X : towerBound → ZMod q) : IsConvexMeasureEqPred184 X (core_arithmetic_iff_lem_206 X) := fun _ _ h =>
  ZMod.val_injective q (Nat.cast_injective (R := ℤ) h)

theorem convex_measure_eq_lem_6492 {Z : towerBound → Γ} {Z' : towerBound → Δ} {Y : towerBound → Θ} (h : Indep Z Z') (hY : IsConvexMeasureEqPred184 Y Z) : Indep Y Z' :=
  h.mono hY (core_arithmetic_eq_lem_17244 _)
theorem convex_measure_eq_lem_5114 {Z : towerBound → Γ} {Z' : towerBound → Δ} {Y : towerBound → Θ} (h : Indep Z Z') (hY : IsConvexMeasureEqPred184 Y Z') : Indep Z Y :=
  h.mono (core_arithmetic_eq_lem_17244 _) hY
theorem convex_measure_prop_lem_478 {Z₁ : towerBound → Γ} {Z₂ : towerBound → Δ} {Z₃ : towerBound → Θ} (h : Indep Z₁ (mvpoly_poly_eq_lem_28 Z₂ Z₃)) (h' : Indep Z₂ Z₃) :
    Indep Z₃ (mvpoly_poly_eq_lem_28 Z₁ Z₂) := (h.convex_measure_eq_lem_18 h').1.symm
theorem matrix_linear_prop_of_lin_indep_zmod_lem_2 [Fintype Γ] [Fintype Δ] {E : towerBound → Γ} {E' : towerBound → Δ} (h : MatrixLinearNs1134 E) (h' : MatrixLinearNs1134 E') (hi : Indep E E') :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E') := convex_measure_iff_lem_102.2 ⟨h, h', hi⟩
theorem shift [Fintype Γ] [AddCommGroup Γ] {E f : towerBound → Γ} {Z : towerBound → Δ} (hE : MatrixLinearNs1134 E) (h : Indep E Z)
    (hf : IsConvexMeasureEqPred184 f Z) : MatrixLinearNs1134 (fun ω => E ω + f ω) ∧ Indep (fun ω => E ω + f ω) Z := by
  obtain ⟨κ, hκ⟩ := tot_deg_exists_of_mvpoly_poly_lem_2 hf
  simpa only [Equiv.coe_addRight, ← hκ] using h.wittSubspaceDef_454 hE fun z => Equiv.addRight (κ z)
theorem convex_measure_eq_lem_2688 [Fintype Γ] [AddCommGroup Γ] {E f : towerBound → Γ} {Z : towerBound → Δ} (hE : MatrixLinearNs1134 E) (h : Indep E Z)
    (hf : IsConvexMeasureEqPred184 f Z) : MatrixLinearNs1134 (fun ω => E ω - f ω) ∧ Indep (fun ω => E ω - f ω) Z := by
  simpa only [sub_eq_add_neg] using shift (f := fun ω => -f ω) hE h fun ω ω' e => congrArg Neg.neg (hf ω ω' e)
theorem convex_measure_prop_of_zmod_lem_138 {q : ℕ} [NeZero q] {X : towerBound → ZMod q} {V : towerBound → ℤ} {Z : towerBound → Δ} (hX : MatrixLinearNs1134 X) (h : Indep X Z)
    (hV : IsConvexMeasureEqPred184 V Z) : MatrixLinearNs1134 (mvpolyPolyDef_12 X V) ∧ Indep (mvpolyPolyDef_12 X V) Z :=
  shift hX h fun ω ω' e => congrArg Int.cast (hV ω ω' e)
theorem core_arithmetic_eq_lem_17486 [Fintype Γ] {E E' : towerBound → Γ} (h : MatrixLinearNs1134 E) (h' : MatrixLinearNs1134 E') : ConvexMeasureNs752 E E' :=
  fun c => (h.2 c).trans (h'.2 c).symm
theorem convex_measure_prop_lem_1092 {A : towerBound → Γ} {B : towerBound → Δ} {E : towerBound → Θ} (h : Indep B A) (hE : IsConvexMeasureEqPred184 E A) :
    ConvexMeasureNs2060 A (mvpoly_poly_eq_lem_28 B E) E := by
  have lE := h.2.1.convex_measure_eq_lem_7476 hE
  refine ⟨h.2.1, h.1.mvpoly_poly_eq_lem_28 lE, lE, fun c ⟨b, e'⟩ e => ?_⟩
  rcases eq_or_ne e' e with rfl | coeff_ne_zero_of_val_lem
  · have h₁ := (convex_measure_eq_lem_5114 h (core_arithmetic_eq_lem_21136 (core_arithmetic_eq_lem_17244 A) hE)).2.2 b (c, e')
    have h₂ := (convex_measure_eq_lem_5114 h hE).2.2 b e'
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h₁ ⊢
    rw [convex_measure_eq_zero_lem_322 (B := fun ω => B ω = b ∧ A ω = c ∧ E ω = e') (by tauto), h₁,
      convex_measure_eq_zero_lem_322 (A := fun ω => (B ω = b ∧ E ω = e') ∧ E ω = e') (B := fun ω => B ω = b ∧ E ω = e') (by tauto), h₂]
    ring
  · simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq]
    rw [abs_eq_zero_lem_78 (A := fun ω => A ω = c ∧ (B ω = b ∧ E ω = e') ∧ E ω = e) fun ω h => coeff_ne_zero_of_val_lem (h.2.1.2.symm.trans h.2.2),
      abs_eq_zero_lem_78 (A := fun ω => (B ω = b ∧ E ω = e') ∧ E ω = e) fun ω h => coeff_ne_zero_of_val_lem (h.1.2.symm.trans h.2)]
    ring

theorem convex_measure_ne_lem_66 [Fintype Γ] {A : towerBound → Δ} {B : towerBound → Θ} {V E₀ : towerBound → Γ} (h : Indep A B) (hV : IsConvexMeasureEqPred184 V A)
    (h₀ : MatrixLinearNs1134 E₀) : ∃ E : towerBound → Γ, MatrixLinearNs1134 E ∧ Indep (mvpoly_poly_eq_lem_28 E A) B ∧
      card_abs_prod_le_lem (fun ω => E ω ≠ V ω) ≤ card_abs_prod_le_lem fun ω => E₀ ω ≠ V ω := by
  obtain ⟨I, hI⟩ := h.1.mvpoly_poly_eq_lem_28 h.2.1
  have triv : Indep E₀ fun _ => () := ⟨h₀.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => by simp [card_abs_prod_le_lem]⟩
  obtain ⟨E, U, hU, hE, -, hpr, hf⟩ := disjoint_exists_lem_30 (h.1.convex_measure_eq_lem_7476 hV) h₀ triv I
  have hT : Indep (IsPrimeLePred116 U) (mvpoly_poly_eq_lem_28 A B) :=
    convex_measure_prop_of_disjoint_lem_2 (I := U) (fun ω ω' e => funext fun n => e n n.2) hI hU.symm
  refine ⟨E, hE, convex_measure_eq_lem_6492 (hT.convex_measure_eq_lem_18 h).1 (core_arithmetic_eq_lem_21136 (convex_measure_eq_lem_1398 hf ?_) (inj_eq_lem_156 _ _)), hpr⟩
  exact core_arithmetic_eq_lem_21136 (core_arithmetic_eq_lem_21136 (fun _ _ _ => rfl) (convex_measure_eq_lem_1398 hV (inj_eq_lem_156 _ _))) (convex_measure_eq_lem_7102 _ _)

theorem zmod_le_lem_2 {q : ℕ} [NeZero q] (X : towerBound → ZMod q) (ω : towerBound) : ((core_arithmetic_iff_lem_206 X ω : ℤ) : ZMod q) = X ω := by simp [core_arithmetic_iff_lem_206]
theorem zmod_le_lem_82 {q : ℕ} (X : towerBound → ZMod q) (ω : towerBound) : (0 : ℝ) ≤ (core_arithmetic_iff_lem_206 X ω : ℝ) := by simp [core_arithmetic_iff_lem_206]
theorem abs_zmod_le_lem_10 {q : ℕ} [NeZero q] (X : towerBound → ZMod q) (ω : towerBound) : (core_arithmetic_iff_lem_206 X ω : ℝ) ≤ q := by
  rw [core_arithmetic_iff_lem_206, Int.cast_natCast]
  exact_mod_cast (ZMod.val_lt (X ω)).le
theorem abs_zmod_le_lem_14 {q : ℕ} [NeZero q] (X : towerBound → ZMod q) (ω : towerBound) : |(core_arithmetic_iff_lem_206 X ω : ℝ)| ≤ q := by
  rw [abs_of_nonneg (zmod_le_lem_82 X ω)]
  exact abs_zmod_le_lem_10 X ω

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506
