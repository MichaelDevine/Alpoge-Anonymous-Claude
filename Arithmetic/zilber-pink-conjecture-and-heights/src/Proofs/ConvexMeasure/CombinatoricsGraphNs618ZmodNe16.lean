module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeCardExists

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

theorem zmod_ne_lem_16 {σ Γ : Type} [Fintype σ] [DecidableEq σ] {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) {N m : ℕ} [NeZero N]
    [NeZero m] (hm : m ≤ N) {X : towerBound → ZMod N} (hX : MatrixLinearNs1134 X) (hXZ : Indep X Z) {V : σ → towerBound → ℤ}
    (hV : ∀ β, IsConvexMeasureEqPred184 (V β) Z) {E : σ → towerBound → ZMod m} (hE : MatrixLinearNs1134 (fun ω β => E β ω)) :
    ∃ E' : Option σ → towerBound → ZMod m, MatrixLinearNs1134 (fun ω α => E' α ω) ∧
      (∀ β, card_abs_prod_le_lem (fun ω => E' (some β) ω ≠ matrixLinearDef_666 m (V β) ω) ≤ card_abs_prod_le_lem (fun ω => E β ω ≠ matrixLinearDef_666 m (V β) ω)) ∧
      card_abs_prod_le_lem (fun ω => E' none ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 X) ω) ≤ m / N := by
  classical
  set SchemesCurvesNs856 : towerBound → (σ → ZMod m) := fun ω β => E β ω with h_step_hyp_35400
  obtain ⟨I, h_step_hyp_47868, hXI⟩ := CombinatoricsGraphNs104.convex_measure_prop_lem_604 IsConvexMeasureExistsPred82 hX.1
  have hci : ConvexMeasureNs2060 Z SchemesCurvesNs856 Z := by
    refine ⟨IsConvexMeasureExistsPred82, hE.1, IsConvexMeasureExistsPred82, fun c z e => ?_⟩
    by_cases hce : c = e
    · subst hce
      have h1 : card_abs_prod_le_lem (fun ω => Z ω = c ∧ SchemesCurvesNs856 ω = z ∧ Z ω = c) = card_abs_prod_le_lem (fun ω => SchemesCurvesNs856 ω = z ∧ Z ω = c) :=
        CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2⟩⟩
      have h2 : card_abs_prod_le_lem (fun ω => Z ω = c ∧ Z ω = c) = card_abs_prod_le_lem (fun ω => Z ω = c) :=
        CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
      rw [h1, h2, mul_comm]
    · have h1 : card_abs_prod_le_lem (fun ω => Z ω = c ∧ SchemesCurvesNs856 ω = z ∧ Z ω = e) = 0 :=
        CombinatoricsGraphNs104.convex_measure_eq_zero_lem_50 fun ω h => hce (h.1.symm.trans h.2.2)
      have h2 : card_abs_prod_le_lem (fun ω => Z ω = c ∧ Z ω = e) = 0 :=
        CombinatoricsGraphNs104.convex_measure_eq_zero_lem_50 fun ω h => hce (h.1.symm.trans h.2)
      rw [h1, h2, zero_mul, zero_mul]
  obtain ⟨g, I₁, hd, h_lt_hyp_1028, h_le_hyp_1368⟩ := hci.convex_measure_eq_lem_6604 (fun _ _ h => h) h_step_hyp_47868
  set E₁ : towerBound → (σ → ZMod m) := convex_measure_eq_lem_1760 g SchemesCurvesNs856 with h_step_hyp_23638
  have hT : Indep (IsPrimeLePred116 I₁) (mvpoly_poly_eq_lem_28 X Z) :=
    convex_measure_prop_of_disjoint_lem_2 (CombinatoricsGraphNs104.convex_measure_eq_lem_6710 I₁)
      (by simpa using CombinatoricsGraphNs104.convex_measure_prop_lem_56 hXI h_step_hyp_47868) hd.symm
  have h_le_hyp_470 : Indep X (mvpoly_poly_eq_lem_28 (IsPrimeLePred116 I₁) Z) := (Indep.convex_measure_eq_lem_18 hT hXZ).2
  have h_step_hyp_15240 : Indep X E₁ :=
    h_le_hyp_470.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 X) fun ω ω' h => h_le_hyp_1368 ω ω' (by
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.2, h.1⟩)
  have h_step_hyp_31512 : MatrixLinearNs1134 E₁ := hE.convex_measure_eq_lem_1760 g
  have hgV : ∀ β, convex_measure_eq_lem_1760 g (V β) = V β := fun β => funext fun ω =>
    hV β _ _ (congrFun h_lt_hyp_1028 ω)
  obtain ⟨WittSubspaceNs304, Q, h_le_hyp_1350, h_step_hyp_63288, hsplit⟩ := supp_abs_exists_lem hm hX h_step_hyp_15240
  have h_step_hyp_62396 : MatrixLinearNs1134 WittSubspaceNs304 := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_le_hyp_1350
  have h_step_hyp_63022 : Indep WittSubspaceNs304 E₁ := h_step_hyp_63288.mono (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 WittSubspaceNs304 Q) (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 E₁)
  have h_step_hyp_18170 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 WittSubspaceNs304 E₁) := convex_measure_iff_lem_102.2 ⟨h_step_hyp_62396, h_step_hyp_31512, h_step_hyp_63022⟩
  refine ⟨fun α ω => Option.elim α (WittSubspaceNs304 ω) (fun β => E₁ ω β), ?_, fun β => ?_, ?_⟩
  · have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_18170 (Equiv.piOptionEquivProd (β := fun _ => ZMod m)).symm
    convert h using 2 with ω
    funext α
    cases α <;> rfl
  ·
    have hloc : Loc (fun ω => E β ω ≠ matrixLinearDef_666 m (V β) ω) :=
      (Loc.mvpoly_poly_eq_lem_28 (hE.1.comp fun t => t β) (IsConvexMeasureExistsPred82.convex_measure_eq_lem_7476 (hV β))).comp fun p : ZMod m × ℤ => p.1 ≠ (p.2 : ZMod m)
    have : (fun ω => (Option.elim (some β) (WittSubspaceNs304 ω) fun β => E₁ ω β) ≠ matrixLinearDef_666 m (V β) ω) =
        convex_measure_eq_lem_1760 g (fun ω => E β ω ≠ matrixLinearDef_666 m (V β) ω) := by
      funext ω
      simp only [Option.elim_some, h_step_hyp_23638, convex_measure_eq_lem_1760, Function.comp_apply, matrixLinearDef_666, h_step_hyp_35400]
      rw [show V β (g.1.symm ω) = V β ω from congrFun (hgV β) ω]
    rw [this, convex_measure_eq_lem_3330 g hloc]
  ·
    refine le_trans (MeasureTheory.measureReal_mono fun ω (hω : WittSubspaceNs304 ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 X) ω) => ?_) hsplit
    intro h
    apply hω
    simp only [matrixLinearDef_666, core_arithmetic_iff_lem_206] at h ⊢
    rw [h]
    push_cast
    simp

end AnalyticZeroFree
