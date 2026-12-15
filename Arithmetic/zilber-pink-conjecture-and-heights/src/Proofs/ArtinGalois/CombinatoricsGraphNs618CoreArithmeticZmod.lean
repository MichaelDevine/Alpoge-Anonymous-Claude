module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisPred10
public import Proofs.CombinatoricsGraph.FieldCombinatoricsGraphPred4
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphLePart3
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CardNeZmod
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphEqPart4
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs216CombinatoricsGraphEq
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CardLe276

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field CombinatoricsGraphNs48

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {convexMeasureDef_462 : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → WittSubspaceNs8 g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.ConvexMeasureNs1206 sc convexMeasureDef_462 (q α) (S α).convex_measure_eq_lem_2594}
  {p : CoreArithmeticNs226 L} {s : σ → ℝ} {cS : ℕ}

theorem core_arithmetic_prop_of_zmod_lem_42 (ST : ArtinGaloisNs2076 w sc g convexMeasureDef_462 S hi q J p s cS)
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) {π : 𝓞 L}
    (h_step_hyp_41560 : NumberField.house (π : L) ≤ sc.T) (hW : w.artinGaloisDef_1328 ^ 10 ≤ sc.T) {h_eq_hyp_460 : σ → Type} [∀ α, Fintype (h_eq_hyp_460 α)]
    (X : towerBound → ∀ α, convexMeasureDef_696 w.D (q α)) (Rx : towerBound → ∀ α, h_eq_hyp_460 α) (U : towerBound → ∀ α, convexMeasureDef_696 w.D (ST.val_fld_1148 α))
    (V₀ : towerBound → ∀ _ : σ, convexMeasureDef_696 w.D (ST.h ^ 2)) (H : towerBound → ∀ _ : σ, convexMeasureDef_696 w.D ST.h)
    (Lt : towerBound → ∀ α, convexMeasureDef_696 w.D (ST.D α)) (Y₀ : towerBound → ∀ α, convexMeasureDef_696 w.D (ST.D α))
    (core_arithmetic_eq_lem_15176 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Rx) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H Lt))) Y₀))) :
    let IsArtinGaloisLtPred22 := IsCombinatoricsGraphPropPred4 (fun _ => ST.h) ST.D V₀ Y₀
    let Z := IsCombinatoricsGraphPropPred22 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) q ST.val_fld_1148 (fun _ => ST.h) ST.D (fun _ => π) X U IsArtinGaloisLtPred22
    let U₀ : towerBound → ∀ α, convexMeasureDef_696 w.D (ST.val_fld_1148 α) := fun ω α =>
      U ω α - zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (ST.val_fld_1148 α) (π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (IsArtinGaloisLtPred22 ω α))
    MatrixLinearNs1134 (fun ω α => (Z ω α, U₀ ω α, IsArtinGaloisLtPred22 ω α)) ∧ MatrixLinearNs1134 U₀ ∧
      (∀ α, IsConvexMeasureEqPred184 (fun ω => X ω α) (fun ω => (Z ω α, U₀ ω α, IsArtinGaloisLtPred22 ω α))) ∧
      (∀ α, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => X ω α) (fun ω => IsArtinGaloisLtPred22 ω α))) ∧
      ∀ α, card_abs_prod_le_lem (fun ω => w.artinGaloisDef_1058 convexMeasureDef_462 (fun ω => X ω α) ω ≠
        w.artinGaloisDef_1058 convexMeasureDef_462 (fun ω => Z ω α) ω + w.artinGaloisDef_1058 convexMeasureDef_462 (fun ω => U₀ ω α) ω) ≤ 4 * (sc.T ^ 40)⁻¹ := by
  intro IsArtinGaloisLtPred22 Z U₀
  have hT : MatrixLinearNs1134 (fun ω α => (Z ω α, U₀ ω α, IsArtinGaloisLtPred22 ω α)) :=
    CombinatoricsGraphNs216.core_arithmetic_eq_of_zmod_lem_88 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) π X Rx U V₀ H Lt Y₀ core_arithmetic_eq_lem_15176
  have hXY : MatrixLinearNs1134 (fun ω α => (X ω α, IsArtinGaloisLtPred22 ω α)) := CombinatoricsGraphNs216.core_arithmetic_eq_of_zmod_lem_140 X Rx U V₀ H Lt Y₀ core_arithmetic_eq_lem_15176
  have h_step_hyp_2584 : MatrixLinearNs1134 U := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 core_arithmetic_eq_lem_15176))
  have k : ∀ ω α, X ω α = Z ω α + zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (q α) (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (U ω α)) -
      zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (q α) (π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (IsArtinGaloisLtPred22 ω α)) := by
    intro ω α
    simp only [Z, IsCombinatoricsGraphPropPred22]
    ring
  refine ⟨hT, ?_, ?_, fun α => (convex_measure_iff_lem_316.1 hXY).1 α, ?_⟩
  · let e : (∀ α, convexMeasureDef_696 w.D (q α) × convexMeasureDef_696 w.D (ST.val_fld_1148 α) × convexMeasureDef_696 w.D (ST.D α * ST.h ^ 2)) ≃
        (∀ α, convexMeasureDef_696 w.D (ST.val_fld_1148 α)) × (∀ α, convexMeasureDef_696 w.D (q α) × convexMeasureDef_696 w.D (ST.D α * ST.h ^ 2)) :=
      { toFun := fun t => (fun α => (t α).2.1, fun α => ((t α).1, (t α).2.2))
        invFun := fun p α => ((p.2 α).1, p.1 α, (p.2 α).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hT e)
  · intro α ω ω' he
    simp only [Prod.mk.injEq] at he
    obtain ⟨eZ, combinatoricsGraphDef_120, zmodDef_270⟩ := he
    have hU : U ω α = U ω' α := by
      have h1 : U ω α = U₀ ω α + zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (ST.val_fld_1148 α) (π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (IsArtinGaloisLtPred22 ω α)) :=
        (sub_add_cancel _ _).symm
      have h2 : U ω' α = U₀ ω' α + zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (ST.val_fld_1148 α) (π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (IsArtinGaloisLtPred22 ω' α)) :=
        (sub_add_cancel _ _).symm
      rw [h1, h2, combinatoricsGraphDef_120, zmodDef_270]
    show X ω α = X ω' α
    rw [k ω α, k ω' α, eZ, hU, zmodDef_270]
  · intro α
    obtain ⟨B, hB, hnum⟩ := ArtinGaloisNs1724.card_le_lem_276 ST h_step_hyp_41560 hW α
    have h_step_hyp_26140 : MatrixLinearNs1134 (fun ω => Z ω α) := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 ((convex_measure_iff_lem_316.1 hT).1 α)
    have h_step_hyp_4644 : MatrixLinearNs1134 (fun ω => U ω α) := (convex_measure_iff_lem_316.1 h_step_hyp_2584).1 α
    exact le_trans (CoreArithmeticNs2728.card_ne_lem_38 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (Z := fun ω => Z ω α) (X := fun ω => X ω α)
      (U := fun ω => U ω α) (t := fun ω => π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (IsArtinGaloisLtPred22 ω α)) h_step_hyp_26140 h_step_hyp_4644 (fun ω => k ω α)
      (fun ω => hB (IsArtinGaloisLtPred22 ω α))) hnum

theorem core_arithmetic_eq_of_zmod_lem_230 (ST : ArtinGaloisNs2076 w sc g convexMeasureDef_462 S hi q J p s cS) {h_eq_hyp_460 : σ → Type} [∀ α, Fintype (h_eq_hyp_460 α)]
    (X : towerBound → ∀ α, convexMeasureDef_696 w.D (q α)) (Rx : towerBound → ∀ α, h_eq_hyp_460 α) (U : towerBound → ∀ α, convexMeasureDef_696 w.D (ST.val_fld_1148 α))
    (V₀ : towerBound → ∀ _ : σ, convexMeasureDef_696 w.D (ST.h ^ 2)) (H : towerBound → ∀ _ : σ, convexMeasureDef_696 w.D ST.h)
    (Lt : towerBound → ∀ α, convexMeasureDef_696 w.D (ST.D α)) (Y₀ : towerBound → ∀ α, convexMeasureDef_696 w.D (ST.D α))
    (core_arithmetic_eq_lem_15176 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Rx) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H Lt))) Y₀))) :
    MatrixLinearNs1134 (IsArtinGaloisPropPred10 ST V₀ H Lt) ∧ ∀ α, card_abs_prod_le_lem (fun ω => IsCombinatoricsGraphPropPred18 (fun _ => ST.h) ST.D
      (IsCombinatoricsGraphPropPred4 (fun _ => ST.h) ST.D V₀ Y₀) (IsCombinatoricsGraphPropPred8 (fun _ => ST.h) ST.D H Lt Y₀) ω α ≠ IsArtinGaloisPropPred10 ST V₀ H Lt ω α) ≤
        2 * (Fintype.card w.D : ℝ) / ST.h := by
  haveI : ∀ α, NeZero (ST.h * ST.D α) := fun α => ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have hG : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H Lt))) := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 core_arithmetic_eq_lem_15176)
  refine ⟨CombinatoricsGraphNs216.zmod_eq_lem_218 (n := ST.D) hG, fun α => ?_⟩
  have h_step_hyp_7690 : MatrixLinearNs1134 H := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 hG))
  have hH : MatrixLinearNs1134 (fun ω => H ω α) := (convex_measure_iff_lem_316.1 h_step_hyp_7690).1 α
  have hb := CoreArithmeticNs2728.zmod_ne_lem_76 (n := ST.D α) (V₀ := fun ω => V₀ ω α) (Lt := fun ω => Lt ω α)
    (Y₀ := fun ω => Y₀ ω α) hH
  have hh : (0 : ℝ) < ST.h := by exact_mod_cast NeZero.pos ST.h
  have hd : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  exact le_trans hb (div_le_div_of_nonneg_right (by linarith) hh.le)

theorem core_arithmetic_prop_of_zmod_lem_30 (ST : ArtinGaloisNs2076 w sc g convexMeasureDef_462 S hi q J p s cS) {π : 𝓞 L} {h_eq_hyp_460 : σ → Type}
    [∀ α, Fintype (h_eq_hyp_460 α)] (X : towerBound → ∀ α, convexMeasureDef_696 w.D (q α)) (Rx : towerBound → ∀ α, h_eq_hyp_460 α)
    (U : towerBound → ∀ α, convexMeasureDef_696 w.D (ST.val_fld_1148 α)) (V₀ : towerBound → ∀ _ : σ, convexMeasureDef_696 w.D (ST.h ^ 2))
    (H : towerBound → ∀ _ : σ, convexMeasureDef_696 w.D ST.h) (Lt : towerBound → ∀ α, convexMeasureDef_696 w.D (ST.D α)) (Y₀ : towerBound → ∀ α, convexMeasureDef_696 w.D (ST.D α))
    (core_arithmetic_eq_lem_15176 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Rx) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H Lt))) Y₀))) (h_step_hyp_570 : convexMeasureDef_312)
    (h_step_hyp_32206 : convex_measure_eq_lem_1760 h_step_hyp_570 (IsCombinatoricsGraphPropPred22 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) q ST.val_fld_1148 (fun _ => ST.h) ST.D (fun _ => π) X U
        (IsCombinatoricsGraphPropPred4 (fun _ => ST.h) ST.D V₀ Y₀)) =
      IsCombinatoricsGraphPropPred22 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) q ST.val_fld_1148 (fun _ => ST.h) ST.D (fun _ => π) X U (IsCombinatoricsGraphPropPred4 (fun _ => ST.h) ST.D V₀ Y₀))
    (h_step_hyp_23708 : convex_measure_eq_lem_1760 h_step_hyp_570 U = U)
    (h_step_hyp_30960 : convex_measure_eq_lem_1760 h_step_hyp_570 (IsCombinatoricsGraphPropPred8 (fun _ => ST.h) ST.D H Lt Y₀) = IsCombinatoricsGraphPropPred8 (fun _ => ST.h) ST.D H Lt Y₀)
    (h_step_hyp_60038 : convex_measure_eq_lem_1760 h_step_hyp_570 (IsCombinatoricsGraphPropPred4 (fun _ => ST.h) ST.D V₀ Y₀) =
      IsCombinatoricsGraphPropPred18 (fun _ => ST.h) ST.D (IsCombinatoricsGraphPropPred4 (fun _ => ST.h) ST.D V₀ Y₀) (IsCombinatoricsGraphPropPred8 (fun _ => ST.h) ST.D H Lt Y₀)) :
    MatrixLinearNs1134 (fun ω α => (X ω α, IsCombinatoricsGraphPropPred8 (fun _ => ST.h) ST.D H Lt Y₀ ω α)) ∧
      ∀ α, card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 h_step_hyp_570 X ω α ≠ w.zmodDef_188 convexMeasureDef_462 (fun ω => X ω α)
        (fun ω => -(π * w.artinGaloisDef_1058 convexMeasureDef_462 (fun ω => IsCombinatoricsGraphPropPred8 (fun _ => ST.h) ST.D H Lt Y₀ ω α) ω)) ω) ≤
          (Fintype.card w.D : ℝ) / ST.h := by
  haveI : ∀ α, NeZero (ST.h * ST.D α) := fun α => ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  refine ⟨CombinatoricsGraphNs216.combinatorics_graph_eq_lem_5946 X Rx U V₀ H Lt Y₀ core_arithmetic_eq_lem_15176, fun α => ?_⟩
  have h_step_hyp_47370 : MatrixLinearNs1134 (fun ω => IsCombinatoricsGraphPropPred4 (fun _ => ST.h) ST.D V₀ Y₀ ω α) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_7358 ((convex_measure_iff_lem_316.1 (CombinatoricsGraphNs216.core_arithmetic_eq_of_zmod_lem_140 X Rx U V₀ H Lt Y₀ core_arithmetic_eq_lem_15176)).1 α)
  set IsArtinGaloisLtPred22 := IsCombinatoricsGraphPropPred4 (fun _ => ST.h) ST.D V₀ Y₀ with h_step_hyp_5208
  set W := IsCombinatoricsGraphPropPred8 (fun _ => ST.h) ST.D H Lt Y₀ with hW
  set Z := IsCombinatoricsGraphPropPred22 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) q ST.val_fld_1148 (fun _ => ST.h) ST.D (fun _ => π) X U IsArtinGaloisLtPred22 with IsConvexMeasureExistsPred82
  have k : ∀ ω, X ω α = Z ω α + zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (q α) (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (U ω α)) -
      zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (q α) (π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (IsArtinGaloisLtPred22 ω α)) := by
    intro ω
    rw [IsConvexMeasureExistsPred82]
    simp only [IsCombinatoricsGraphPropPred22]
    ring
  have hX' : ∀ ω, convex_measure_eq_lem_1760 h_step_hyp_570 X ω α = X ω α + zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (q α) (π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (IsArtinGaloisLtPred22 ω α)) -
      zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (q α) (π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462)
        (fun j => IsArtinGaloisLtPred22 ω α j + (((W ω α j).val : ℕ) : ZMod (ST.D α * ST.h ^ 2)))) := by
    intro ω
    have eZ : Z (h_step_hyp_570.1.symm ω) α = Z ω α := congrFun (congrFun h_step_hyp_32206 ω) α
    have combinatoricsGraphDef_120 : U (h_step_hyp_570.1.symm ω) α = U ω α := congrFun (congrFun h_step_hyp_23708 ω) α
    have zmodDef_270 : IsArtinGaloisLtPred22 (h_step_hyp_570.1.symm ω) α = fun j => IsArtinGaloisLtPred22 ω α j + (((W ω α j).val : ℕ) : ZMod (ST.D α * ST.h ^ 2)) :=
      congrFun (congrFun h_step_hyp_60038 ω) α
    show X (h_step_hyp_570.1.symm ω) α = _
    rw [k (h_step_hyp_570.1.symm ω), eZ, combinatoricsGraphDef_120, zmodDef_270, k ω]
    ring
  have hh : (0 : ℝ) < ST.h := by exact_mod_cast NeZero.pos ST.h
  have hM : ((ST.h * ST.D α : ℕ) : ℝ) ≤ 1 / ST.h * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by
    rw [show ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) = ST.h * ((ST.h * ST.D α : ℕ) : ℝ) by push_cast; ring,
      ← mul_assoc, one_div_mul_cancel hh.ne', one_mul]
  have hb := CoreArithmeticNs2728.card_ne_of_zmod_lem (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) π (X := fun ω => X ω α) (X' := fun ω => convex_measure_eq_lem_1760 h_step_hyp_570 X ω α)
    (Y := fun ω => IsArtinGaloisLtPred22 ω α) (W := fun ω => W ω α) h_step_hyp_47370 hX' hM
  have e : (Fintype.card w.D : ℝ) * (1 / ST.h) = Fintype.card w.D / ST.h := by ring
  exact le_trans hb e.le

end AnalyticZeroFree.Field.Quantitative
