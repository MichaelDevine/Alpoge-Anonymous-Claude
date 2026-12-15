module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticLePart5

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs750

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] {N : ℕ} [NeZero N]
  {AlgebraicNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {p : CoreArithmeticNs226 L}

def MatrixLinearExpansionNs (D : ArtinGaloisNs750 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C p) (u : 𝓞 L) (x : w.W.M.F) : Prop :=
  ∃ V₀ : towerBound → 𝓞 L, Loc V₀ ∧ card_abs_prod_le_lem (fun o => V₀ o ≠ D.MatrixLinearNs2022.V none o + u * D.MatrixLinearNs2022.V (some (.inr ())) o) ≤ sc.τ / 4 ∧
    w.ArtinGaloisNs2986 sc D.MatrixLinearNs2022.a (fun α => α.elim V₀ fun γ => w.artinGaloisDef_1058 1 (D.MatrixLinearNs2022.U γ)) x

def IsFinrankCoeffNatDegExistsPred (D : ArtinGaloisNs750 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C p) (x : w.W.M.F) : Prop :=
  w.ArtinGaloisNs2986 sc (D.MatrixLinearNs2022.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.MatrixLinearNs2022.τ) (some (.inr ()), D.MatrixLinearNs2022.τ)) D.MatrixLinearNs2022.V x

end ArtinGaloisNs750

structure ArtinGaloisNs1760 (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (c : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
    (h_step_hyp_47426 h_step_hyp_44734 : Type) [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] (N : ℕ) [NeZero N]
    (AlgebraicNumbers : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)] (C : Type) [Fintype C] [DecidableEq C] (p : CoreArithmeticNs226 L) where
  D : ArtinGaloisNs750 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C p
  E : ArtinGaloisNs750 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C p
  X_eq : E.MatrixLinearNs2022.X = D.MatrixLinearNs2022.X
  witt_subspace_eq_lem_2884 : E.Y = D.Y
  val_fld_5640 : E.MatrixLinearNs2022.T₀ = D.MatrixLinearNs2022.T₀
  val_fld_4746 : E.ul = D.ul
  val_fld_5774 : E.c₀ = D.c₀
  val_fld_2194 : D.MatrixLinearNs2022.MatrixLinearNs298 = g.β
  val_fld_3224 : ℝ
  prop_fld_1224 : 100 ≤ val_fld_3224
  T_eq : sc.T = val_fld_3224 ^ 30
  B : WittSubspaceNs122
  hB : B.Is fun o => (D.MatrixLinearNs2022.X o, D.MatrixLinearNs2022.T₀ o, D.Y o)
  IsFinrankSubmoduleExistsPred4 : WittSubspaceNs122
  hBX : IsFinrankSubmoduleExistsPred4.Is D.MatrixLinearNs2022.X
  matrixDef_280 : WittSubspaceNs122
  val_fld_1154 : matrixDef_280.Is D.Y
  xs : C → w.W.M.F
  prop_fld_620 : ∀ v, D.MatrixLinearExpansionNs (D.ul v) (xs v)
  us : C → w.W.M.F
  prop_fld_1694 : ∀ v, E.MatrixLinearExpansionNs (D.ul v) (us v)
  u' : w.W.M.F
  val_fld_6248 : E.IsFinrankCoeffNatDegExistsPred u'
  artin_galois_eq_lem_6740 : ∀ v, norm_integral_eq_of_measurable_lem (w.primeDef_126 p (xs v)) = norm_integral_eq_of_measurable_lem (w.primeDef_126 p (xs D.c₀))
  artin_galois_eq_lem_10364 : ∀ v, norm_integral_eq_of_measurable_lem (w.primeDef_126 p (us v)) = norm_integral_eq_of_measurable_lem (w.primeDef_126 p (us D.c₀))
  integral_eq_lem_164 : ∀ v, tensorLiouvilleDef_126 (w.primeDef_126 p (xs v)) (w.primeDef_126 p (us v)) = tensorLiouvilleDef_126 (w.primeDef_126 p (xs D.c₀)) (w.primeDef_126 p (us D.c₀))
  artin_galois_le_lem_128 : norm_integral_eq_of_measurable_lem (w.primeDef_126 p (xs D.c₀)) ^ 2 ≤ val_fld_3224 ^ 6
  artin_galois_le_lem_2124 : norm_integral_eq_of_measurable_lem (w.primeDef_126 p (us D.c₀)) ^ 2 ≤ val_fld_3224 ^ 6
  artin_galois_le_lem_2656 : norm_integral_eq_of_measurable_lem (w.primeDef_126 p u') ^ 2 ≤ val_fld_3224 ^ 6
  matrix_linear_eq_lem_3834 : ℝ
  prop_fld_1604 : 0 ≤ matrix_linear_eq_lem_3834
  prop_fld_2132 : matrix_linear_eq_lem_3834 ≤ val_fld_3224 ^ (-145 : ℤ)
  abs_le_lem_2392 : |norm_integral_eq_of_measurable_lem (w.primeDef_126 p u') ^ 2 - norm_integral_eq_of_measurable_lem (w.primeDef_126 p (us D.c₀)) ^ 2| ≤ matrix_linear_eq_lem_3834
  convex_measure_le_lem_568 : norm_integral_eq_of_measurable_lem (w.primeDef_126 p (us D.c₀)) ^ 2 ≤ E.mvpolyPolyProdDef_8 + matrix_linear_eq_lem_3834
  artin_galois_le_lem_1582 : E.mvpolyPolyProdDef_8 + E.sumDef_106 ≤ norm_integral_eq_of_measurable_lem (w.primeDef_126 p (us D.c₀)) ^ 2 + matrix_linear_eq_lem_3834
  artin_galois_le_lem_3700 : tensorLiouvilleDef_126 (w.primeDef_126 p (xs D.c₀)) (D.CoreArithmeticNs2796 D.MatrixLinearNs2022.X) ≤ D.sumDef_244 + matrix_linear_eq_lem_3834
  artin_galois_le_lem_3632 : tensorLiouvilleDef_126 (w.primeDef_126 p u') (D.CoreArithmeticNs2796 D.Y) ≤ E.sumDef_244 + matrix_linear_eq_lem_3834
  prop_fld_144 : -matrix_linear_eq_lem_3834 ≤ tensorLiouvilleDef_126 (w.primeDef_126 p u') (w.primeDef_126 p (IsFinrankSubmoduleExistsPred4.mvpoly_poly_eq_lem_14 w.W))
  negY : -(D.sumDef_106 + matrix_linear_eq_lem_3834) ≤ tensorLiouvilleDef_126 (w.primeDef_126 p (xs D.c₀)) (w.primeDef_126 p (matrixDef_280.mvpoly_poly_eq_lem_14 w.W))
  val_fld_462 : FilteredRingGrading.ConvexMeasureShiftNs (w.primeDef_126 p (B.top w.W)) (w.primeDef_126 p (B.mvpoly_poly_eq_lem_14 w.W))
  val_fld_4514 : FilteredRingGrading.ConvexMeasureShiftNs (w.primeDef_126 p (IsFinrankSubmoduleExistsPred4.top w.W)) (w.primeDef_126 p (IsFinrankSubmoduleExistsPred4.mvpoly_poly_eq_lem_14 w.W))
  h_step_hyp_43156 : FilteredRingGrading.ConvexMeasureShiftNs (w.primeDef_126 p (matrixDef_280.top w.W)) (w.primeDef_126 p (matrixDef_280.mvpoly_poly_eq_lem_14 w.W))
  prop_fld_1750 : FilteredRingGrading.WittSubspacePointsNs4 (w.primeDef_126 p (matrixDef_280.top w.W)) (w.primeDef_126 p (matrixDef_280.mvpoly_poly_eq_lem_14 w.W)) (w.primeDef_126 p u')
  prop_fld_936 : FilteredRingGrading.WittSubspacePointsNs4 (w.primeDef_126 p (IsFinrankSubmoduleExistsPred4.top w.W)) (w.primeDef_126 p (IsFinrankSubmoduleExistsPred4.mvpoly_poly_eq_lem_14 w.W)) (w.primeDef_126 p (xs D.c₀))
  artin_galois_le_lem_2500 : E.sumDef_244 ≤ val_fld_3224
  artin_galois_le_lem_562 : norm_integral_eq_of_measurable_lem (D.CoreArithmeticNs2796 D.MatrixLinearNs2022.X) ^ 2 ≤ val_fld_3224
  artin_galois_le_lem_2530 : norm_integral_eq_of_measurable_lem (D.CoreArithmeticNs2796 D.Y) ^ 2 ≤ val_fld_3224
  artin_galois_le_lem_130 : ∀ q, 2 * IsArtinGaloisEqPred842 sc g ≤ q →
    (w.res p).CoreArithmeticNs28 E.cur.D.matrixLinearDef_38 OnePoint.infty q ≤ E.witt_subspace_eq_lem_2268 (6 * E.artinGaloisDef_346 * √sc.T)

namespace ArtinGaloisNs1760

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] {N : ℕ} [NeZero N]
  {AlgebraicNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {p : CoreArithmeticNs226 L}
  (S : ArtinGaloisNs1760 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C p)

def Φ (v : C) : (w.A.res p.1.P).M.F := w.primeDef_126 p (S.xs v)

def u (v : C) : (w.A.res p.1.P).M.F := w.primeDef_126 p (S.us v)

def artinGaloisDef_908 : ℝ := norm_integral_eq_of_measurable_lem (S.Φ S.D.c₀) ^ 2

def wittSubspaceDef_592 : ℝ := norm_integral_eq_of_measurable_lem (S.u S.D.c₀) ^ 2

def δ : ℝ≥0 := (S.val_fld_3224 ^ (-40 : ℤ)).toNNReal

def artinGaloisDef_392 : ℝ := g.β * S.val_fld_3224 ^ (-140 : ℤ)

def IsArtinGaloisLePred80 (ζ : ConvexMeasureNs1422 (primePrimeDef_4 p.1.P) (w.A.res p.1.P).M) (IsFinrankExistsPred28 HI : ℝ≥0) (mvpolyPolyProdDef_8 sumDef_106 : ℝ) : Prop :=
  ζ.ConvexMeasureNs310 ∧ norm_integral_eq_of_measurable_lem ζ ^ 2 ≤ S.artinGaloisDef_908 + S.val_fld_3224 ^ (-200 : ℤ) ∧
  (HI : ℝ) * sumDef_106 - S.artinGaloisDef_392 ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty (HI • S.E.CoreArithmeticNs2796 S.E.Y) ζ - ζ.matrix_linear_le_lem_12 ∧
  (∀ v, (IsFinrankExistsPred28 : ℝ) * mvpolyPolyProdDef_8 - S.artinGaloisDef_392 ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 (S.E.IsConvexMeasureExistsPred2 v) (IsFinrankExistsPred28 • S.E.CoreArithmeticNs2796 fun o => (S.E.zmodDef_102 v o, S.E.MatrixLinearNs2022.T₀ o)) ζ) ∧
  (∀ v, ((S.δ * IsFinrankExistsPred28 : ℝ≥0) : ℝ) * S.artinGaloisDef_908 - S.artinGaloisDef_392 ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 (S.E.IsConvexMeasureExistsPred2 v) ((S.δ * IsFinrankExistsPred28) • S.Φ v) ζ) ∧
  -(HI : ℝ) * (mvpolyPolyProdDef_8 + sumDef_106) - S.artinGaloisDef_392 ≤ HI * tensorLiouvilleDef_126 ζ (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (primePrimeDef_4 p.1.P) (w.primeDef_126 p (S.B.mvpoly_poly_eq_lem_14 w.W)))

end ArtinGaloisNs1760

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
