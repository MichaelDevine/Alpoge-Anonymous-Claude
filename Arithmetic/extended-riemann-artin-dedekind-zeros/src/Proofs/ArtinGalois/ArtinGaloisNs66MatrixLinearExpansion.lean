module
public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGaloisNs750
public import Proofs.ArtinGalois.QuantitativeCoreArithmeticNs3832

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ArtinDedekindLSeries.ArtinGaloisNs66
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs750

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] {N : ℕ} [NeZero N]
  {AlgebraicNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ArtinGaloisStruct10 w.toExt} {p : CoreArithmeticNs226 L}
  {S : ConvexMeasureIncNs w.toConvexMeasureReductionNs cp p}

def MatrixLinearExpansionNs (D : ArtinGaloisNs750 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C S) (u : 𝓞 L) (x : w.W.M.F) : Prop :=
  ∃ V₀ : towerBound → 𝓞 L, Loc V₀ ∧ card_abs_prod_le_lem (fun o => V₀ o ≠ D.MatrixLinearNs2022.V none o + u * D.MatrixLinearNs2022.V (some (.inr ())) o) ≤ sc.τ / 4 ∧
    w.ArtinGaloisNs2986 sc D.MatrixLinearNs2022.a (fun α => α.elim V₀ fun γ => w.artinGaloisDef_1058 1 (D.MatrixLinearNs2022.U γ)) x

def IsFinrankCoeffNatDegExistsPred (D : ArtinGaloisNs750 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C S) (x : w.W.M.F) : Prop :=
  w.ArtinGaloisNs2986 sc (D.MatrixLinearNs2022.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.MatrixLinearNs2022.τ) (some (.inr ()), D.MatrixLinearNs2022.τ)) D.MatrixLinearNs2022.V x

end ArtinGaloisNs750

structure ArtinGaloisNs2042 (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (c : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
    (h_step_hyp_47426 h_step_hyp_44734 : Type) [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] (N : ℕ) [NeZero N]
    (AlgebraicNumbers : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)] (C : Type) [Fintype C] [DecidableEq C] {cp : ArtinGaloisStruct10 w.toExt}
    {p : CoreArithmeticNs226 L} (S : ConvexMeasureIncNs w.toConvexMeasureReductionNs cp p) where
  D : ArtinGaloisNs750 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C S
  E : ArtinGaloisNs750 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C S
  X_eq : E.MatrixLinearNs2022.X = D.MatrixLinearNs2022.X
  witt_subspace_eq_lem_2884 : E.Y = D.Y
  val_fld_5640 : E.MatrixLinearNs2022.T₀ = D.MatrixLinearNs2022.T₀
  val_fld_4746 : E.ul = D.ul
  val_fld_5774 : E.c₀ = D.c₀
  val_fld_2194 : D.MatrixLinearNs2022.MatrixLinearNs298 = g.β
  val_fld_1142 : E.MatrixLinearNs2022.MatrixLinearNs298 = g.β
  b : ℕ
  b' : ℕ
  node : ∀ a : 𝓞 L, ∃ s : PrimeZmodPrimeStruct p.1.P,
    s ^ ((p.1.P : ℕ) ^ b) = p.1.ι (D.MatrixLinearNs2022.τ • a) ∧ s ^ ((p.1.P : ℕ) ^ b') = p.1.ι (E.MatrixLinearNs2022.τ • a)
  wide : max (((p.1.P : ℕ) : ℝ) ^ b * D.hi) (((p.1.P : ℕ) : ℝ) ^ b' * E.hi) ≤
    Fintype.card C / 2 * min (((p.1.P : ℕ) : ℝ) ^ b * D.lo) (((p.1.P : ℕ) : ℝ) ^ b' * E.lo)
  IsMatrixLePred24 : ((p.1.P : ℕ) : ℝ) ^ b * D.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ b' * E.lo) ∨
    ((p.1.P : ℕ) : ℝ) ^ b' * E.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ b * D.lo)
  xs : C → w.W.M.F
  prop_fld_620 : ∀ v, D.MatrixLinearExpansionNs (D.ul v) (xs v)
  us : C → w.W.M.F
  prop_fld_1694 : ∀ v, E.MatrixLinearExpansionNs (D.ul v) (us v)
  artin_galois_eq_lem_6740 : ∀ v, norm_integral_eq_of_measurable_lem (S.zmodZmodDef (xs v)) = norm_integral_eq_of_measurable_lem (S.zmodZmodDef (xs D.c₀))
  artin_galois_eq_lem_10364 : ∀ v, norm_integral_eq_of_measurable_lem (S.zmodZmodDef (us v)) = norm_integral_eq_of_measurable_lem (S.zmodZmodDef (us D.c₀))
  integral_eq_lem_164 : ∀ v, tensorLiouvilleDef_126 (S.zmodZmodDef (xs v)) (S.zmodZmodDef (us v)) = tensorLiouvilleDef_126 (S.zmodZmodDef (xs D.c₀)) (S.zmodZmodDef (us D.c₀))
  u' : w.W.M.F
  val_fld_6248 : E.IsFinrankCoeffNatDegExistsPred u'
  v₁ : C
  val_fld_6330 : ℝ
  prop_fld_2312 : 0 ≤ val_fld_6330
  val_fld_172 : tensorLiouvilleDef_126 (S.zmodZmodDef (us v₁)) (E.CoreArithmeticNs2796 E.MatrixLinearNs2022.X) ≤ E.sumDef_106 + val_fld_6330
  prop_fld_2348 : w.W.M.F
  coreArithmeticDef_1150 : w.W.M.F
  val_fld_3818 : AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs3832 w.toConvexMeasureReductionNs (IsMvpolyPolyIdealEqZeroPred12 w.W D.MatrixLinearNs2022.X)
  val_fld_2640 : AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs3832 w.toConvexMeasureReductionNs prop_fld_2348
  val_fld_5578 : AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs3832 w.toConvexMeasureReductionNs (IsMvpolyPolyIdealEqZeroPred12 w.W D.Y)
  val_fld_68 : AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs3832 w.toConvexMeasureReductionNs coreArithmeticDef_1150
  val_fld_1122 : FilteredRingGrading.ConvexMeasureShiftNs (IsMvpolyPolyIdealEqZeroPred12 w.W D.MatrixLinearNs2022.X) prop_fld_2348
  val_fld_6132 : FilteredRingGrading.ConvexMeasureShiftNs (IsMvpolyPolyIdealEqZeroPred12 w.W D.Y) coreArithmeticDef_1150
  val_fld_2110 : FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 w.W D.MatrixLinearNs2022.X) prop_fld_2348 (xs D.c₀)
  val_fld_3876 : FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 w.W D.MatrixLinearNs2022.X) prop_fld_2348 u'
  val_fld_1112 : FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 w.W D.Y) coreArithmeticDef_1150 (xs D.c₀)
  val_fld_1846 : FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 w.W D.Y) coreArithmeticDef_1150 u'
  val_fld_2914 : tensorLiouvilleDef_126 (xs D.c₀) (IsMvpolyPolyIdealEqZeroPred12 w.W D.MatrixLinearNs2022.X) ≤ D.sumDef_244 + val_fld_6330
  val_fld_3462 : tensorLiouvilleDef_126 (xs D.c₀) (IsMvpolyPolyIdealEqZeroPred12 w.W D.Y) ≤ D.sumDef_106 + val_fld_6330
  val_fld_4876 : tensorLiouvilleDef_126 u' (IsMvpolyPolyIdealEqZeroPred12 w.W D.MatrixLinearNs2022.X) ≤ E.sumDef_106 + val_fld_6330
  val_fld_3084 : tensorLiouvilleDef_126 u' (IsMvpolyPolyIdealEqZeroPred12 w.W D.Y) ≤ E.sumDef_244 + val_fld_6330
  abs_le_lem_2392 : |norm_integral_eq_of_measurable_lem (S.zmodZmodDef u') ^ 2 - norm_integral_eq_of_measurable_lem (S.zmodZmodDef (us D.c₀)) ^ 2| ≤ val_fld_6330
  MvpolyPolyStruct30 : ℝ
  prop_fld_1400 : 1 ≤ MvpolyPolyStruct30
  sum_le_lem_802 : D.hi ≤ g.β * MvpolyPolyStruct30 ∧ E.hi ≤ g.β * MvpolyPolyStruct30
  val_fld_5628 : ((p.1.P : ℕ) : ℝ) ^ b * D.hi ≤ g.β * MvpolyPolyStruct30 ∧ ((p.1.P : ℕ) : ℝ) ^ b' * E.hi ≤ g.β * MvpolyPolyStruct30
  pow_le : ((p.1.P : ℕ) : ℝ) ^ b ≤ MvpolyPolyStruct30 ^ 3 ∧ ((p.1.P : ℕ) : ℝ) ^ b' ≤ MvpolyPolyStruct30 ^ 3
  abs_le_lem_2132 : norm_integral_eq_of_measurable_lem (S.zmodZmodDef (xs D.c₀)) ^ 2 ≤ MvpolyPolyStruct30 ∧ norm_integral_eq_of_measurable_lem (S.zmodZmodDef (us D.c₀)) ^ 2 ≤ MvpolyPolyStruct30 ∧ norm_integral_eq_of_measurable_lem (S.zmodZmodDef u') ^ 2 ≤ MvpolyPolyStruct30
  prop_fld_1314 : g.η⁻¹ ≤ MvpolyPolyStruct30
  convex_measure_le_lem_2342 : g.η ≤ 1
  convex_measure_le_lem_568 : D.mvpolyPolyProdDef_8 ≤ MvpolyPolyStruct30 ∧ D.sumDef_106 ≤ MvpolyPolyStruct30 ∧ D.sumDef_244 ≤ MvpolyPolyStruct30 ∧ E.mvpolyPolyProdDef_8 ≤ MvpolyPolyStruct30 ∧ E.sumDef_106 ≤ MvpolyPolyStruct30 ∧ E.sumDef_244 ≤ MvpolyPolyStruct30
  prop_fld_2062 : MvpolyPolyStruct30 ≤ sc.T ^ ((1 : ℝ) / 10)
  matrix_linear_eq_lem_3124 : norm_integral_eq_of_measurable_lem (S.CoreArithmeticNs2796 D.MatrixLinearNs2022.X) ^ 2 ≤ MvpolyPolyStruct30 ∧ norm_integral_eq_of_measurable_lem (S.CoreArithmeticNs2796 D.Y) ^ 2 ≤ MvpolyPolyStruct30

end ArtinDedekindLSeries.ArtinGaloisNs66
