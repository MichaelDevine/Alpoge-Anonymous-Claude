module
public import Proofs.WittSubspace.ConvexMeasureNs188CardAbsSum
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureExists
public import Proofs.ConvexMeasure.ConvexMeasureNs188WittSubspaceEq
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.MatrixLinearNs2208ConvexMeasureLe
public import Proofs.MatrixLinear.MatrixLinearNs2414MatrixLinearEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart85

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs904
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix ArtinDedekindLSeries.WittSubspaceNs408 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {X : MatrixLinearNs850 m Ω (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U))}
  {φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170} (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ) {ξ : MatrixZmodStruct10 W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

def matrixDetDef_14 (v : AlgClosureLoc6 p) : GL (Fin 2) (AlgClosureLoc6 p) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, v; 0, 1] (by simp [Matrix.det_fin_two_of])

def wittSubspaceDef_294 (c : Fin (r + 1) → ℕ → ℝ≥0) : W.M.F := zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 c U) (fun ω α => IsCardAbsSumLePred2 ι r α ω) 1

structure WittTeichmullerStruct (ξ : MatrixZmodStruct10 W (m + 1)) (c : Fin (r + 1) → ℕ → ℝ≥0) (η : CurveReduction p W.M) : Prop where
  convex_measure_eq_lem_2858 : η.ConvexMeasureNs310
  fib : ∀ s : (AlgClosureLoc6 p)ˣ, (s : AlgClosureLoc6 p) ≠ 1 →
    η.convex_measure_eq_lem_120 ((s : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) = ξ (IsCardAbsSumLePred2 ι r) (matrixDef_820 r (WittVector.teichmuller p (s : AlgClosureLoc6 p))) (convexMeasureDef_4 (m + 1) c)
  combinatorics_graph_prop_of_mvpoly_poly_lem_36 : ConvexMeasureNs1422.convex_measure_le_lem_46 ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) (IsWittSubspaceEventuallyPred2 hφ (X := X) r).up η =
    -tensorLiouvilleDef_126 (IsWittSubspaceEventuallyPred2 hφ (X := X) r).deriv_norm_integral_le_lem_2 (wittSubspaceDef_294 (U := U) (m := m) S ι c)
  prop_fld_408 : ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty (IsWittSubspaceEventuallyPred2 hφ (X := X) r).deriv_norm_integral_le_lem_2 η = -tensorLiouvilleDef_126 (IsWittSubspaceEventuallyPred2 hφ (X := X) r).up (wittSubspaceDef_294 (U := U) (m := m) S ι c)
  dg : η.matrix_linear_le_lem_12 ≤ -tensorLiouvilleDef_126 (IsWittSubspaceEventuallyPred2 hφ (X := X) r).up (wittSubspaceDef_294 (U := U) (m := m) S ι c) - tensorLiouvilleDef_126 (IsWittSubspaceEventuallyPred2 hφ (X := X) r).deriv_norm_integral_le_lem_2 (wittSubspaceDef_294 (U := U) (m := m) S ι c)

theorem witt_subspace_prop_lem_496 (hr : 1 ≤ r) (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam)
    (hξ : IsWittSubspaceEqPred172 S U lam m ξ)
    (hX : ∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N) (hc : IsConvexMeasureEqZeroPred4 (m + 1) c) :
    ∃ η : CurveReduction p W.M, WittTeichmullerStruct S ι hφ (X := X) (U := U) ξ c η := by
  have hκ : 0 < primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) := ok.pos
  have h1 : (sumDef_224 r) 1 = 1 := by
    unfold sumDef_224
    rw [Finsupp.finset_sum_apply, Finset.sum_eq_single (⟨1, by omega⟩ : Fin (r + 1))]
    · simp
    · intro b _ hb
      rw [Finsupp.single_apply, if_neg]
      intro h
      exact hb (Fin.ext h)
    · simp
  have hk : -sumDef_224 r ≠ 0 := by
    intro h
    have h' := congrArg (fun f : ℕ →₀ ℤ => f 1) h
    simp [Finsupp.neg_apply, h1] at h'
  have hat : ∀ a, (IsWittSubspaceEventuallyPred2 hφ (X := X) r).up.schemes_curves_eq_lem_2 {a} = 0 := fun a => by
    show (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.core_arithmetic_le_lem_114 (-sumDef_224 r)).up).schemes_curves_eq_lem_2 {a} = 0
    rw [ConvexMeasureNs826.convex_measure_eq_lem_1608]
    exact ArtinDedekindLSeries.ConvexMeasureNs188.convex_measure_eq_zero_lem_432 X hκ hk a
  obtain ⟨h_le_hyp_1094, h_tot_deg_le_hyp_6⟩ := MatrixLinearNs2208.convex_measure_prop_lem_980 S ι hφ (r := r) hU hUI ok hX
  obtain ⟨η, hfin, h_step_hyp_26934, h0, hinf, matrix_linear_eq_lem_5466⟩ := ArtinDedekindLSeries.ConvexMeasureNs188.convex_measure_ne_zero_lem_154 (N := IsWittSubspaceEventuallyPred2 hφ (X := X) r) hat h_le_hyp_1094 h_tot_deg_le_hyp_6
    (MatrixLinearNs2208.convex_measure_eq_zero_lem_70 S ι hU hUI hc) (MatrixLinearNs2208.matrix_linear_prop_lem_2438 S ι hφ hU hUI ok hX hc)
    (fun s => ξ (IsCardAbsSumLePred2 ι r) (matrixDef_820 r (WittVector.teichmuller p s)) (convexMeasureDef_4 (m + 1) c))
    (fun s => witt_subspace_eq_lem_2882 S ι hφ hU hUI ok hξ hX hc s)
  exact ⟨η, hfin, fun s hs => h_step_hyp_26934 s (Units.ne_zero s) hs, h0, hinf, matrix_linear_eq_lem_5466⟩

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs904
