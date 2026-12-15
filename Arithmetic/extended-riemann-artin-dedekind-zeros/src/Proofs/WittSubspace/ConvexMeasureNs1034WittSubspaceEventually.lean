module
public import Proofs.WittSubspace.ConvexMeasureNs904MatrixDet14
public import Proofs.CoreArithmetic.WittSubspaceNs408WittSubspaceLe
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogEventually42
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1466.ConvexMeasureNs1034
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix ArtinDedekindLSeries.WittSubspaceNs408 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs904

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {X : MatrixLinearNs850 m Ω (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U))}
  {φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170} (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ) {ξ : MatrixZmodStruct10 W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}


omit [NeZero p] in
private theorem witt_subspace_eventually_lem_12 {P : OnePoint (AlgClosureLoc6 p) → Prop}
    (h : ∀ s : (AlgClosureLoc6 p)ˣ, (s : AlgClosureLoc6 p) ≠ 1 → P ((s : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))) : ∀ᶠ s in Filter.cofinite, P s := by
  rw [Filter.eventually_cofinite]
  refine (Set.toFinite ({OnePoint.infty, ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)), ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))} :
    Set (OnePoint (AlgClosureLoc6 p)))).subset ?_
  intro s hs
  induction s using OnePoint.rec with
  | infty => simp
  | coe t =>
    by_cases h0 : t = 0
    · simp [h0]
    by_cases h1 : t = 1
    · simp [h1]
    exact absurd (h (Units.mk0 t h0) h1) hs

theorem witt_subspace_prop_lem_652 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam)
    (hξ : IsWittSubspaceEqPred172 S U lam m ξ)
    (hX : ∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N) (hc : IsConvexMeasureEqZeroPred4 (m + 1) c)
    {η : CurveReduction p W.M} (hη : WittTeichmullerStruct S ι hφ (X := X) (U := U) ξ c η) {w : W.M.F}
    (hw : (IsWittSubspaceEventuallyPred2 hφ (X := X) r).WittSubspacePointsNs4 w) :
    tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ w) η = tensorLiouvilleDef_126 w (wittSubspaceDef_294 (U := U) (m := m) S ι c) := by
  classical
  haveI : Infinite (OnePoint (AlgClosureLoc6 p)) := Infinite.of_injective _ OnePoint.coe_injective
  have hfix : ∀ (D : ℕ) (t : (AlgClosureLoc6 p)ˣ), convexMeasureDef_274 ((IsWittSubspaceEventuallyPred2 hφ (X := X) r).tor p D t)⁻¹ • w = w := by
    intro D t
    refine PlacedTensorLiouville.MatrixLinearNs1650.convex_measure_eq_lem_7458 fun a => ?_
    rw [← map_inv, ConvexMeasureCellNs8.convex_measure_eq_lem_6262]
    exact ConvexMeasureCellNs8.convex_measure_iff_lem_206 (hw a) _
  have h_step_hyp_31074 : ∀ s : (AlgClosureLoc6 p)ˣ, (s : AlgClosureLoc6 p) ≠ 1 →
      tensorLiouvilleDef_126 w (η.convex_measure_eq_lem_120 ((s : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))) = tensorLiouvilleDef_126 w (wittSubspaceDef_294 (U := U) (m := m) S ι c) := by
    intro s hs
    rw [hη.fib s hs]
    obtain ⟨c', hc'⟩ := witt_subspace_eq_lem_2882 S ι hφ hU hUI ok hξ hX hc s
    have lim : Tendsto (fun D : ℕ => norm_integral_eq_of_measurable_lem w * (|c'| / (p : ℝ) ^ D * √(PlacedTensorLiouville.mass_2 (W.M.Sub Unit))))
        atTop (𝓝 0) := by
      simpa using ((ArtinDedekindLSeries.WittSubspaceNs408.CoreArithmeticNs2248.tendsto_prime_eq_lem_8 p |c'|).mul_const
        (√(PlacedTensorLiouville.mass_2 (W.M.Sub Unit)))).const_mul (norm_integral_eq_of_measurable_lem w)
    have hle : |tensorLiouvilleDef_126 w (ξ (IsCardAbsSumLePred2 ι r) (matrixDef_820 r (WittVector.teichmuller p (s : AlgClosureLoc6 p))) (convexMeasureDef_4 (m + 1) c)) -
        tensorLiouvilleDef_126 w (wittSubspaceDef_294 (U := U) (m := m) S ι c)| ≤ 0 := by
      refine ge_of_tendsto lim ?_
      filter_upwards [hc'] with D hD
      have hpos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
      have hd := ArtinDedekindLSeries.WittSubspaceNs408.CoreArithmeticNs2248.witt_subspace_le_lem_242 (div_nonneg (abs_nonneg c') hpos.le)
        (hD.mono (div_le_div_of_nonneg_right (le_abs_self c') hpos.le))
      have he : tensorLiouvilleDef_126 w (wittSubspaceDef_294 (U := U) (m := m) S ι c) =
          tensorLiouvilleDef_126 w (convexMeasureDef_274 ((IsWittSubspaceEventuallyPred2 hφ (X := X) r).tor p D (wittSubspaceDef_788 D s))⁻¹ • wittSubspaceDef_294 (U := U) (m := m) S ι c) := by
        conv_rhs => rw [← hfix D (wittSubspaceDef_788 D s)]
        rw [ConvexMeasureLatticeNs.convex_measure_le_lem_1476]
      rw [he]
      refine (abs_le_lem_896 _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (convex_measure_eq_zero_lem_728 _))
      rw [dist_comm]
      exact hd
    have h0 := abs_nonpos_iff.mp hle
    linarith
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ s in cofinite, tensorLiouvilleDef_126 ((ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ w : CurveReduction p W.M).convex_measure_eq_lem_120 s) (η.convex_measure_eq_lem_120 s) = tensorLiouvilleDef_126 w (wittSubspaceDef_294 (U := U) (m := m) S ι c) :=
    witt_subspace_eventually_lem_12 fun s hs => by rw [ConvexMeasureNs1422.convex_measure_eq_lem_5472]; exact h_step_hyp_31074 s hs
  exact tendsto_nhds_unique (ConvexMeasureNs1422.tendsto_eq_lem_522 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ w) η)
    (tendsto_const_nhds.congr' (matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun s h => h.symm))

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1466.ConvexMeasureNs1034
