module
public import Proofs.WittSubspace.ConvexMeasureNs904MatrixDet14
public import Proofs.ConvexMeasure.ConvexMeasureNs1192ConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs892
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix ArtinDedekindLSeries.WittSubspaceNs408 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs904

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (ι : ℕ ↪ ℕ) {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {X : MatrixLinearNs850 m Ω (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U))}
  {φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170} (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ) {ξ : MatrixZmodStruct10 W (m + 1)} {c : Fin (0 + 1) → ℕ → ℝ≥0}

theorem matrix_ne_lem_16 {R : Type*} [CommRing R] (s : R) : matrixDef_820 0 s = 1 := by
  ext i l
  fin_cases i
  fin_cases l
  simp [matrixDef_820]

theorem convex_measure_prop_lem_1326 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam)
    (hξ : IsWittSubspaceEqPred172 S U lam m ξ)
    (hX : ∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N) (hc : IsConvexMeasureEqZeroPred4 (m + 1) c) :
    ∃ η : CurveReduction p W.M, WittTeichmullerStruct S ι hφ (X := X) (U := U) ξ c η := by
  have hL : MatrixLinearNs1134 (fun ω α => IsCardAbsSumLePred2 (p := p) (m := m) ι 0 α ω) := by
    have h := matrix_linear_eq_of_zmod_lem_106 (p := p) (m := m) (ι := ι) (1 : MatrixLinearNs806 p m) (0 + 1)
    simpa [IsCardAbsSumLePred2, MatrixLinearNs370.matrix_linear_exists_lem] using h
  have h_step_hyp_22448 : ∀ (v : ZMod (p ^ (m + 1))) (z : Fin (0 + 1) → ZMod (p ^ (m + 1))), sumDef_528 v z = z := by
    intro v z
    simp [sumDef_528, matrix_ne_lem_16]
  have hst : ∀ n : ℕ, AnalyticZeroFree.ConvexMeasureNs1910 n (0 : ℕ → ℝ → ℝ≥0) := fun _ =>
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have witt_subspace_eq_zero_lem_174 : ∀ a : AbsAbsStruct 0, (∀ i, a i = 0) → ∀ v : ℤ,
      zmodZmodDef_46 S (m + 1) a (fun ω α => IsCardAbsSumLePred2 ι 0 α ω) v = 0 := by
    intro a ha v
    have ha' : a = 0 := funext ha
    subst ha'
    simp only [zmodZmodDef_46, h_step_hyp_22448]
    have h := AnalyticZeroFree.Cone.convex_measure_eq_of_zmod_lem_190 S (A := fun _ : Fin (0 + 1) => (0 : ℕ → ℝ → ℝ≥0))
      (fun _ => hst (m + 1)) (0 : ℝ≥0) hL
    simpa using h
  have hdn : (IsWittSubspaceEventuallyPred2 hφ (X := X) 0).deriv_norm_integral_le_lem_2 = 0 :=
    (witt_subspace_prop_lem_154 (r := 0) S ι hφ hU hUI ok hX).1.trans (witt_subspace_eq_zero_lem_174 _ (fun i => by
      fin_cases i; simp) 0)
  have mvpoly_poly_ideal_exists_lem_42 : (IsWittSubspaceEventuallyPred2 hφ (X := X) 0).up = 0 := by
    have h := witt_subspace_prop_lem_368 (r := 0) S ι hφ hU hUI ok hX
    rw [witt_subspace_eq_zero_lem_174 (artinGaloisDef_1596 0 (m + 1) (artinGaloisDef_1432 U)) (fun i => by simp [artinGaloisDef_1596]) 0,
      witt_subspace_eq_zero_lem_174 (convexMeasureDef_56 0 (m + 1) (artinGaloisDef_1432 U)) (fun i => by simp [convexMeasureDef_56]) 0, CoreArithmeticNs3666.convex_measure_eq_lem_2852] at h
    exact h
  refine ⟨ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (wittSubspaceDef_294 (U := U) (m := m) S ι c), ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · show (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ _).PolynomialRingsNs64 ≠ ⊤
    rw [ConvexMeasureNs1422.convex_measure_eq_zero_lem_86]
    exact ENNReal.zero_ne_top
  · intro s _
    have h := ConvexMeasureNs1192.convex_measure_eq_lem_3118 (r := 0) S ι hU hUI hξ hc
    rw [matrix_ne_lem_16] at h
    rw [ConvexMeasureNs1422.convex_measure_eq_lem_5472, matrix_ne_lem_16]
    exact h
  · rw [mvpoly_poly_ideal_exists_lem_42, ConvexMeasureNs1422.convex_measure_eq_zero_lem_968, hdn, CoreArithmeticNs3666.convex_measure_eq_zero_lem_578, neg_zero]
  · rw [hdn, ConvexMeasureNs1422.convex_measure_eq_zero_lem_968, mvpoly_poly_ideal_exists_lem_42, CoreArithmeticNs3666.convex_measure_eq_zero_lem_578, neg_zero]
  · rw [mvpoly_poly_ideal_exists_lem_42, hdn]
    simp [ConvexMeasureNs1422.matrix_linear_le_lem_12, ConvexMeasureNs1422.convex_measure_eq_zero_lem_86]

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs892
