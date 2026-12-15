module
public import Proofs.WittSubspace.ConvexMeasureNs904MatrixDet14
public import Proofs.ConvexMeasure.ConvexMeasureNs1396MatrixLinearExists
public import Proofs.ConvexMeasure.ConvexMeasureNs2076ConvexMeasure836
public import Proofs.ConvexMeasure.ConvexMeasureNs1466ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1466ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1466ConvexMeasure614
public import Proofs.MatrixLinear.ConvexMeasureNs1466MatrixLinearEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2318MetricConvexMeasureEqPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs904
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix ArtinDedekindLSeries.WittSubspaceNs408 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {X : MatrixLinearNs850 m Ω (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U))}
  {φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170} (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ) {ξ : MatrixZmodStruct10 W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

private theorem witt_subspace_eq_lem_2334 : MatrixLinearNs1134 (fun ω α => IsCardAbsSumLePred2 (p := p) (m := m) ι r α ω) := by
  have h := matrix_linear_eq_of_zmod_lem_106 (p := p) (m := m) (ι := ι) (1 : MatrixLinearNs806 p m) (r + 1)
  simpa [IsCardAbsSumLePred2, MatrixLinearNs370.matrix_linear_exists_lem] using h

private theorem convex_measure_lt_lem_26 (k : Fin (r + 1) → ℕ) (n : ℕ) (U : Set ℝ) :
    (fun i => k i • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n (artinGaloisDef_1432 U)) =
      convexMeasureDef_830 (fun i j => if j < n then (k i : ℝ≥0) else 0) U := by
  funext i j μ
  simp only [convexMeasureDef_830, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, Pi.smul_apply]
  split_ifs <;> simp [nsmul_eq_mul]

private theorem convex_measure_lt_lem_156 (k : Fin (r + 1) → ℕ) (n : ℕ) :
    IsConvexMeasureEqZeroPred4 n (fun i j => if j < n then (k i : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => ?_, fun i j hj => by simp [not_lt.2 hj]⟩
  by_cases hb : b < n
  · have ha : a < n := lt_of_le_of_lt hab hb
    simp [ha, hb]
  · simp [hb]

private theorem witt_subspace_eq_lem_2422 (n : ℕ) (U : Set ℝ) :
    IsConvexMeasureLePred114 p (fun i : Fin (r + 1) => (i : ℕ) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n (artinGaloisDef_1432 U)) := by
  intro i j μ _
  simp only [Pi.smul_apply, Fin.coe_castSucc, Fin.val_succ]
  exact nsmul_le_nsmul_left zero_le (Nat.le_succ _)

theorem witt_subspace_prop_lem_362 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (hξ : IsWittSubspaceEqPred172 S U lam m ξ)
    (hX : ∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N) (hc : IsConvexMeasureEqZeroPred4 (m + 1) c)
    {η : CurveReduction p W.M} (hη : WittTeichmullerStruct S ι hφ (X := X) (U := U) ξ c η) (hfc : ConvexMeasureNs1216 p (convexMeasureDef_830 c U)) :
    η.matrix_linear_le_lem_12 ≤ sumPrimeDef_10 p (m + 1) (convexMeasureDef_830 c U) ∧
    (∀ x : ℝ≥0, x ≤ 1 → x * primeSumPrimeDef p (m + 1) (convexMeasureDef_56 r (m + 1) (artinGaloisDef_1432 U)) (convexMeasureDef_830 c U) ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty (x • zmodDef_228 S (m + 1) (convexMeasureDef_56 r (m + 1) (artinGaloisDef_1432 U)) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω)) η) ∧
    (∀ y, IsConvexMeasureEqZeroPred4 (m + 1) y → ConvexMeasureNs1216 p (convexMeasureDef_830 y U) → IsPrimeLePred16 p (artinGaloisDef_1432 U) (convexMeasureDef_830 y U) →
      primeSumPrimeDef p (m + 1) (convexMeasureDef_830 y U) (convexMeasureDef_830 c U) ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty (zmodDef_228 S (m + 1) (convexMeasureDef_830 y U) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω)) η) ∧
    ∀ y, IsConvexMeasureEqZeroPred4 (m + 1) y → ConvexMeasureNs1216 p (convexMeasureDef_830 y U) → ∀ v : Node2,
      tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (IsAbsZmodPropPred8 S (m + 1) (convexMeasureDef_830 y U) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) v)) η = primePrimeDef_12 p (m + 1) (convexMeasureDef_830 y U) (convexMeasureDef_830 c U) := by
  classical
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => IsCardAbsSumLePred2 (p := p) (m := m) ι r α ω) := witt_subspace_eq_lem_2334 ι
  have h_step_hyp_16730 : MeasurableSet U := hU.measurableSet
  have ha : IsConvexMeasureEqPred56 (m + 1) (convexMeasureDef_830 c U) := ConvexMeasureNs2076.convex_measure_prop_of_measurable_lem_98 hc h_step_hyp_16730 hUI
  have h_step_hyp_52374 : IsConvexMeasureEqPred56 (m + 1) (fun i : Fin (r + 1) => (i : ℕ) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) := by
    rw [convex_measure_lt_lem_26 (fun i : Fin (r + 1) => (i : ℕ)) (m + 1) U]
    exact ConvexMeasureNs2076.convex_measure_prop_of_measurable_lem_98 (convex_measure_lt_lem_156 _ _) h_step_hyp_16730 hUI
  have hdn : tensorLiouvilleDef_126 (IsWittSubspaceEventuallyPred2 hφ (X := X) r).deriv_norm_integral_le_lem_2 (wittSubspaceDef_294 (U := U) (m := m) S ι c) =
      primeSumPrimeDef p (m + 1) (fun i : Fin (r + 1) => (i : ℕ) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (convexMeasureDef_830 c U) := by
    rw [(witt_subspace_prop_lem_154 S ι hφ hU hUI ok hX).1, wittSubspaceDef_294, ← convex_measure_eq_lem_2354 S h_step_hyp_52374 (witt_subspace_eq_lem_2422 (m + 1) U) IsConvexMeasureExistsPred82 1]
    exact convex_measure_eq_lem_1360 S h_step_hyp_52374 ha IsConvexMeasureExistsPred82 (some 1)
  have mvpoly_poly_ideal_exists_lem_42 := ConvexMeasureNs1466.convex_measure_prop_lem_1746 S ι hφ hU hUI ok hX hc hfc
  have IsPolyCoeffNatDegLePred6 := ConvexMeasureNs1466.convex_measure_eq_of_measurable_lem_14 (r := r) h_step_hyp_16730 hUI hc
  refine ⟨?_, ?_, ConvexMeasureNs1466.convex_measure_prop_lem_614 S ι hφ hU hUI ok hξ hX hc hη hfc, ?_⟩
  · have := hη.dg
    linarith
  · intro x hx
    have hcon : ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty (zmodDef_228 S (m + 1) (convexMeasureDef_56 r (m + 1) (artinGaloisDef_1432 U))
        (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω)) η = primeSumPrimeDef p (m + 1) (convexMeasureDef_56 r (m + 1) (artinGaloisDef_1432 U)) (convexMeasureDef_830 c U) := by
      rw [← (witt_subspace_prop_lem_154 S ι hφ hU hUI ok hX).2, hη.prop_fld_408, mvpoly_poly_ideal_exists_lem_42, neg_neg]
    have h1 := ConvexMeasureNs1422.matrix_linear_eq_lem_7412 η OnePoint.infty 0 (zmodDef_228 S (m + 1) (convexMeasureDef_56 r (m + 1) (artinGaloisDef_1432 U))
      (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω)) (x : ℝ) ⟨x.2, by exact_mod_cast hx⟩
    dsimp only at h1
    rw [ConvexMeasureNs1422.convex_measure_eq_zero_lem_968, PlacedTensorLiouville.CoreArithmeticNs3666.CoreArithmeticNs2318.core_arithmetic_eq_lem_25250 _ hx, hcon] at h1
    simpa using h1
  · intro y hy hfy v
    haveI : Infinite (OnePoint (AlgClosureLoc6 p)) := Infinite.of_injective _ OnePoint.coe_injective
    have key : ∀ t : AlgClosureLoc6 p, t ≠ 0 → t ≠ 1 → t ≠ ((v.getD 0 : ℤ) : AlgClosureLoc6 p) →
        tensorLiouvilleDef_126 (IsAbsZmodPropPred8 S (m + 1) (convexMeasureDef_830 y U) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) v) (η.convex_measure_eq_lem_120 (t : OnePoint (AlgClosureLoc6 p))) =
          primePrimeDef_12 p (m + 1) (convexMeasureDef_830 y U) (convexMeasureDef_830 c U) := by
      intro t matrix_linear_exists_lem_1318 core_arithmetic_eq_lem_1284 htv
      have hf := hη.fib (Units.mk0 t matrix_linear_exists_lem_1318) (by simpa using core_arithmetic_eq_lem_1284)
      simp only [Units.val_mk0] at hf
      rw [hf]
      cases v with
      | none => exact ConvexMeasureNs1466.matrix_linear_eq_lem_14134 (Z := IsCardAbsSumLePred2 (m := m) ι r) S hU hUI ok hξ hc hfc hy hfy IsConvexMeasureExistsPred82 _
      | some k =>
        simp only [Option.getD_some] at htv
        refine convex_measure_eq_lem_2464 (Z := IsCardAbsSumLePred2 (m := m) ι r) S hU hUI ok hξ hc hfc hy hfy IsConvexMeasureExistsPred82 ?_
        apply WittVector.isUnit_of_coeff_zero_ne_zero
        have h0 : (WittVector.teichmuller p t - ((k : ℤ) : WittVector p (AlgClosureLoc6 p))).coeff 0 = t - (k : AlgClosureLoc6 p) := by
          change WittVector.constantCoeff (WittVector.teichmuller p t - ((k : ℤ) : WittVector p (AlgClosureLoc6 p))) = _
          rw [map_sub, map_intCast]
          change (WittVector.teichmuller p t).coeff 0 - _ = _
          rw [WittVector.teichmuller_coeff_zero]
        rw [h0]
        exact sub_ne_zero.2 htv
    have hfin : ({OnePoint.infty, ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)), ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)),
        (((v.getD 0 : ℤ) : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))} : Set (OnePoint (AlgClosureLoc6 p))).Finite := by
      simp
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ s in cofinite,
        tensorLiouvilleDef_126 (IsAbsZmodPropPred8 S (m + 1) (convexMeasureDef_830 y U) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) v) (η.convex_measure_eq_lem_120 s) =
          primePrimeDef_12 p (m + 1) (convexMeasureDef_830 y U) (convexMeasureDef_830 c U) := by
      refine Filter.eventually_cofinite.2 (hfin.subset ?_)
      intro s hs
      induction s using OnePoint.rec with
      | infty => simp
      | coe t =>
        by_contra hF
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, OnePoint.coe_ne_infty, false_or,
          OnePoint.coe_injective.eq_iff, not_or] at hF
        exact hs (key t hF.1 hF.2.1 hF.2.2)
    have hlim := ConvexMeasureNs1422.tendsto_eq_lem_522 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (IsAbsZmodPropPred8 S (m + 1) (convexMeasureDef_830 y U) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) v)) η
    simp only [ConvexMeasureNs1422.convex_measure_eq_lem_5472] at hlim
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun s h => h.symm))

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs904
