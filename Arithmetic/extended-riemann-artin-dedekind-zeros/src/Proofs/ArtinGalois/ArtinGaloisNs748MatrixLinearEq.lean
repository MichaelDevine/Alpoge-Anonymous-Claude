module

public import Proofs.ArtinGalois.ArtinGaloisNs748AbsExistsPred58
public import Proofs.ArtinGalois.ArtinGaloisNs1798ArtinGalois2702
public import Proofs.ConvexMeasure.ArtinGaloisNs1798ConvexMeasureLe
public import Proofs.ConvexMeasure.ArtinGaloisNs748ConvexMeasureEqPart2
public import Proofs.ArtinGalois.ConvexMeasureIncNsConvexMeasureEq
public import Proofs.ArtinGalois.ArtinGaloisNs276SubmoduleMatrixCard
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureLt
public import Proofs.ConvexMeasure.ConvexMeasureBasicNs2BasicConvexMeasureEq

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748

open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs748.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {p : CoreArithmeticNs226 L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace ConvexMeasureNs30

theorem matrix_linear_eq_zero_lem_1342 (U : ConvexMeasureNs30 h p ℓ A ρ o) {γ : ℝ} (hγ : 2 * ρ * (U.e + 2 * U.θ) ≤ γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ AbsVariant h.toExt ℓ o → ∀ z : h.W.M.F, ConvexMeasurePermNs h.toExt ρ z →
      CoreArithmeticNs1634 h.toExt {y} {z} → ∀ o' : ℝ, 0 ≤ o' → PolynomialRingsNs1660 h.toExt ρ o' z →
        tensorLiouvilleDef_126 (U.s.prodDef_4.zmodZmodDef y) (U.s.prodDef_4.zmodZmodDef z) ≤ γ + ρ * o' := by
  intro y u h_step_hyp_306 z hz hap o' ho' h_step_hyp_53530
  simp only [AbsVariant, Set.mem_setOf_eq] at h_step_hyp_306
  obtain ⟨-, -, i, g, h_step_hyp_37684, -⟩ := h_step_hyp_306
  obtain ⟨z', h_step_hyp_24330, h_step_hyp_56560⟩ := h_step_hyp_53530
  have hρ : 0 ≤ ρ := dist_nonneg.trans hz.2
  obtain ⟨k, I, J, h_lt_hyp_1466, -, hA, hB⟩ := disjoint_exists_lem_62 h.toExt hap g⁻¹ U.I₀
  obtain ⟨h_mvpoly_poly_hyp_4, -⟩ := hA y rfl
  have h_step_hyp_56120 : ConvexMeasureConeNs26 J (k • z) := hB z rfl
  have hnr : ∀ w : h.W.M.F, norm_integral_eq_of_measurable_lem (U.s.prodDef_4.zmodZmodDef w) = norm_integral_eq_of_measurable_lem w := fun w => (U.s.prodDef_4.res.convex_measure_eq_lem_1674 w).2
  have hip : ∀ a b : h.W.M.F,
      tensorLiouvilleDef_126 (U.s.prodDef_4.zmodZmodDef (k • a)) (U.s.prodDef_4.zmodZmodDef (k • b)) = tensorLiouvilleDef_126 (U.s.prodDef_4.zmodZmodDef a) (U.s.prodDef_4.zmodZmodDef b) := by
    intro a b
    have hn : ∀ w : h.W.M.F, norm_integral_eq_of_measurable_lem (U.s.prodDef_4.zmodZmodDef (k • w)) = norm_integral_eq_of_measurable_lem (U.s.prodDef_4.zmodZmodDef w) := fun w => by
      rw [hnr, hnr, ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs276.convex_measure_mem_lem_478]
    unfold tensorLiouvilleDef_126
    rw [hn, hn, U.s.prodDef_4.convex_measure_eq_lem_1212, U.s.prodDef_4.convex_measure_eq_lem_1212, _root_.dist_smul]
  have h_step_hyp_52652 : dist (k • y) (U.val_fld_2370 i).1 ≤ U.θ := by
    rw [h_mvpoly_poly_hyp_4]
    have h1 : dist (g⁻¹ • y) (ℓ i).1 = dist y (g • (ℓ i).1) := by
      rw [← _root_.dist_smul g, smul_inv_smul]
    have h2 := (U.sum_ne_zero_of_abs_lem i).1
    calc dist (g⁻¹ • y) (U.val_fld_2370 i).1 ≤ dist (g⁻¹ • y) (ℓ i).1 + dist (ℓ i).1 (U.val_fld_2370 i).1 :=
          dist_triangle _ _ _
      _ ≤ U.θ := by rw [h1, dist_comm (ℓ i).1]; linarith
  have hnz : norm_integral_eq_of_measurable_lem (k • z) ≤ ρ := by rw [ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs276.convex_measure_mem_lem_478]; exact hz.2
  have polynomial_rings_prop_lem_452 : tensorLiouvilleDef_126 (U.s.prodDef_4.zmodZmodDef (k • y)) (U.s.prodDef_4.zmodZmodDef (k • z)) ≤
      tensorLiouvilleDef_126 (U.s.prodDef_4.zmodZmodDef (U.val_fld_2370 i).1) (U.s.prodDef_4.zmodZmodDef (k • z)) + ρ * U.θ := by
    have h1 := abs_le_lem_896 (U.s.prodDef_4.zmodZmodDef (k • z)) (U.s.prodDef_4.zmodZmodDef (k • y)) (U.s.prodDef_4.zmodZmodDef (U.val_fld_2370 i).1)
    rw [convex_measure_eq_lem_500 (U.s.prodDef_4.zmodZmodDef (k • z)) (U.s.prodDef_4.zmodZmodDef (k • y)),
      convex_measure_eq_lem_500 (U.s.prodDef_4.zmodZmodDef (k • z)) (U.s.prodDef_4.zmodZmodDef (U.val_fld_2370 i).1), hnr] at h1
    have hd := U.s.prodDef_4.res.core_arithmetic_le_of_prime_lem_46 (k • y) (U.val_fld_2370 i).1
    have h3 : norm_integral_eq_of_measurable_lem (k • z) * dist (U.s.prodDef_4.zmodZmodDef (k • y)) (U.s.prodDef_4.zmodZmodDef (U.val_fld_2370 i).1) ≤ ρ * U.θ :=
      mul_le_mul hnz (hd.trans h_step_hyp_52652) dist_nonneg hρ
    linarith [le_abs_self (tensorLiouvilleDef_126 (U.s.prodDef_4.zmodZmodDef (k • y)) (U.s.prodDef_4.zmodZmodDef (k • z)) -
      tensorLiouvilleDef_126 (U.s.prodDef_4.zmodZmodDef (U.val_fld_2370 i).1) (U.s.prodDef_4.zmodZmodDef (k • z)))]
  have hR' : ConvexMeasureExactNs (k • z') ((ρ.toNNReal : ℝ≥0) : ℝ) := by
    rw [Real.coe_toNNReal _ hρ]
    exact AnalyticZeroFree.Field.ConvexMeasureBasicNs2.galois_le_lem_8 h.toExt k h_step_hyp_24330
  have has_deriv_eq_lem_62 : dist (k • z) ((k • z).convex_measure_le_lem_8 ρ.toNNReal) ≤ o' :=
    calc dist (k • z) ((k • z).convex_measure_le_lem_8 ρ.toNNReal) ≤ dist (k • z) (k • z') := witt_subspace_le_lem_1156 _ _ _ hR'
      _ = dist z z' := _root_.dist_smul k z z'
      _ ≤ o' := h_step_hyp_56560
  have convexMeasureDef_712 : tensorLiouvilleDef_126 (U.s.prodDef_4.zmodZmodDef (U.val_fld_2370 i).1) (U.s.prodDef_4.zmodZmodDef (k • z)) ≤
      tensorLiouvilleDef_126 (U.s.prodDef_4.zmodZmodDef (U.val_fld_2370 i).1) (U.s.prodDef_4.zmodZmodDef ((k • z).convex_measure_le_lem_8 ρ.toNNReal)) + ρ * o' := by
    have h1 := convex_measure_le_lem_66 (U.s.prodDef_4.zmodZmodDef (U.val_fld_2370 i).1) (U.s.prodDef_4.zmodZmodDef (k • z))
      (U.s.prodDef_4.zmodZmodDef ((k • z).convex_measure_le_lem_8 ρ.toNNReal))
    rw [hnr] at h1
    have hd := U.s.prodDef_4.res.core_arithmetic_le_of_prime_lem_46 (k • z) ((k • z).convex_measure_le_lem_8 ρ.toNNReal)
    have h3 : norm_integral_eq_of_measurable_lem (U.val_fld_2370 i).1 * dist (U.s.prodDef_4.zmodZmodDef (k • z)) (U.s.prodDef_4.zmodZmodDef ((k • z).convex_measure_le_lem_8 ρ.toNNReal)) ≤
        ρ * o' := mul_le_mul (U.norm_le i).1 (hd.trans has_deriv_eq_lem_62) dist_nonneg hρ
    linarith
  have h_eq_hyp_8354 : (U.s.prodDef_4.zmodZmodDef (U.val_fld_2370 i).1).integrable_integral_eq_of_tendsto_lem = 0 := by
    rw [(U.s.prodDef_4.res.convex_measure_eq_lem_1674 _).1]
    exact ArtinGaloisNs1798.artin_galois_eq_zero_lem_110 U i
  have h_step_hyp_35310 : ConvexMeasureConeNs26 J ((k • z).convex_measure_le_lem_8 ρ.toNNReal) := artin_galois_prop_lem_1222 h_step_hyp_56120 _
  have polynomial_rings_prop_lem_186 : tensorLiouvilleDef_126 (U.s.prodDef_4.zmodZmodDef (U.val_fld_2370 i).1) (U.s.prodDef_4.zmodZmodDef ((k • z).convex_measure_le_lem_8 ρ.toNNReal)) ≤
      2 * ρ * U.e := by
    refine ArtinGaloisNs1798.convex_measure_le_lem_3170 hρ ?_ h_eq_hyp_8354 fun a => ?_
    · show ConvexMeasureExactNs (U.s.prodDef_4.res.primeDef_126 ((k • z).convex_measure_le_lem_8 ρ.toNNReal)) ρ
      rw [U.s.prodDef_4.res.convex_measure_lt_lem_308]
      have h1 := convex_measure_eq_lem_1712 ρ.toNNReal (U.s.prodDef_4.res.primeDef_126 (k • z))
      rwa [Real.coe_toNNReal _ hρ] at h1
    · show tensorLiouvilleDef_126 _ (FilteredRingGrading.propIndicator ((U.s.prodDef_4.res.primeDef_126 ((k • z).convex_measure_le_lem_8 ρ.toNNReal)).step a)).matrix_linear_eq_lem_3254 ≤ _
      rw [U.s.prodDef_4.res.convex_measure_eq_lem_2754]
      have h1 := ArtinGaloisNs1798.artin_galois_le_of_disjoint_lem_2 U i h_lt_hyp_1466.symm h_step_hyp_35310 a
      rwa [FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.convex_measure_eq_lem_1172, h_eq_hyp_8354, neg_zero, zero_mul, add_zero] at h1
  have hθ : 0 ≤ ρ * U.θ := mul_nonneg hρ U.val_fld_6056.le
  calc tensorLiouvilleDef_126 (U.s.prodDef_4.zmodZmodDef y) (U.s.prodDef_4.zmodZmodDef z) = tensorLiouvilleDef_126 (U.s.prodDef_4.zmodZmodDef (k • y)) (U.s.prodDef_4.zmodZmodDef (k • z)) :=
        (hip y z).symm
    _ ≤ 2 * ρ * U.e + ρ * U.θ + ρ * o' := by linarith
    _ ≤ γ + ρ * o' := by nlinarith

end ConvexMeasureNs30

end ArtinDedekindLSeries.ArtinGaloisNs748
