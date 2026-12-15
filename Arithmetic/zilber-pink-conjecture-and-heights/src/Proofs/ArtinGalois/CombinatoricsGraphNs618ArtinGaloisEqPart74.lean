module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart25
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumIntegralMemPart2
public import Proofs.ConvexMeasure.FieldSumIntegralMem
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEqPart8
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CutArtinGaloisEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
public import Proofs.ConvexMeasure.ConvexMeasureOneNsOneMeasurableIntegralEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part4

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.ArtinGaloisNs2682
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

namespace ArtinGaloisNs920

theorem artin_galois_eq_zero_lem_332 (ν : h.ConvexMeasureNs) (s : Finset (CoreArithmeticNs226 L)) (u : ∀ p : CoreArithmeticNs226 L, (h.A.res p.1.P).M.F) :
    polynomial_rings_prop_of_mvpoly_poly_lem_412 h ν s u ⊥ = 0 := by
  have hr : ∀ p : CoreArithmeticNs226 L, (h.res p).red (⊥ : h.W.M.Sub Unit) = ⊥ := fun p =>
    CoreArithmeticExtendNs4.convex_measure_le_lem_4276 (by
      rw [ConvexMeasureNs826.convex_measure_eq_lem_1920, (h.res p).convex_measure_eq_lem_6836, ConvexMeasureNs826.convex_measure_eq_zero_lem_754])
  simp [polynomial_rings_prop_of_mvpoly_poly_lem_412, h.sum_eq_zero_lem_260, Place.matrix_eq_lem_1346, hr, FilteredRingGrading.convex_measure_eq_zero_lem_478, Closed2.card_abs_eq_zero_lem_12 (ν.n _).pt.2]

theorem artin_galois_eq_zero_lem_858 (ν : h.ConvexMeasureNs) (s : Finset (CoreArithmeticNs226 L)) (u : ∀ p : CoreArithmeticNs226 L, (h.A.res p.1.P).M.F)
    (h_eq_hyp_8354 : ∀ p, (u p).integrable_integral_eq_of_tendsto_lem = 0) : polynomial_rings_prop_of_mvpoly_poly_lem_412 h ν s u ⊤ = 0 := by
  have hb : ∀ p : CoreArithmeticNs226 L, (h.norm_iff_lem p).T.convexMeasureDef_562 ((h.norm_iff_lem p).IsPolynomialRingsExistsPred102 ⊤) (ν.n p).pt.1 = 0 := fun p => by
    have h1 := Closed2.card_mem_lem_6 (ι := Unit) (ν.n p).pt.2
    have h2 := ν.convex_measure_eq_lem_7024 p
    simp only [Place.convex_measure_eq_lem_7024] at h2
    have deriv_coeff_nat_deg_le_lem_6 : CoreArithmeticNs170.Sub.pow Unit (h.norm_iff_lem p).T.o = (h.norm_iff_lem p).T.o := CoreArithmeticNs170.Sub.ext fun x => by
      rw [CoreArithmeticNs170.Sub.submodule_iff_lem_6]
      exact ⟨fun hx => hx (), fun hx _ => hx⟩
    rw [Place.core_arithmetic_eq_lem_14748]
    rw [deriv_coeff_nat_deg_le_lem_6] at h1
    simpa [h2] using h1
  simp [polynomial_rings_prop_of_mvpoly_poly_lem_412, h.artin_galois_eq_zero_lem_414, hb, (h.res _).witt_subspace_eq_lem_2762, FilteredRingGrading.abs_eq_zero_lem_96, FilteredRingGrading.convex_measure_eq_lem_1096, h_eq_hyp_8354]

theorem artin_galois_eq_lem_9078 (p : CoreArithmeticNs226 L) : mass_2 ((h.A.res p.1.P).M.Sub Unit) = 1 := by
  rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact (h.A.res p.1.P).mass

theorem artin_galois_eq_lem_9170 {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (hm : mass_2 𝔏 = 1) (x B : FilteredRingGrading 𝔏) :
    tensorLiouvilleDef_126 x B.matrix_linear_eq_lem_3254 = tensorLiouvilleDef_126 x B - x.integrable_integral_eq_of_tendsto_lem * B.integrable_integral_eq_of_tendsto_lem := by
  have h1 := FilteredRingGrading.convex_measure_eq_lem_3122 hm x B.matrix_linear_eq_lem_3254
  have h2 := FilteredRingGrading.convex_measure_eq_lem_3122 hm x B
  rw [FilteredRingGrading.convex_measure_eq_zero_lem_670 hm, FilteredRingGrading.convex_measure_eq_zero_lem_532 hm, mul_zero, sub_zero] at h1
  linarith

theorem artin_galois_eq_lem_9890 {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (hm : mass_2 𝔏 = 1) (x B : FilteredRingGrading 𝔏) :
    tensorLiouvilleDef_126 x.matrix_linear_eq_lem_3254 B.matrix_linear_eq_lem_3254 = tensorLiouvilleDef_126 x B.matrix_linear_eq_lem_3254 := by
  have h1 := FilteredRingGrading.convex_measure_eq_lem_3122 hm x B.matrix_linear_eq_lem_3254
  rw [FilteredRingGrading.convex_measure_eq_zero_lem_670 hm, FilteredRingGrading.convex_measure_eq_zero_lem_532 hm, mul_zero, sub_zero] at h1
  exact h1

theorem combinatorics_graph_eq_lem_6076 {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (hm : mass_2 𝔏 = 1) (x y : FilteredRingGrading 𝔏) :
    norm_integral_eq_of_measurable_lem (x ⊞₂ y).matrix_linear_eq_lem_3254 ^ 2 = tensorLiouvilleDef_126 x (x ⊞₂ y).matrix_linear_eq_lem_3254 + tensorLiouvilleDef_126 y (x ⊞₂ y).matrix_linear_eq_lem_3254 := by
  rw [artin_galois_eq_lem_9170 hm, artin_galois_eq_lem_9170 hm, FilteredRingGrading.convex_measure_eq_lem_4926 hm, ConvexMeasureOneNs.convex_measure_eq_lem_436, FilteredRingGrading.convex_measure_eq_lem_1062,
    convex_measure_eq_lem_500 x, convex_measure_eq_lem_500 y]
  ring

def matrix_linear_eq_of_mvpoly_poly_lem_4 (R : ℝ) : ℝ≥0 := Real.toNNReal (4 * R)⁻¹

theorem artin_galois_lt_lem_500 {R : ℝ} (hR : 0 < R) : (matrix_linear_eq_of_mvpoly_poly_lem_4 R : ℝ) = (4 * R)⁻¹ :=
  Real.coe_toNNReal _ (by positivity)

theorem artin_galois_lt_lem_96 {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] {B : FilteredRingGrading 𝔏} {R : ℝ} (hR : 0 < R) (hB : ConvexMeasureExactNs B (R + R)) :
    (matrix_linear_eq_of_mvpoly_poly_lem_4 R • B.matrix_linear_eq_lem_3254).step ((-(2 * R) - B.integrable_integral_eq_of_tendsto_lem) / (4 * R)) = ⊤ ∧
      ∀ a, (-(2 * R) - B.integrable_integral_eq_of_tendsto_lem) / (4 * R) + 1 < a → (matrix_linear_eq_of_mvpoly_poly_lem_4 R • B.matrix_linear_eq_lem_3254).step a = ⊥ := by
  unfold ConvexMeasureExactNs at hB
  obtain ⟨hB1, val_fld_2436⟩ := hB
  have coeff_ne_zero_of_val_lem : matrix_linear_eq_of_mvpoly_poly_lem_4 R ≠ 0 := by
    intro h0
    have h1 := artin_galois_lt_lem_500 hR
    rw [h0, NNReal.coe_zero] at h1
    have h2 : (0 : ℝ) < (4 * R)⁻¹ := by positivity
    linarith
  have core_arithmetic_exists_lem_630 : ∀ a, (matrix_linear_eq_of_mvpoly_poly_lem_4 R • B.matrix_linear_eq_lem_3254).step a = B.step (a * (4 * R) + B.integrable_integral_eq_of_tendsto_lem) := fun a => by
    rw [FilteredRingGrading.convex_measure_eq_lem_7182 coeff_ne_zero_of_val_lem, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.convex_measure_eq_zero_lem_412, artin_galois_lt_lem_500 hR, div_inv_eq_mul, sub_neg_eq_add]
  have h4 : (0 : ℝ) < 4 * R := by positivity
  refine ⟨?_, fun a ha => ?_⟩
  · rw [core_arithmetic_exists_lem_630]
    have he : (-(2 * R) - B.integrable_integral_eq_of_tendsto_lem) / (4 * R) * (4 * R) + B.integrable_integral_eq_of_tendsto_lem = -(R + R) := by
      rw [div_mul_cancel₀ _ h4.ne']; ring
    rw [he]; exact hB1
  · rw [core_arithmetic_exists_lem_630]
    apply val_fld_2436
    have hm := mul_lt_mul_of_pos_right ha h4
    rw [add_mul, div_mul_cancel₀ _ h4.ne'] at hm
    linarith

def IsArtinGaloisLtPred88 (y z : h.W.M.F) (R : ℝ) (p : CoreArithmeticNs226 L) : (h.A.res p.1.P).M.F :=
  matrix_linear_eq_of_mvpoly_poly_lem_4 R • (h.primeDef_126 p y ⊞₂ h.primeDef_126 p z).matrix_linear_eq_lem_3254

theorem artin_galois_eq_lem_6914 (p : CoreArithmeticNs226 L) (y z : h.W.M.F) {R : ℝ} (hR : 0 < R) :
    h.artinGaloisDef_154 p y z R = tensorLiouvilleDef_126 (h.primeDef_126 p y) (IsArtinGaloisLtPred88 h y z R p) + tensorLiouvilleDef_126 (h.primeDef_126 p z) (IsArtinGaloisLtPred88 h y z R p) -
      tensorLiouvilleDef_126 (h.primeDef_126 p (y ⊞₂ z)) (IsArtinGaloisLtPred88 h y z R p) := by
  have hm := artin_galois_eq_lem_9078 h p
  unfold ConvexMeasureReductionNs.artinGaloisDef_154 IsArtinGaloisLtPred88
  rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, artin_galois_lt_lem_500 hR, artin_galois_eq_lem_9890 hm, combinatorics_graph_eq_lem_6076 hm]
  rw [div_eq_mul_inv]; ring

end ArtinGaloisNs920

theorem expDef_50 : ∃ c : ℝ, ∀ artinGaloisDef_1328 ≥ c, h.IsLogLePred24 artinGaloisDef_1328 := by
  refine ⟨96, fun artinGaloisDef_1328 prop_fld_2202 => ?_⟩
  intro y z δ R hδ h_le_hyp_14022 polynomial_rings_eq_lem_7266 abelianHeightsDef_16 my witt_subspace_eq_lem_2366 ν s hs
  have hR : 0 < R := lt_of_lt_of_le hδ h_le_hyp_14022
  have h_eq_hyp_8354 : ∀ p, (ArtinGaloisNs920.IsArtinGaloisLtPred88 h y z R p).integrable_integral_eq_of_tendsto_lem = 0 := fun p => by
    unfold ArtinGaloisNs920.IsArtinGaloisLtPred88
    rw [FilteredRingGrading.integral_le_lem_12, FilteredRingGrading.convex_measure_eq_zero_lem_532 (ArtinGaloisNs920.artin_galois_eq_lem_9078 h p), mul_zero]
  have h_step_hyp_48574 : ConvexMeasureExactNs y R := by unfold ConvexMeasureExactNs; exact ⟨my.2.1, my.2.2⟩
  have IsPolynomialRingsIffPred36 : ConvexMeasureExactNs z R := by unfold ConvexMeasureExactNs; exact ⟨witt_subspace_eq_lem_2366.2.1, witt_subspace_eq_lem_2366.2.2⟩
  have h_step_hyp_39804 := fun p : CoreArithmeticNs226 L => ArtinGaloisNs920.artin_galois_lt_lem_96 hR
    (ConvexMeasureExactNs.box ((ConvexMeasureReductionNs.convex_measure_prop_lem_1016 h p (y := y) (δ := δ) (R := R)).1 h_step_hyp_48574)
      ((ConvexMeasureReductionNs.convex_measure_prop_lem_1016 h p (y := z) (δ := δ) (R := R)).1 IsPolynomialRingsIffPred36))
  have hsup : ∀ S ∈ {S | h.W.ConvexMeasureNs104 S}, ∀ S' ∈ {S | h.W.ConvexMeasureNs104 S},
      polynomial_rings_prop_of_mvpoly_poly_lem_412 h ν s (ArtinGaloisNs920.IsArtinGaloisLtPred88 h y z R) S + polynomial_rings_prop_of_mvpoly_poly_lem_412 h ν s (ArtinGaloisNs920.IsArtinGaloisLtPred88 h y z R) S' - 4 ≤
        polynomial_rings_prop_of_mvpoly_poly_lem_412 h ν s (ArtinGaloisNs920.IsArtinGaloisLtPred88 h y z R) (S ⊔ S') + polynomial_rings_prop_of_mvpoly_poly_lem_412 h ν s (ArtinGaloisNs920.IsArtinGaloisLtPred88 h y z R) (S ⊓ S') :=
    fun S hS S' hS' => artin_galois_le_lem_298 h ν s (ArtinGaloisNs920.IsArtinGaloisLtPred88 h y z R) hs
      (fun p => (-(2 * R) - (h.primeDef_126 p y ⊞₂ h.primeDef_126 p z).integrable_integral_eq_of_tendsto_lem) / (4 * R)) (fun p => (h_step_hyp_39804 p).1)
      (fun p a ha => (h_step_hyp_39804 p).2 a ha) h_eq_hyp_8354 hS hS'
  have h_le_hyp_4790 := AnalyticZeroFree.Field.integral_prop_lem (polynomial_rings_prop_of_mvpoly_poly_lem_412 h ν s (ArtinGaloisNs920.IsArtinGaloisLtPred88 h y z R)) {S | h.W.ConvexMeasureNs104 S}
    (fun a ha b hb => CoreArithmeticNs170.ConvexMeasureNs104.sup ha hb) (fun a ha b hb => CoreArithmeticNs170.ConvexMeasureNs104.inf ha hb)
    (ArtinGaloisNs920.artin_galois_eq_zero_lem_332 h ν s _) (ArtinGaloisNs920.artin_galois_eq_zero_lem_858 h ν s _ h_eq_hyp_8354) (by norm_num : (0 : ℝ) ≤ 4)
    hsup (fun a => polynomial_rings_eq_lem_7266.2 a) (fun a => abelianHeightsDef_16.2 a) hδ h_le_hyp_14022 my witt_subspace_eq_lem_2366
  rw [sum_integral_mem_lem_6 h ν s _ h_eq_hyp_8354 polynomial_rings_eq_lem_7266, sum_integral_mem_lem_6 h ν s _ h_eq_hyp_8354 abelianHeightsDef_16,
    sum_integral_mem_lem_6 h ν s _ h_eq_hyp_8354 (h.abs_le_lem_2318 polynomial_rings_eq_lem_7266 abelianHeightsDef_16)] at h_le_hyp_4790
  have hsum : ∑ p ∈ s, h.galoisLogCardDef p * h.artinGaloisDef_154 p y z R =
      ∑ p ∈ s, h.galoisLogCardDef p * tensorLiouvilleDef_126 (h.primeDef_126 p y) (ArtinGaloisNs920.IsArtinGaloisLtPred88 h y z R p) +
        ∑ p ∈ s, h.galoisLogCardDef p * tensorLiouvilleDef_126 (h.primeDef_126 p z) (ArtinGaloisNs920.IsArtinGaloisLtPred88 h y z R p) -
        ∑ p ∈ s, h.galoisLogCardDef p * tensorLiouvilleDef_126 (h.primeDef_126 p (y ⊞₂ z)) (ArtinGaloisNs920.IsArtinGaloisLtPred88 h y z R p) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ArtinGaloisNs920.artin_galois_eq_lem_6914 h p y z hR]; ring
  have hl : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg hR.le (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
  have key : 96 * (R * Real.log (2 * R / δ)) ≤ artinGaloisDef_1328 * (R * Real.log (2 * R / δ)) :=
    mul_le_mul_of_nonneg_right prop_fld_2202 hl
  rw [hsum]
  nlinarith

end AnalyticZeroFree.Field.ArtinGaloisNs2682
