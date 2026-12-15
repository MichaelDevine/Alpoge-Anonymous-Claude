module
public import Proofs.CoreArithmetic.MatrixLinearNs760ZmodZmod90
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleDensityCont16Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart80
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableIntegralLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart51
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2

@[expose] public section

open Polynomial Filter MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.MatrixLinearNs760
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs2026 PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (f g : (ZMod p)[X]) (hfg : IsCoprime f g)
  (hδ : 1 ≤ natDegDef_16 f g)

theorem convex_measure_eq_lem_5160 (ξ : CurveReduction p M) (a : ℝ) :
    (coprimeDef_4 f g hfg hδ ξ).step a = coprimeDef f g hfg hδ (ξ.step a) := by
  simp [coprimeDef_4]

theorem convex_measure_eq_lem_3008 (ξ : CurveReduction p M) (s : OnePoint (AlgClosureLoc6 p)) :
    (coprimeDef_4 f g hfg hδ ξ).convex_measure_eq_lem_120 s = ξ.convex_measure_eq_lem_120 (zmodZmodDef_8 f g s) := by
  ext a
  simp only [ConvexMeasureNs1422.convex_measure_eq_lem_120, convex_measure_eq_lem_5160]
  rfl

theorem convex_measure_le_lem_2780 (ξ : CurveReduction p M) :
    (coprimeDef_4 f g hfg hδ ξ).PolynomialRingsNs64 ≤ (natDegDef_16 f g : ℝ≥0∞) * ξ.PolynomialRingsNs64 := by
  simp only [ConvexMeasureNs1422.PolynomialRingsNs64, convex_measure_eq_lem_5160]
  rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  exact lintegral_mono fun a => core_arithmetic_le_of_coprime_lem_8 f g hfg hδ _

theorem convex_measure_le_lem_258 {ξ : CurveReduction p M} (hξ : ξ.ConvexMeasureNs310) : (coprimeDef_4 f g hfg hδ ξ).ConvexMeasureNs310 :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hξ) (convex_measure_le_lem_2780 f g hfg hδ ξ)

theorem convex_measure_le_lem_3778 {ξ : CurveReduction p M} (hξ : ξ.ConvexMeasureNs310) : (coprimeDef_4 f g hfg hδ ξ).matrix_linear_le_lem_12 ≤ natDegDef_16 f g * ξ.matrix_linear_le_lem_12 := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hξ)
    (convex_measure_le_lem_2780 f g hfg hδ ξ)
  simpa [ConvexMeasureNs1422.matrix_linear_le_lem_12, ENNReal.toReal_mul] using h

theorem convex_measure_le_lem_468 {ξ : CurveReduction p M} (hξ : ξ.ConvexMeasureNs310) (s : OnePoint (AlgClosureLoc6 p)) (z : M.F) :
    (IsZmodExistsPred14 f g s : ℝ) * ConvexMeasureNs1422.convex_measure_le_lem_46 (zmodZmodDef_8 f g s) z ξ ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 s ((IsZmodExistsPred14 f g s : ℝ≥0) • z) (coprimeDef_4 f g hfg hδ ξ) := by
  have hl := ConvexMeasureNs166.integrable_abs_le_lem_4 ξ (zmodZmodDef_8 f g s) z
  have hr := ConvexMeasureNs166.integrable_abs_le_lem_4 (coprimeDef_4 f g hfg hδ ξ) s ((IsZmodExistsPred14 f g s : ℝ≥0) • z)
  have key : ∀ a, FilteredRingGrading.IsIntegrableIntegralLePred (fun S => (IsZmodExistsPred14 f g s : ℝ) * ConvexMeasureNs1758.convex_measure_le_lem_46 (zmodZmodDef_8 f g s) z S) ξ a =
      (IsZmodExistsPred14 f g s : ℝ) * FilteredRingGrading.IsIntegrableIntegralLePred (ConvexMeasureNs1758.convex_measure_le_lem_46 (zmodZmodDef_8 f g s) z) ξ a := by
    intro a
    simp only [FilteredRingGrading.IsIntegrableIntegralLePred]
    split_ifs <;> ring
  have hl' : Integrable (FilteredRingGrading.IsIntegrableIntegralLePred (fun S => (IsZmodExistsPred14 f g s : ℝ) * ConvexMeasureNs1758.convex_measure_le_lem_46 (zmodZmodDef_8 f g s) z S) ξ) :=
    (hl.const_mul (IsZmodExistsPred14 f g s : ℝ)).congr (ae_of_all _ fun a => (key a).symm)
  have htop : (IsZmodExistsPred14 f g s : ℝ) * ConvexMeasureNs1758.convex_measure_le_lem_46 (zmodZmodDef_8 f g s) z (⊤ : ConvexMeasureNs1758 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) M) =
      ConvexMeasureNs1758.convex_measure_le_lem_46 s ((IsZmodExistsPred14 f g s : ℝ≥0) • z) (⊤ : ConvexMeasureNs1758 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) M) := by
    rw [ConvexMeasureNs166.convex_measure_eq_zero_lem_480, ConvexMeasureNs166.convex_measure_eq_zero_lem_480, FilteredRingGrading.integral_le_lem_12]
    simp
  unfold ConvexMeasureNs1422.convex_measure_le_lem_46
  rw [← FilteredRingGrading.measurable_integral_iff_lem, FilteredRingGrading.integral_eq_zero_of_integrable_lem hl', FilteredRingGrading.integral_eq_zero_of_integrable_lem hr]
  refine integral_mono hl' hr fun a => ?_
  have h1 := core_arithmetic_le_of_coprime_lem_2 f g hfg hδ (ξ.step a) s z
  simp only [FilteredRingGrading.IsIntegrableIntegralLePred, convex_measure_eq_lem_5160]
  split_ifs <;> linarith

include hfg hδ in
theorem coprime_ne_zero_lem_6 (t : OnePoint (AlgClosureLoc6 p)) : convexMeasureDef_430 t (zmodZmodDef_90 f) (zmodZmodDef_90 g) ≠ 0 := by
  intro h0
  have hc : IsCoprime (zmodZmodDef_90 f) (zmodZmodDef_90 g) := hfg.map (Polynomial.mapRingHom (algebraMap (ZMod p) (AlgClosureLoc6 p)))
  have hF : (zmodZmodDef_90 f).natDegree = f.natDegree := natDegree_map _
  have hG : (zmodZmodDef_90 g).natDegree = g.natDegree := natDegree_map _
  have IsPolyCoeffNatDegLePred6 : (zmodZmodDef_90 f).natDegree = 0 ∧ (zmodZmodDef_90 g).natDegree = 0 := by
    induction t using OnePoint.rec with
    | infty =>
      have h_deriv_hyp_28 : zmodZmodDef_90 f = 0 := h0
      rw [h_deriv_hyp_28] at hc ⊢
      exact ⟨natDegree_zero, natDegree_eq_zero_of_isUnit (isCoprime_zero_left.1 hc)⟩
    | coe w =>
      have h_deriv_hyp_28 : zmodZmodDef_90 g - C w * zmodZmodDef_90 f = 0 := h0
      have h_le_hyp_14450 : zmodZmodDef_90 g = C w * zmodZmodDef_90 f := sub_eq_zero.1 h_deriv_hyp_28
      have hu : IsUnit (zmodZmodDef_90 f) := hc.isUnit_of_dvd' (dvd_refl _) ⟨C w, by rw [h_le_hyp_14450, mul_comm]⟩
      have core_arithmetic_eq_zero_lem_46 := natDegree_eq_zero_of_isUnit hu
      refine ⟨core_arithmetic_eq_zero_lem_46, ?_⟩
      rw [h_le_hyp_14450]
      exact Nat.le_zero.1 (core_arithmetic_eq_zero_lem_46 ▸ natDegree_C_mul_le w _)
  have : natDegDef_16 f g = 0 := by
    unfold natDegDef_16
    rw [← hF, ← hG, IsPolyCoeffNatDegLePred6.1, IsPolyCoeffNatDegLePred6.2]
    rfl
  omega

include hfg hδ in
theorem convex_measure_eq_lem_6940 (t : OnePoint (AlgClosureLoc6 p)) : (zmodZmodDef_8 f g ⁻¹' {t}).Finite := by
  have hq := coprime_ne_zero_lem_6 f g hfg hδ t
  refine (((Polynomial.finite_setOf_isRoot hq).image ((↑) : AlgClosureLoc6 p → OnePoint (AlgClosureLoc6 p))).insert
    OnePoint.infty).subset ?_
  intro s hs
  induction s using OnePoint.rec with
  | infty => exact Set.mem_insert _ _
  | coe v =>
    refine Set.mem_insert_of_mem _ ⟨v, ?_, rfl⟩
    have hs' : artin_galois_eq_lem_56 ((zmodZmodDef_90 f).eval v) ((zmodZmodDef_90 g).eval v) = t := hs
    show (convexMeasureDef_430 t (zmodZmodDef_90 f) (zmodZmodDef_90 g)).IsRoot v
    induction t using OnePoint.rec with
    | infty =>
      unfold artin_galois_eq_lem_56 at hs'
      split_ifs at hs' with h
      · exact h
      · exact absurd hs' (OnePoint.coe_ne_infty _)
    | coe w =>
      unfold artin_galois_eq_lem_56 at hs'
      split_ifs at hs' with h
      · exact absurd hs' (OnePoint.infty_ne_coe _)
      · have hw : (zmodZmodDef_90 g).eval v / (zmodZmodDef_90 f).eval v = w := OnePoint.coe_injective hs'
        show (zmodZmodDef_90 g - C w * zmodZmodDef_90 f).eval v = 0
        rw [eval_sub, eval_mul, eval_C, ← hw, div_mul_cancel₀ _ h, sub_self]

include hfg hδ in
theorem tendsto_eq_lem_316 : Tendsto (zmodZmodDef_8 f g) cofinite cofinite :=
  Tendsto.cofinite_of_finite_preimage_singleton fun t => convex_measure_eq_lem_6940 f g hfg hδ t

theorem convex_measure_eq_lem_5338 (ξ : CurveReduction p M) (u : M.F) :
    tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) (coprimeDef_4 f g hfg hδ ξ) = tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) ξ := by
  haveI : Infinite (OnePoint (AlgClosureLoc6 p)) := Infinite.of_injective _ OnePoint.coe_injective
  have h1 := ConvexMeasureNs1422.tendsto_eq_lem_522 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) u) (coprimeDef_4 f g hfg hδ ξ)
  have h2 := (ConvexMeasureNs1422.tendsto_eq_lem_522 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) u) ξ).comp (tendsto_eq_lem_316 f g hfg hδ)
  simp only [convex_measure_eq_lem_3008, ConvexMeasureNs1422.convex_measure_eq_lem_5472, Function.comp_def] at h1 h2
  exact tendsto_nhds_unique h1 h2

theorem convex_measure_eq_lem_1148 (ξ : CurveReduction p M) : norm_integral_eq_of_measurable_lem (coprimeDef_4 f g hfg hδ ξ) = norm_integral_eq_of_measurable_lem ξ := by
  unfold coprimeDef_4
  exact (FilteredRingGrading.convex_measure_le_lem_168 _ _ _ ξ ξ).2

end ArtinDedekindLSeries.MatrixLinearNs760
