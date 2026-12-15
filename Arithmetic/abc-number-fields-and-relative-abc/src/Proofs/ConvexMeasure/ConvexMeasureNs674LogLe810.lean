module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure624
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart26

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureNs674
universe u

variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {I : Finset N} {x : ConvexMeasureNs406 N}

private theorem log_le_lem_810 (I : Finset N) (Y : ConvexMeasureNs106 N) : 0 ≤ artinGaloisDef_934 I Y :=
  Finset.expect_nonneg fun _ _ => neg_nonneg.2 (Real.log_nonpos (by positivity) (by exact_mod_cast Finset.dens_le_one))

private theorem convex_measure_le_lem_1726 (I : Finset N) (x : ConvexMeasureNs406 N) : 0 ≤ ConvexMeasureNs406.integralDef_18 I x x :=
  intervalIntegral.integral_nonneg (log_le_lem_810 _ _) fun _ _ => mul_self_nonneg _

omit [DecidableEq N] in
private theorem tendsto_eq_lem_276 (h : x.ConvexMeasureNs1992 I) : ConvexMeasureNs406.CombinatoricsGraphNs962 I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun e => sup_le_sup_right (h.mono e) _) fun e => sup_le_sup_right (h.mono e) _⟩

theorem abs_eq_zero_lem_88 {K : Type} [Field K] {M : ConvexMeasureNs826.{u} K} {Q : ConvexMeasureNs406 N → Prop} {F : ConvexMeasureNs406 N → M.F}
    (h : ConvexMeasureNs454 Q F) (hx : Q x) (hI : x.ConvexMeasureNs1992 I) : (F x).integrable_integral_eq_of_tendsto_lem = 0 := by
  set p := √(ConvexMeasureNs406.integralDef_18 I x x)
  have sq : p ^ 2 = ConvexMeasureNs406.integralDef_18 I x x := Real.sq_sqrt (convex_measure_le_lem_1726 I x)
  have law : (F x).schemes_curves_eq_lem_2 = (gaussianReal 0 1).map fun z => p * z := FilteredRingGrading.convex_measure_eq_lem_4284 _ fun a => by
    have corner := h I x x hx hx (tendsto_eq_lem_276 hI) p p 0 sq (by rw [← sq, pow_two]) (by simp [sq]) a a
    have convexMeasureDef_116 : {z : ℝ × ℝ | a ≤ p * z.1 ∧ a ≤ p * z.1 + 0 * z.2} = {z | a ≤ p * z} ×ˢ Set.univ := by
      ext
      simp
    rw [inf_idem, IsAbsLePred114, convexMeasureDef_116, measureReal_prod_prod, probReal_univ, mul_one] at corner
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, ConvexMeasureNs826.convex_measure_eq_lem_1920, corner]
    rfl
  rw [FilteredRingGrading.integrable_integral_eq_of_tendsto_lem, law, integral_map (by fun_prop) (by fun_prop), integral_const_mul, integral_id_gaussianReal, mul_zero]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureNs674
