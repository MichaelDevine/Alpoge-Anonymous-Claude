module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure624
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart57

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureNs674
universe u

variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {I : Finset N} {x : ConvexMeasureNs406 N}

private theorem log_le_lem_810 (I : Finset N) (Y : ConvexMeasureNs106 N) : 0 ≤ artinGaloisDef_934 I Y := by
  unfold artinGaloisDef_934
  refine Finset.expect_nonneg fun _ _ => neg_nonneg.2 (Real.log_nonpos (by positivity) ?_)
  exact_mod_cast Finset.dens_le_one

private theorem convex_measure_le_lem_1726 (I : Finset N) (x : ConvexMeasureNs406 N) :
    0 ≤ ConvexMeasureNs406.integralDef_18 I x x :=
  intervalIntegral.integral_nonneg (log_le_lem_810 I _) fun _ _ => mul_self_nonneg _

omit [DecidableEq N] in
private theorem tendsto_eq_lem_276 (h : x.ConvexMeasureNs1992 I) : ConvexMeasureNs406.CombinatoricsGraphNs962 I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun st => sup_le_sup_right (h.mono st) _)
    fun core_arithmetic_eq_lem_17954 => sup_le_sup_right (h.mono core_arithmetic_eq_lem_17954) _⟩

theorem abs_eq_zero_lem_88 {K : Type} [Field K] {M : ConvexMeasureNs826.{u} K} {Q : ConvexMeasureNs406 N → Prop}
    {F : ConvexMeasureNs406 N → M.F}
    (h : ConvexMeasureNs454 Q F) (hx : Q x) (hI : x.ConvexMeasureNs1992 I) : (F x).integrable_integral_eq_of_tendsto_lem = 0 := by
  set p := √(ConvexMeasureNs406.integralDef_18 I x x)
  have hp : p ^ 2 = ConvexMeasureNs406.integralDef_18 I x x := Real.sq_sqrt (convex_measure_le_lem_1726 I x)
  have hc := h I x x hx hx (tendsto_eq_lem_276 hI) p p 0 hp (by rw [← sq, hp]) (by simpa using hp)
  have h_step_hyp_28838 : (F x).schemes_curves_eq_lem_2 = (gaussianReal 0 1).map (p * ·) := by
    refine FilteredRingGrading.convex_measure_eq_lem_4284 _ fun a => ?_
    have e := hc a a
    rw [inf_idem] at e
    have hs : {z : ℝ × ℝ | a ≤ p * z.1 ∧ a ≤ p * z.1 + 0 * z.2} =
        ((p * ·) ⁻¹' Set.Ici a) ×ˢ Set.univ := by
      ext; simp
    rw [ConvexMeasureNs826.convex_measure_eq_lem_1920, e, IsAbsLePred114, hs, measureReal_prod_prod,
      map_measureReal_apply (measurable_const_mul p) measurableSet_Ici]
    simp
  rw [FilteredRingGrading.integrable_integral_eq_of_tendsto_lem, h_step_hyp_28838, gaussianReal_map_const_mul, integral_id_gaussianReal, mul_zero]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureNs674
