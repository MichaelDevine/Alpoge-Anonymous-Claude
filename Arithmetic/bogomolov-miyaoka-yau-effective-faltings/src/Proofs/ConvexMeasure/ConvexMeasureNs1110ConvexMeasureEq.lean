import Proofs.PolynomialRings.PolynomialRingsNs84CompactMvpolyPoly

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116.ConvexMeasureNs1110
open Hyperbolic (Space2 matrixNormSumDef)

open PolynomialRingsNs84

variable {X : Type} [TopologicalSpace X] {C : MatrixLinearNs626 X 1} {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ}
  {σ : Fin k → ℂ → X} {r ρ : ℝ}

omit [TopologicalSpace X] in
theorem convex_measure_eq_of_sum_integral_lem (C : MatrixLinearNs626 X 1) (g : X → ℝ≥0∞) :
    C.mass_2 g = ∫⁻ z : ℂ, ∑' x : C.abs_le_lem_6 (fun _ => z), g x := by
  have h := (volume_preserving_funUnique (Fin 1) ℂ).symm _
  exact (h.lintegral_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℂ).symm.measurableEmbedding _).symm

theorem convex_measure_lt_of_cont_sum_lem (sh : IsMvpolyPolyDerivNeZeroPred) (hC : C.IsMvpolyPolyAbsNeZeroPred2) (hρ : 0 < ρ) {g : X → ℝ≥0}
    (hg : ContinuousOn g C.Ω) : ∫⁻ z in (IsMvpolyPolyNormExistsPred8 C.Δ ρ)ᶜ, ∑' x : C.abs_le_lem_6 (fun _ => z), (g x : ℝ≥0∞) < ⊤ := by
  obtain ⟨c, hc⟩ := abs_exists_of_mvpoly_poly_lem sh hC (mvpoly_poly_compact_ne_zero_lem C.Δ ρ)
    (fun z hz => mvpoly_poly_ne_zero_lem_204 hρ hz) (NNReal.continuous_coe.comp_continuousOn hg)
  refine lt_of_le_of_lt (setLIntegral_mono' (g := fun _ => (C.deg_ne_lem : ℝ≥0∞) * ENNReal.ofReal c)
    (mvpoly_poly_norm_eq_zero_lem C.Δ ρ).measurableSet.compl fun z hz => ?_) ?_
  · obtain ⟨t, ht, τ, -, -, hτ⟩ := mvpoly_poly_ne_zero_lem_212 sh hC (mvpoly_poly_ne_zero_lem_204 hρ hz)
    have hb := hτ _ (mem_ball_self ht)
    rw [mvpoly_poly_sum_eq_zero_lem hb fun x => (g x : ℝ≥0∞)]
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal c) fun i _ => ?_).trans (by simp)
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hc z hz _ (hb.mapsTo (mem_univ i))))
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top)
      (mvpoly_poly_compact_ne_zero_lem C.Δ ρ).measure_lt_top

theorem convex_measure_prop_of_sum_lem_62 (h : C.IsConvexMeasurePropPred2 β e σ r) (hρ : 0 < ρ) (hρr : ρ ≤ r) (g : X → ℝ≥0∞) (z : ℂ) :
    (IsMvpolyPolyNormExistsPred8 C.Δ ρ).indicator (fun z => ∑' x : C.abs_le_lem_6 (fun _ => z), g x) z =
      ∑ i, ∑' s : ↥(IsNormAbsNeZeroPred2 (e i) ρ ∩ convexMeasureDef_864 (β i) (e i) ⁻¹' {z}), g (σ i s) := by
  by_cases hz : z ∈ IsMvpolyPolyNormExistsPred8 C.Δ ρ
  · have hb := abs_mem_lem_170 h hρ hρr hz
    rw [indicator_of_mem hz, ← (hb.equiv _).tsum_eq fun x => g x,
      ← tsum_fintype (L := SummationFilter.unconditional _), ← ENNReal.tsum_sigma]
    exact (Equiv.subtypeProdEquivSigmaSubtype fun i s => s ∈ IsNormAbsNeZeroPred2 (e i) ρ ∩ convexMeasureDef_864 (β i) (e i) ⁻¹' {z}).tsum_eq
      fun w => g (σ w.1 w.2)
  · rw [indicator_of_notMem hz]
    refine (Finset.sum_eq_zero fun i _ => ENNReal.tsum_eq_zero.2 fun s => absurd ?_ hz).symm
    rw [← mem_singleton_iff.1 (mem_preimage.1 s.2.2)]
    exact (convex_measure_iff_lem_292 h hρ hρr i (diff_ne_zero_lem_2 _ hρr s.2.1)).2 s.2.1

end Arithmetic2.MilnorWood.MatrixLinearNs116.ConvexMeasureNs1110
