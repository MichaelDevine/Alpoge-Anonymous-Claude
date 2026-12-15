import Proofs.MatrixLinear.ConvexMeasureNs886MatrixLinearEq

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

namespace ConvexMeasureNs886

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {n d : ℕ} {U : MatrixLinearNs626 X n} {π : X' → X}

theorem sum_mem_lem_802 (hπ : U.AbelianHeightsNs8 π d) {f : X' → ℂ} (hf : (U.pull π).ComplexAnalyticNs154 f) :
    U.ComplexAnalyticNs154 fun x => ∑ᶠ z ∈ π ⁻¹' {x}, f z := by
  intro O σ hσ ξ hξ
  have hx := (hσ.2.2 ξ hξ).1
  obtain ⟨W, τ, hW, hτ, -⟩ := polynomial_rings_exists_lem_234 hπ.1 hx
  have : Fintype (π ⁻¹' {σ ξ}) := (finite_of_encard_eq_coe (hπ.2 _ hx)).fintype
  have h_eq_hyp_4800 : IsOpen (O ∩ σ ⁻¹' W) := hσ.2.1.isOpen_inter_preimage hσ.1 hτ.isOpen
  have h_exists_hyp_148 : ∀ z, (U.pull π).IsDiffOnDiffMemPred (O ∩ σ ⁻¹' W) (τ z ∘ σ) := fun z =>
    ⟨h_eq_hyp_4800, (hτ.continuousOn z).comp (hσ.2.1.mono inter_subset_left) fun ζ hζ => hζ.2, fun ζ hζ => by
      have e : π (τ z (σ ζ)) = σ ζ := hτ.polynomial_rings_eq_lem_16 z hζ.2
      exact ⟨show π (τ z (σ ζ)) ∈ U.Ω from e.symm ▸ (hσ.2.2 ζ hζ.1).1,
        show U.p (π (τ z (σ ζ))) = ζ from e.symm ▸ (hσ.2.2 ζ hζ.1).2⟩⟩
  have hd : DifferentiableOn ℂ (fun ζ => ∑ z, f (τ z (σ ζ))) (O ∩ σ ⁻¹' W) :=
    DifferentiableOn.fun_sum fun z _ => hf _ _ (h_exists_hyp_148 z)
  have hd' : DifferentiableOn ℂ ((fun x => ∑ᶠ z ∈ π ⁻¹' {x}, f z) ∘ σ) (O ∩ σ ⁻¹' W) :=
    hd.congr fun ζ hζ => sum_mem_lem_1240 (hτ.bijOn _ hζ.2) f
  exact (hd'.differentiableAt (h_eq_hyp_4800.mem_nhds ⟨hξ, hW⟩)).differentiableWithinAt

omit [TopologicalSpace X] [TopologicalSpace X'] in
theorem disjoint_mem_of_sum_lem (g : X' → ℝ≥0∞) : (U.pull π).mass_2 g = U.mass_2 fun x => ∑' z : π ⁻¹' {x}, g z := by
  refine lintegral_congr fun ξ => ?_
  rw [show (U.pull π).abs_le_lem_6 ξ = ⋃ x ∈ U.abs_le_lem_6 ξ, π ⁻¹' {x} from
    (biUnion_preimage_singleton π (U.abs_le_lem_6 ξ)).symm]
  exact ENNReal.tsum_biUnion' (pairwiseDisjoint_fiber π _)

theorem convex_measure_prop_lem_198 (hπ : U.AbelianHeightsNs8 π d) {X'' : Type} [TopologicalSpace X''] {ϖ : X'' → X'} {e : ℕ}
    (hϖ : (U.pull π).AbelianHeightsNs8 ϖ e) : U.AbelianHeightsNs8 (π ∘ ϖ) (e * d) := by
  have hf : ∀ x ∈ U.Ω, (π ⁻¹' {x}).Finite := fun x hx => finite_of_encard_eq_coe (hπ.2 x hx)
  refine ⟨mvpoly_poly_abs_ne_zero_lem_4 hπ.1 hf hϖ.1, fun x hx => ?_⟩
  rw [preimage_comp, ncard_eq_lem_18 (hf x hx) (d := e) fun z hz => hϖ.2 z (show π z ∈ U.Ω from hz.symm ▸ hx),
    hπ.2 x hx, Nat.cast_mul]

end ConvexMeasureNs886

theorem convex_measure_eq_lem_776 : IsCoreArithmeticEqPred288 := by
  intro sh n X X' _ _ U π d hU hπ
  exact ⟨ConvexMeasureNs886.matrix_linear_eq_lem_2582 hU hπ, ConvexMeasureNs886.matrix_linear_eq_lem_4196 sh hU hπ, fun _ => ConvexMeasureNs886.matrix_linear_eq_lem_9738 hπ,
    fun _ => ConvexMeasureNs886.matrix_linear_eq_lem_3528 hπ, fun _ => ConvexMeasureNs886.matrix_linear_eq_lem_9560 hπ,
    fun _ => ConvexMeasureNs886.submodule_abs_lt_lem hπ, fun _ => ConvexMeasureNs886.sum_mem_lem_802 hπ, ConvexMeasureNs886.disjoint_mem_of_sum_lem,
    fun _ _ hd => ConvexMeasureNs886.matrix_linear_prop_lem_2124 hπ hd, fun _ _ _ _ => ConvexMeasureNs886.convex_measure_prop_lem_198 hπ⟩

end Arithmetic2.MilnorWood.MatrixLinearNs116
