import Proofs.Measure.MeasureSubmoduleComplex

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs2809

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {n d : ℕ} {U : aux_sym_2191 X n} {π : X' → X}

theorem sum_mem_of_complex_lem_5 (hπ : U.AuxNs151 π d) {f : X' → ℂ} (hf : (U.pull π).aux_sym_8435 f) :
    U.aux_sym_8435 fun x => ∑ᶠ z ∈ π ⁻¹' {x}, f z := by
  intro O σ hσ ξ hξ
  have hx := (hσ.2.2 ξ hξ).1
  obtain ⟨W, τ, hW, hτ, -⟩ := aux_eq_lem_4354 hπ.1 hx
  have : Fintype (π ⁻¹' {σ ξ}) := (finite_of_encard_eq_coe (hπ.2 _ hx)).fintype
  have h_step_27837 : IsOpen (O ∩ σ ⁻¹' W) := hσ.2.1.isOpen_inter_preimage hσ.1 hτ.isOpen
  have h_step_16355 : ∀ z, (U.pull π).auxDef_2664 (O ∩ σ ⁻¹' W) (τ z ∘ σ) := fun z =>
    ⟨h_step_27837, (hτ.continuousOn z).comp (hσ.2.1.mono inter_subset_left) fun ζ hζ => hζ.2, fun ζ hζ => by
      have e : π (τ z (σ ζ)) = σ ζ := hτ.aux_eq_lem_23 z hζ.2
      exact ⟨show π (τ z (σ ζ)) ∈ U.Ω from e.symm ▸ (hσ.2.2 ζ hζ.1).1,
        show U.p (π (τ z (σ ζ))) = ζ from e.symm ▸ (hσ.2.2 ζ hζ.1).2⟩⟩
  have hd : DifferentiableOn ℂ (fun ζ => ∑ z, f (τ z (σ ζ))) (O ∩ σ ⁻¹' W) :=
    DifferentiableOn.fun_sum fun z _ => hf _ _ (h_step_16355 z)
  have hd' : DifferentiableOn ℂ ((fun x => ∑ᶠ z ∈ π ⁻¹' {x}, f z) ∘ σ) (O ∩ σ ⁻¹' W) :=
    hd.congr fun ζ hζ => sum_eq_lem_547 (hτ.bijOn _ hζ.2) f
  exact (hd'.differentiableAt (h_step_27837.mem_nhds ⟨hξ, hW⟩)).differentiableWithinAt

omit [TopologicalSpace X] [TopologicalSpace X'] in
theorem sum_eq_of_ennreal_nnreal_lem_2 (g : X' → ℝ≥0∞) : (U.pull π).aux_sym_127 g = U.aux_sym_127 fun x => ∑' z : π ⁻¹' {x}, g z := by
  refine lintegral_congr fun ξ => ?_
  rw [show (U.pull π).aux_sym_124 ξ = ⋃ x ∈ U.aux_sym_124 ξ, π ⁻¹' {x} from
    (biUnion_preimage_singleton π (U.aux_sym_124 ξ)).symm]
  exact ENNReal.tsum_biUnion' (pairwiseDisjoint_fiber π _)

theorem aux_lem_3747 (hπ : U.AuxNs151 π d) {X'' : Type} [TopologicalSpace X''] {ϖ : X'' → X'} {e : ℕ}
    (hϖ : (U.pull π).AuxNs151 ϖ e) : U.AuxNs151 (π ∘ ϖ) (e * d) := by
  have hf : ∀ x ∈ U.Ω, (π ⁻¹' {x}).Finite := fun x hx => finite_of_encard_eq_coe (hπ.2 x hx)
  refine ⟨aux_lem_3957 hπ.1 hf hϖ.1, fun x hx => ?_⟩
  rw [preimage_comp, aux_eq_lem_6831 (hf x hx) (d := e) fun z hz => hϖ.2 z (show π z ∈ U.Ω from hz.symm ▸ hx),
    hπ.2 x hx, Nat.cast_mul]

end AuxNs2809

theorem aux_lem_3300 : auxDef_1538 := by
  intro sh n X X' _ _ U π d hU hπ
  exact ⟨AuxNs2809.aux_lem_6203 hU hπ, AuxNs2809.aux_eq_lem_4986 sh hU hπ, fun _ => AuxNs2809.aux_lem_23037 hπ,
    fun _ => AuxNs2809.of_complex_lem_220 hπ, fun _ => AuxNs2809.aux_lem_22626 hπ,
    fun _ => AuxNs2809.aux_lem_12874 hπ, fun _ => AuxNs2809.sum_mem_of_complex_lem_5 hπ, AuxNs2809.sum_eq_of_ennreal_nnreal_lem_2,
    fun _ _ hd => AuxNs2809.of_complex_lem_794 hπ hd, fun _ _ _ _ => AuxNs2809.aux_lem_3747 hπ⟩

end aux_sym_5167.aux_sym_7962.AuxNs362
