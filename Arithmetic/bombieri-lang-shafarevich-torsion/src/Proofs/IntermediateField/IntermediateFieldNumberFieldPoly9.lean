module
public import Proofs.Galois.GaloisIntermediateFieldNumberField10

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs108.AuxNs6183
open aux_sym_5167.aux_sym_6953.AuxNs4886 aux_sym_5167.aux_sym_6953.Dual aux_sym_5167.aux_sym_6953.AuxNs4104 NumberField Polynomial IntermediateField
open scoped NNReal ENNReal
variable [Algebra aux_sym_7787 ℂ]

omit [Algebra aux_sym_7787 ℂ] in
theorem of_intermediate_field_alg_hom_lem_16 {L F : Type} [Field L] [Field F] [Algebra L F] [Algebra L ℂ] {ι : Type}
    (x : ι → F) (χ : F →ₐ[L] ℂ) (M : IntermediateField L ℂ) (hM : ∀ i, χ (x i) ∈ M) {y : F}
    (hy : IsAlgebraic (adjoin L (Set.range x)) y) : IsAlgebraic M (χ y) := by
  have hle : (adjoin L (Set.range x)).map χ ≤ M := by
    rw [adjoin_map, adjoin_le_iff]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact hM i
  let f : adjoin L (Set.range x) →+* M :=
    (χ.toRingHom.comp (algebraMap (adjoin L (Set.range x)) F)).codRestrict M
      fun e => hle ((map_mem_map _ χ).mpr e.2)
  exact hy.ringHom_of_comp_eq f χ f.injective (by ext e; rfl)

theorem of_ring_hom_alg_hom_lem_17 {K : aux_decl_563} {F : Type} [Field F] [Algebra K F] {g : ℕ} {x : Fin g → F} (hx : AuxNs146 K x)
    (χ : F →+* ℂ) (hχ : χ.comp (algebraMap K F) = aux_sym_363 K) :
    AlgebraicIndependent aux_sym_7787 (χ ∘ x) ∧ ∀ y, auxDef_11208 (χ ∘ x) (χ y) := by
  let h_step_32194 : F →ₐ[K] ℂ := { χ with commutes' := fun k => RingHom.congr_fun hχ k }
  refine ⟨(hx.1.map' (f := h_step_32194) χ.injective).extendScalars aux_sym_7787, fun y => ?_⟩
  have := hx.2
  exact of_intermediate_field_alg_hom_lem_16 x h_step_32194 ((adjoin aux_sym_7787 (Set.range (χ ∘ x))).restrictScalars K)
    (fun i => subset_adjoin aux_sym_7787 _ (Set.mem_range_self i)) (Algebra.IsAlgebraic.isAlgebraic y)

theorem of_alg_hom_complex_lem_14 {F : Type} [Field F] [Algebra aux_sym_7787 F] {g : ℕ} {T : Fin g → F} (hT : AuxNs146 aux_sym_7787 T)
    (a : F →ₐ[aux_sym_7787] ℂ) (y : F) : auxDef_11208 (a ∘ T) (a y) := by
  have := hT.2
  exact of_intermediate_field_alg_hom_lem_16 T a _ (fun i => subset_adjoin aux_sym_7787 _ (Set.mem_range_self i))
    (Algebra.IsAlgebraic.isAlgebraic y)

end aux_sym_5167.aux_sym_6953.AuxNs108.AuxNs6183
