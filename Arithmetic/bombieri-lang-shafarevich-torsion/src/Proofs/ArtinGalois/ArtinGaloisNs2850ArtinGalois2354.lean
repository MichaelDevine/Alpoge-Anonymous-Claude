module
public import Proofs.ArtinGalois.RelativeFormArtinGaloisExists

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.RelativeForm.ArtinGaloisNs2850
open Arithmetic2.AbelianHeights.Neron Arithmetic2.AbelianHeights.Dual Arithmetic2.AbelianHeights.CoreArithmeticNs2408 NumberField Polynomial IntermediateField
open scoped NNReal ENNReal
variable [Algebra ArtinGaloisStruct462 ℂ]

omit [Algebra ArtinGaloisStruct462 ℂ] in
theorem artin_galois_prop_lem_2354 {L F : Type} [Field L] [Field F] [Algebra L F] [Algebra L ℂ] {ι : Type}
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

theorem artin_galois_prop_lem_1214 {K : Ground} {F : Type} [Field F] [Algebra K F] {g : ℕ} {x : Fin g → F} (hx : LinearRecurrenceNs4 K x)
    (χ : F →+* ℂ) (hχ : χ.comp (algebraMap K F) = ArtinGaloisStruct12 K) :
    AlgebraicIndependent ArtinGaloisStruct462 (χ ∘ x) ∧ ∀ y, IsMvpolyPolyExistsPred264 (χ ∘ x) (χ y) := by
  let h_step_hyp_36480 : F →ₐ[K] ℂ := { χ with commutes' := fun k => RingHom.congr_fun hχ k }
  refine ⟨(hx.1.map' (f := h_step_hyp_36480) χ.injective).extendScalars ArtinGaloisStruct462, fun y => ?_⟩
  have := hx.2
  exact artin_galois_prop_lem_2354 x h_step_hyp_36480 ((adjoin ArtinGaloisStruct462 (Set.range (χ ∘ x))).restrictScalars K)
    (fun i => subset_adjoin ArtinGaloisStruct462 _ (Set.mem_range_self i)) (Algebra.IsAlgebraic.isAlgebraic y)

theorem artin_galois_prop_lem_1824 {F : Type} [Field F] [Algebra ArtinGaloisStruct462 F] {g : ℕ} {T : Fin g → F} (hT : LinearRecurrenceNs4 ArtinGaloisStruct462 T)
    (a : F →ₐ[ArtinGaloisStruct462] ℂ) (y : F) : IsMvpolyPolyExistsPred264 (a ∘ T) (a y) := by
  have := hT.2
  exact artin_galois_prop_lem_2354 T a _ (fun i => subset_adjoin ArtinGaloisStruct462 _ (Set.mem_range_self i))
    (Algebra.IsAlgebraic.isAlgebraic y)

end Arithmetic2.AbelianHeights.RelativeForm.ArtinGaloisNs2850
