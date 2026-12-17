module
public import Proofs.Scheme.SchemeAlgHom

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs778

open CategoryTheory AlgebraicGeometry

variable {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : AuxNs6036 L} (𝒩 : AuxNs4412 A R)

theorem aux_lem_17270 {z : 𝒩.left} (h : auxDef_6253 𝒩 ⤳ z) (U : 𝒩.left.Opens) (hz : z ∈ U)
    (s : Γ(𝒩.left, U)) :
    (auxDef_3155 𝒩 h).hom (𝒩.left.presheaf.germ U z hz s) =
      A.toOver.left.presheaf.germ (𝒩.aux_sym_7162 ⁻¹ᵁ U) (genericPoint _) (h.mem_open U.isOpen hz)
        (𝒩.aux_sym_7162.app U s) := by
  have e : 𝒩.left.presheaf.germ U z hz ≫ auxDef_3155 𝒩 h = 𝒩.aux_sym_7162.app U ≫
      A.toOver.left.presheaf.germ (𝒩.aux_sym_7162 ⁻¹ᵁ U) (genericPoint _) (h.mem_open U.isOpen hz) := by
    rw [auxDef_3155]
    erw [TopCat.Presheaf.germ_stalkSpecializes_assoc]
    exact Scheme.Hom.germ_stalkMap _ _ _ _
  exact congrArg (fun f => f.hom s) e

theorem aux_lem_14357 : IsAffineHom 𝒩.aux_sym_7162 :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom) 𝒩.isPullback.flip
    inferInstance

theorem aux_lem_16593 [IsDomain R] (h_step_18731 : Function.Injective (algebraMap R L)) :
    IsSchemeTheoreticallyDominant 𝒩.aux_sym_7162 := by
  have : Smooth 𝒩.hom := 𝒩.smooth
  haveI : IsDominant (Spec.map (CommRingCat.ofHom (algebraMap R L))) := by
    rw [isDominant_iff]
    refine dense_iff_closure_eq.mpr (Set.eq_univ_of_forall fun p => ?_)
    have hb : Spec.map (CommRingCat.ofHom (algebraMap R L)) (⊥ : PrimeSpectrum L) = (⊥ : PrimeSpectrum R) :=
      PrimeSpectrum.ext (Ideal.comap_bot_of_injective _ h_step_18731)
    have hmem : (⊥ : PrimeSpectrum R) ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap R L))) :=
      ⟨_, hb⟩
    exact closure_mono (Set.singleton_subset_iff.mpr hmem)
      (specializes_iff_mem_closure.mp ((PrimeSpectrum.le_iff_specializes _ _).mp bot_le))
  haveI : IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom (algebraMap R L))) :=
    .of_isDominant _
  exact .of_isPullback 𝒩.isPullback.flip

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs778
