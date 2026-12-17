import Proofs.Scheme.SchemeNumberFieldRingHom6

noncomputable section

namespace aux_sym_5167.aux_sym_6953.aux_sym_8254

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField AuxNs4886

namespace AuxNs1466

open MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct

def algHomDef_230 (k K : Type) [Field k] [Field K] [Algebra k K] (r : ℕ) :
    AddMonoidAlgebra K (Fin r → ℤ) ≃ₐc[K] K ⊗[k] AddMonoidAlgebra k (Fin r → ℤ) := by
  let A := AddMonoidAlgebra k (Fin r → ℤ)
  let ψ : AddMonoidAlgebra K (Fin r → ℤ) ≃ₐ[K] K ⊗[k] A :=
    (AddMonoidAlgebra.scalarTensorEquiv k K).symm
  have hψ : ∀ m, ψ.toAlgHom (AddMonoidAlgebra.single m 1) =
      (1 : K) ⊗ₜ AddMonoidAlgebra.single m 1 :=
    fun m => AddMonoidAlgebra.scalarTensorEquiv_symm_single m 1
  refine BialgEquiv.ofAlgEquiv ψ ?_ ?_
  · apply AddMonoidAlgebra.algHom_ext
    · intro m
      rw [AlgHom.comp_apply, hψ]
      simp only [Bialgebra.counitAlgHom_apply, TensorProduct.counit_tmul]
      erw [AddMonoidAlgebra.counit_single, AddMonoidAlgebra.counit_single]
      simp
    · exact Subsingleton.elim _ _
  · apply AddMonoidAlgebra.algHom_ext
    · intro m
      rw [AlgHom.comp_apply, AlgHom.comp_apply, hψ]
      simp only [Bialgebra.comulAlgHom_apply, TensorProduct.comul_tmul]
      erw [AddMonoidAlgebra.comul_single, AddMonoidAlgebra.comul_single]
      simp [hψ]
    · exact Subsingleton.elim _ _
def schemeAlgHomDef_11 (k K : Type) [Field k] [Field K] [Algebra k K] (r : ℕ) :
    aux_sym_125 (algebraMap k K) (schemeDef_175 k r) ≅ schemeDef_175 K r := by
  let A := AddMonoidAlgebra k (Fin r → ℤ)
  let e1 := (pullbackSymmetry _ _ ≪≫ pullbackSpecIso' k K A).asOver (Spec (.of K))
  haveI : IsMonHom e1.hom := inferInstanceAs
    (IsMonHom ((pullbackSymmetry _ _ ≪≫ pullbackSpecIso' k K A).hom.asOver (Spec (.of K))))
  let aux_sym_1090 := Mon.mkIso' e1
  let M2 := (bialgSpec (.of K)).mapIso (CommBialgCat.isoMk (algHomDef_230 k K r)).op
  exact (Grp.fullyFaithfulForget₂Mon _).preimageIso (aux_sym_1090 ≪≫ M2)

abbrev aux_sym_296 (k : Type) [Field k] : AuxNs6036 k where
  toOver := 𝟙_ (Over (Spec (.of k)))
  grp := inferInstance
  proper := inferInstanceAs (IsProper (𝟙 _))
  integral := by
    refine ⟨fun K _ y Z fst snd h => ?_⟩
    have h' : IsPullback fst snd (𝟙 _) y := h
    have : IsIso snd := h'.isIso_snd_of_isIso
    have : Nonempty Z := ⟨(inv snd).base (Classical.arbitrary _)⟩
    exact isIntegral_of_isOpenImmersion snd

theorem aux_lem_11816 (k : Type) [Field k] (r : ℕ) : IsTorus2 (schemeDef_175 k r) :=
  ⟨r, ⟨schemeAlgHomDef_11 k (AlgebraicClosure k) r⟩⟩

theorem aux_lem_2233 (k : Type) [Field k] (r : ℕ) : auxDef_9210 (schemeDef_175 k r) := by
  refine ⟨schemeDef_175 k r, aux_sym_296 k, 𝟙 _, Grp.homMk (toUnit (schemeDef_175 k r).X),
    aux_lem_11816 k r, ?_, ?_⟩
  · refine ⟨fun y => ?_⟩
    have : Nonempty (PrimeSpectrum (AddMonoidAlgebra k (Fin r → ℤ))) := inferInstance
    obtain ⟨x⟩ := this
    have : Subsingleton (PrimeSpectrum k) := inferInstance
    exact ⟨x, Subsingleton.elim (α := PrimeSpectrum k) _ _⟩
  · have h : η[(aux_sym_296 k).toOver] = 𝟙 _ := toUnit_unique _ _
    have : IsIso η[(aux_sym_296 k).toOver] := by rw [h]; infer_instance
    have : IsIso (𝟙 (schemeDef_175 k r) : schemeDef_175 k r ⟶ schemeDef_175 k r).hom.hom := by
      change IsIso (𝟙 _); infer_instance
    exact IsPullback.of_horiz_isIso ⟨toUnit_unique _ _⟩

theorem aux_lem_18524 (k : Type) [Field k] (B : AuxNs6036 k) :
    auxDef_9210 (.mk B.toOver) := by
  refine ⟨schemeDef_175 k 0, B, Grp.homMk (toUnit (schemeDef_175 k 0).X ≫ η[B.toOver]), 𝟙 _,
    aux_lem_11816 k 0, ?_, ?_⟩
  · change AlgebraicGeometry.Surjective (𝟙 _)
    infer_instance
  · have hb : Bijective (algebraMap k (AddMonoidAlgebra k (Fin 0 → ℤ))) := by
      refine ⟨(algebraMap k _).injective, fun x => ⟨x.coeff 0, ?_⟩⟩
      ext1
      refine Finsupp.ext fun m => ?_
      obtain rfl : m = 0 := Subsingleton.elim _ _
      simp [AddMonoidAlgebra.coe_algebraMap, AddMonoidAlgebra.coeff_single]
    let e : k ≃+* AddMonoidAlgebra k (Fin 0 → ℤ) := RingEquiv.ofBijective _ hb
    have h1 : IsIso ((Over.forget _).map (toUnit (schemeDef_175 k 0).X)) := by
      change IsIso (Spec.map e.toCommRingCatIso.hom)
      infer_instance
    have : IsIso (toUnit (schemeDef_175 k 0).X) := isIso_of_reflects_iso _ (Over.forget _)
    have : IsIso (𝟙 (Grp.mk B.toOver) : Grp.mk B.toOver ⟶ Grp.mk B.toOver).hom.hom := by
      change IsIso (𝟙 _); infer_instance
    exact IsPullback.of_vert_isIso ⟨by simp⟩

end AuxNs1466

theorem AuxNs1466 : aux_sym_8238 := by
  intro k _
  exact ⟨AuxNs1466.aux_lem_2233 k, AuxNs1466.aux_lem_18524 k⟩

end aux_sym_5167.aux_sym_6953.aux_sym_8254
