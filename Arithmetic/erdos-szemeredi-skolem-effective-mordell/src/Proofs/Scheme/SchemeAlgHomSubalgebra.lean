import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs3309

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable (R : Type) {K : Type} [CommRing R] [Field K] [Algebra R K] (φ : K)

abbrev aux_sym_5055 : Spec (.of ↥(aux_sym_354 R φ ⊔ aux_sym_354 R φ⁻¹)) ⟶ Spec (.of (aux_sym_354 R φ)) :=
  spec (Subalgebra.inclusion (le_sup_left (a := aux_sym_354 R φ) (b := aux_sym_354 R φ⁻¹))).toRingHom

abbrev aux_sym_10569 : Spec (.of ↥(aux_sym_354 R φ ⊔ aux_sym_354 R φ⁻¹)) ⟶ Spec (.of (aux_sym_354 R φ⁻¹)) :=
  spec (Subalgebra.inclusion (le_sup_right (a := aux_sym_354 R φ) (b := aux_sym_354 R φ⁻¹))).toRingHom

theorem alg_hom_subalgebra_lem (A B : Subalgebra R K) :
    spec (Subalgebra.inclusion (le_sup_left (a := A) (b := B))).toRingHom ≫
      spec (algebraMap R A) =
    spec (Subalgebra.inclusion (le_sup_right (a := A) (b := B))).toRingHom ≫
      spec (algebraMap R B) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  rfl


theorem aux_sym_1131 : aux_sym_5055 R φ ≫ spec (algebraMap R (aux_sym_354 R φ)) =
    aux_sym_10569 R φ ≫ spec (algebraMap R (aux_sym_354 R φ⁻¹)) :=
  alg_hom_subalgebra_lem R _ _

theorem aux_decl_386 [IsOpenImmersion (aux_sym_5055 R φ)] [IsOpenImmersion (aux_sym_10569 R φ)] : Nonempty (AuxNs6868 R φ) := by
  have ha : IsOpenImmersion (pushout.inl (aux_sym_5055 R φ) (aux_sym_10569 R φ)) :=
    inferInstanceAs (IsOpenImmersion (colimit.ι (span (aux_sym_5055 R φ) (aux_sym_10569 R φ)) WalkingSpan.left))
  have hb : IsOpenImmersion (pushout.inr (aux_sym_5055 R φ) (aux_sym_10569 R φ)) :=
    inferInstanceAs (IsOpenImmersion (colimit.ι (span (aux_sym_5055 R φ) (aux_sym_10569 R φ)) WalkingSpan.right))
  refine ⟨{
    X := pushout (aux_sym_5055 R φ) (aux_sym_10569 R φ)
    t := pushout.desc (spec (algebraMap R (aux_sym_354 R φ))) (spec (algebraMap R (aux_sym_354 R φ⁻¹)))
      (aux_sym_1131 R φ)
    a := pushout.inl (aux_sym_5055 R φ) (aux_sym_10569 R φ)
    b := pushout.inr (aux_sym_5055 R φ) (aux_sym_10569 R φ)
    scheme_fld_17 := ha
    scheme_fld_15 := hb
    cover := ?_
    aux_sym_4442 := pushout.inl_desc _ _ _
    alg_hom_fld_32 := pushout.inr_desc _ _ _
    meet := ?_ }⟩
  · change Set.range (colimit.ι (span (aux_sym_5055 R φ) (aux_sym_10569 R φ)) WalkingSpan.left) ∪
      Set.range (colimit.ι (span (aux_sym_5055 R φ) (aux_sym_10569 R φ)) WalkingSpan.right) = Set.univ
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨i, aux_sym_6817, rfl⟩ :=
      Scheme.IsLocallyDirected.ι_jointly_surjective (span (aux_sym_5055 R φ) (aux_sym_10569 R φ)) x
    rcases i with _ | _ | _
    · refine Or.inl ⟨aux_sym_5055 R φ aux_sym_6817, ?_⟩
      rw [← Scheme.Hom.comp_apply]
      exact congrArg (fun h ↦ h aux_sym_6817) (colimit.w (span (aux_sym_5055 R φ) (aux_sym_10569 R φ))
        (WidePushoutShape.Hom.init WalkingPair.left))
    · exact Or.inl ⟨aux_sym_6817, rfl⟩
    · exact Or.inr ⟨aux_sym_6817, rfl⟩
  · refine IsOpenImmersion.isPullback (aux_sym_5055 R φ) (aux_sym_10569 R φ) _ _ pushout.condition.symm ?_
    ext x
    rw [SetLike.mem_coe, SetLike.mem_coe, Scheme.Hom.mem_preimage,
      Scheme.Hom.mem_opensRange, Scheme.Hom.mem_opensRange]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨k, aux_sym_4494, fj, z, rfl, rfl⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff
        (span (aux_sym_5055 R φ) (aux_sym_10569 R φ)) (i := WalkingSpan.left) (j := WalkingSpan.right)).mp hy
      rcases k with _ | _ | _
      · change WidePushoutShape.Hom _ _ at aux_sym_4494 fj
        cases aux_sym_4494; cases fj; exact ⟨z, rfl⟩
      · change WidePushoutShape.Hom _ _ at fj
        cases fj
      · change WidePushoutShape.Hom _ _ at aux_sym_4494
        cases aux_sym_4494
    · rintro ⟨y, rfl⟩
      refine ⟨aux_sym_5055 R φ y, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pushout.condition]

end AuxNs3309

theorem AuxNs3309 : auxDef_2728 := by
  intro h_step_51352 R K _ _ _ φ hφ
  obtain ⟨-, h1, h2⟩ := h_step_51352 R K φ hφ
  open aux_sym_5167.AuxNs2369.AuxNs3309 in exact aux_decl_386 R φ

end aux_sym_5167.AuxNs2369
