module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly25

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry NumberField

attribute [-instance] AuxNs4306.witt_lem_2

private lemma aux_lem_25649 :
    mvpolyDef_128.IsHomogeneous 3 :=
  ((MvPolynomial.isHomogeneous_X (𝓞 ℚ) (0 : Fin 2)).mul
    (MvPolynomial.isHomogeneous_X (𝓞 ℚ) (1 : Fin 2))).mul
    ((MvPolynomial.isHomogeneous_X (𝓞 ℚ) (1 : Fin 2)).sub
      (MvPolynomial.isHomogeneous_X (𝓞 ℚ) (0 : Fin 2)))

private lemma local_ring_mem_of_scheme_sheaf_lem {X : Scheme} (D : X.IdealSheafData) {x : X}
    (hxD : x ∈ D.support) {U : X.affineOpens} (hxU : x ∈ U.1) {f : Γ(X, U.1)}
    (hf : f ∈ D.ideal U) :
    X.presheaf.germ U.1 x hxU f ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← Scheme.mem_basicOpen X f x hxU]
  exact (Scheme.mem_zeroLocus_iff X _ x).1 ((D.mem_support_iff_of_mem hxU).1 hxD) f hf

theorem aux_lem_32836 : auxDef_6271 := by
  intro h_step_12015
  refine ⟨⟨3, aux_lem_25649⟩, ?_⟩
  intro x hx b hb
  obtain ⟨h, h_step_26873, aux_sym_1515⟩ := h_step_12015 b
  have hmem : h ∈ schemeSheafDef_31.ideal (auxDef_5081 b) :=
    h_step_26873 ▸ Ideal.subset_span rfl
  exact ⟨_, local_ring_mem_of_scheme_sheaf_lem schemeSheafDef_31 hx hb hmem, aux_sym_1515 x hb⟩

end aux_sym_5167.V.aux_sym_956
