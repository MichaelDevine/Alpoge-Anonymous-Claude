import Proofs.Scheme.SchemeSheafIdeal2

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace aux_sym_5167.AuxNs5459.AuxNs4539

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{0}}

theorem aux_sym_8354 {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : AuxNs6572.AuxNs5124 π J)
    {A A' : Subalgebra k K} (h_step_10589 : A ≤ A') {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι]
    {n : ℕ} {am : Fin n → A} (aux_sym_5952 : idealDef_17 J ι = Ideal.span (Set.range am))
    (u : Fin n → K) (hu : ∀ m, u m ∈ A') (l : Fin n) (hua : ∀ m, u m * (am l : K) = am m)
    (hgen : ∀ y ∈ A', y ∈ Algebra.adjoin A (Set.range u)) (ha : am l ≠ 0)
    {ι' : Spec (CommRingCat.of A') ⟶ X'}
    (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_step_10589).toRingHom) ≫ ι)
    {W : X'.Opens} (h_step_42474 : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤))
    (hC : schemeDef_35 π ι am l W hW) :
    ∃ ρ : Spec Γ(X', W) ⟶ Spec (CommRingCat.of A'), ρ ≫ ι' = h_step_42474.fromSpec := by
  classical
  set θ : A →+* Γ(X', W) := (aux_sym_9361 π ι W hW).hom with h_step_34178
  obtain ⟨hnz, aux_sym_2075⟩ := hC
  have hmem : ∀ m, u m * (am l : K) ∈ A := fun m => by rw [hua m]; exact (am m).2
  have hs : ∀ m, ∃ s : Γ(X', W), θ (am m) = θ (am l) * s := fun m => aux_sym_2075 m
  choose s hs using hs
  obtain ⟨ψ, hψ⟩ := ring_hom_subalgebra_eq_lem h_step_10589 u hu (am l) (by exact_mod_cast ha) hmem hgen θ
    hnz s (fun m => by
      have : (⟨u m * (am l : K), hmem m⟩ : A) = am m := Subtype.ext (hua m)
      rw [this, hs m, mul_comm])
  refine ⟨Spec.map (CommRingCat.ofHom ψ), ?_⟩
  have hg : AuxNs6572.AuxNs5008 (J.comap (h_step_42474.fromSpec ≫ π)) := by
    rw [← scheme_eq_lem_69 π ι W h_step_42474 hW]
    refine comap_of_scheme_sheaf_lem_69 J _ (θ (am l)) hnz ?_
    rw [show aux_sym_9361 π ι W hW = CommRingCat.ofHom θ from rfl, scheme_eq_of_sheaf_ring_hom_lem, aux_sym_5952,
      Ideal.map_span, ← Set.range_comp]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨m, rfl⟩
      exact Ideal.mem_span_singleton.mpr (aux_sym_2075 m)
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span ⟨l, rfl⟩
  refine aux_eq_lem_847 hπ hg ?_ rfl
  rw [Category.assoc, hι', ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ]
  exact scheme_eq_lem_69 π ι W h_step_42474 hW

theorem eq_of_scheme_sheaf_lem_346 {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : AuxNs6572.AuxNs5124 π J)
    {A A' : Subalgebra k K} (h_step_10589 : A ≤ A') {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι]
    {n : ℕ} {am : Fin n → A} (aux_sym_5952 : idealDef_17 J ι = Ideal.span (Set.range am))
    (u : Fin n → K) (hu : ∀ m, u m ∈ A') (l : Fin n) (hua : ∀ m, u m * (am l : K) = am m)
    (hgen : ∀ y ∈ A', y ∈ Algebra.adjoin A (Set.range u)) (ha : am l ≠ 0)
    {ι' : Spec (CommRingCat.of A') ⟶ X'}
    (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_step_10589).toRingHom) ≫ ι)
    {W : X'.Opens} (h_step_42474 : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤))
    (hC : schemeDef_35 π ι am l W hW) {x' : X'} (hx : x' ∈ W) : ∃ q, ι'.base q = x' := by
  obtain ⟨ρ, hρ⟩ := aux_sym_8354 hπ h_step_10589 aux_sym_5952 u hu l hua hgen ha hι' h_step_42474 hW hC
  have hx' : x' ∈ Set.range h_step_42474.fromSpec.base := by rw [h_step_42474.range_fromSpec]; exact hx
  obtain ⟨y, rfl⟩ := hx'
  exact ⟨ρ.base y, by rw [← hρ]; rfl⟩

end aux_sym_5167.AuxNs5459.AuxNs4539
