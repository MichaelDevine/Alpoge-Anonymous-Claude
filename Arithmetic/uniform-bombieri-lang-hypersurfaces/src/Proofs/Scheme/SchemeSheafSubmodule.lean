import Proofs.Scheme.SchemeSheafIdealEq

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace aux_sym_5167.AuxNs5459.AuxNs4539

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{0}}

theorem of_scheme_sheaf_lem_29 {π : X' ⟶ X} {J : X.IdealSheafData}
    (hπ : AuxNs6572.AuxNs5124 π J) {A A' : Subalgebra k K} (h_step_10589 : A ≤ A')
    {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι]
    {n : ℕ} {am : Fin n → A} (aux_sym_5952 : idealDef_17 J ι = Ideal.span (Set.range am))
    (u : Fin n → K) (hu : ∀ m, u m ∈ A') (l : Fin n) (hua : ∀ m, u m * (am l : K) = am m)
    (hgen : ∀ y ∈ A', y ∈ Algebra.adjoin A (Set.range u)) (ha : am l ≠ 0)
    {ι' : Spec (CommRingCat.of A') ⟶ X'}
    (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_step_10589).toRingHom) ≫ ι)
    {W : X'.Opens} (h_step_42474 : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤))
    (hC : schemeDef_35 π ι am l W hW) : IsIso (ι' ∣_ W) := by
  obtain ⟨ρ₀, h_step_8417⟩ := aux_sym_8354 hπ h_step_10589 aux_sym_5952 u hu l hua hgen ha hι' h_step_42474 hW hC
  have hρ : (h_step_42474.isoSpec.hom ≫ ρ₀) ≫ ι' = W.ι := by
    rw [Category.assoc, h_step_8417, IsAffineOpen.isoSpec_hom_fromSpec]
  have hrange : Set.range (h_step_42474.isoSpec.hom ≫ ρ₀) ⊆ Set.range (ι' ⁻¹ᵁ W).ι := by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    change ι' ((h_step_42474.isoSpec.hom ≫ ρ₀) w) ∈ W
    rw [← Scheme.Hom.comp_apply, hρ]
    exact w.2
  have hs := IsOpenImmersion.lift_fac (ι' ⁻¹ᵁ W).ι _ hrange
  have h1 : IsOpenImmersion.lift (ι' ⁻¹ᵁ W).ι _ hrange ≫ (ι' ∣_ W) = 𝟙 _ := by
    rw [← cancel_mono W.ι, Category.assoc, morphismRestrict_ι, reassoc_of% hs, Category.id_comp,
      ← Category.assoc, hρ]
  have hA : ((ι' ∣_ W) ≫ h_step_42474.isoSpec.hom ≫ ρ₀) ≫
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_step_10589).toRingHom) =
      (ι' ⁻¹ᵁ W).ι ≫ Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_step_10589).toRingHom) := by
    rw [← cancel_mono ι, Category.assoc, Category.assoc, ← hι', Category.assoc,
      reassoc_of% hρ, morphismRestrict_ι_assoc, Category.assoc, hι']
  have hR := congrArg (fun g => (schemeDef_280 g).hom) hA
  simp only [scheme_eq_lem_6, CommRingCat.hom_comp, CommRingCat.hom_ofHom] at hR
  have aux_sym_8036 : Subalgebra.inclusion h_step_10589 (am l) ≠ 0 := fun h => ha (Subtype.ext
    (by simpa using congrArg Subtype.val h))
  have heq := eq_of_ring_hom_subalgebra_lem_3 h_step_10589 u hu (am l) (fun m => (hua m).symm ▸ (am m).2) hgen
    hR.symm (mem_of_scheme_lem_2 (ι' ⁻¹ᵁ W) aux_sym_8036)
  have h2 : (ι' ∣_ W) ≫ IsOpenImmersion.lift (ι' ⁻¹ᵁ W).ι _ hrange = 𝟙 _ := by
    rw [← cancel_mono (ι' ⁻¹ᵁ W).ι, Category.assoc, hs, Category.id_comp]
    exact eq_of_scheme_lem_431 (CommRingCat.hom_ext heq.symm)
  exact ⟨⟨_, h2, h1⟩⟩

theorem le_of_scheme_sheaf_lem_105 {π : X' ⟶ X} {J : X.IdealSheafData}
    (hπ : AuxNs6572.AuxNs5124 π J) {A A' : Subalgebra k K} (h_step_10589 : A ≤ A')
    {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι]
    {n : ℕ} {am : Fin n → A} (aux_sym_5952 : idealDef_17 J ι = Ideal.span (Set.range am))
    (u : Fin n → K) (hu : ∀ m, u m ∈ A') (l : Fin n) (hua : ∀ m, u m * (am l : K) = am m)
    (ha : am l ≠ 0) {ι' : Spec (CommRingCat.of A') ⟶ X'}
    (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_step_10589).toRingHom) ≫ ι)
    (q : Spec (CommRingCat.of A')) :
    ∃ (W : X'.Opens) (_ : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)),
      schemeDef_35 π ι am l W hW ∧ ι' q ∈ W := by
  have hx : ι' q ∈ π ⁻¹ᵁ (ι ''ᵁ ⊤) := by
    change π (ι' q) ∈ ι ''ᵁ ⊤
    rw [← Scheme.Hom.comp_apply, hι', Scheme.Hom.comp_apply]
    exact ⟨_, trivial, rfl⟩
  obtain ⟨W₀, f, h_step_15301, h_step_44149, hf, aux_sym_8526⟩ := ideal_le_of_scheme_sheaf_lem_3 hπ.1 hx
  have h_step_26873 : Ideal.span {f} =
      Ideal.span (Set.range fun m => (aux_sym_9361 π ι W₀.1 h_step_44149).hom (am m)) := by
    rw [← aux_sym_8526, comap_eq_of_scheme_sheaf_lem_3 J π ι W₀ h_step_44149, aux_sym_5952, Ideal.map_span, ← Set.range_comp]
    rfl
  obtain ⟨v, aux_sym_6589⟩ : ∃ v, (aux_sym_9361 π ι W₀.1 h_step_44149).hom (am l) = v * f := by
    have hmem : (aux_sym_9361 π ι W₀.1 h_step_44149).hom (am l) ∈ Ideal.span {f} :=
      h_step_26873 ▸ Ideal.subset_span ⟨l, rfl⟩
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
    exact ⟨c, hc.symm⟩
  obtain ⟨r, hr⟩ : ∃ r : Fin n → Γ(X', W₀.1),
      ∑ m, r m * (aux_sym_9361 π ι W₀.1 h_step_44149).hom (am m) = f := by
    have hmem : f ∈ Ideal.span (Set.range fun m => (aux_sym_9361 π ι W₀.1 h_step_44149).hom (am m)) :=
      h_step_26873 ▸ Ideal.mem_span_singleton_self f
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hmem
    exact ⟨c, hc⟩
  have hq : q ∈ ι' ⁻¹ᵁ W₀.1 := h_step_15301
  have happ := scheme_le_of_ring_hom_lem π ι (Subalgebra.inclusion h_step_10589).toRingHom ι' hι' W₀.1 h_step_44149
  have hβ : ∀ a : A, ι'.app W₀.1 ((aux_sym_9361 π ι W₀.1 h_step_44149).hom a) =
      (Spec (CommRingCat.of A')).presheaf.map (homOfLE (le_top : ι' ⁻¹ᵁ W₀.1 ≤ ⊤)).op
        ((Scheme.ΓSpecIso (CommRingCat.of A')).inv (Subalgebra.inclusion h_step_10589 a)) := fun a => by
    have h := congrArg (fun g => g.hom a) happ
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h
    exact h
  have : Nonempty (ι' ⁻¹ᵁ W₀.1) := ⟨⟨q, hq⟩⟩
  have hinj : Function.Injective fun y : A' =>
      (Spec (CommRingCat.of A')).presheaf.map (homOfLE (le_top : ι' ⁻¹ᵁ W₀.1 ≤ ⊤)).op
        ((Scheme.ΓSpecIso (CommRingCat.of A')).inv y) := by
    have h1 := map_injective_of_isIntegral (X := Spec (CommRingCat.of A'))
      (homOfLE (le_top : ι' ⁻¹ᵁ W₀.1 ≤ ⊤))
    have h2 : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of A')).inv.hom :=
      ((Scheme.ΓSpecIso (CommRingCat.of A')).commRingCatIsoToRingEquiv.symm).injective
    exact h1.comp h2
  have hsplit : ∀ m, ι'.app W₀.1 ((aux_sym_9361 π ι W₀.1 h_step_44149).hom (am m)) =
      (Spec (CommRingCat.of A')).presheaf.map (homOfLE (le_top : ι' ⁻¹ᵁ W₀.1 ≤ ⊤)).op
        ((Scheme.ΓSpecIso (CommRingCat.of A')).inv ⟨u m, hu m⟩) *
      ι'.app W₀.1 ((aux_sym_9361 π ι W₀.1 h_step_44149).hom (am l)) := by
    intro m
    rw [hβ, hβ, ← map_mul, ← map_mul]
    congr 2
    exact Subtype.ext (by simp [hua])
  have aux_sym_8036 : ι'.app W₀.1 ((aux_sym_9361 π ι W₀.1 h_step_44149).hom (am l)) ≠ 0 := by
    rw [hβ]
    intro h0
    refine ha (Subtype.ext ?_)
    have h3 : Subalgebra.inclusion h_step_10589 (am l) = 0 := by
      apply hinj
      dsimp only
      rw [h0, map_zero, map_zero]
    simpa using congrArg Subtype.val h3
  have key : ι'.app W₀.1 ((aux_sym_9361 π ι W₀.1 h_step_44149).hom (am l)) =
      (ι'.app W₀.1 v * ∑ m, ι'.app W₀.1 (r m) *
        (Spec (CommRingCat.of A')).presheaf.map (homOfLE (le_top : ι' ⁻¹ᵁ W₀.1 ≤ ⊤)).op
          ((Scheme.ΓSpecIso (CommRingCat.of A')).inv ⟨u m, hu m⟩)) *
      ι'.app W₀.1 ((aux_sym_9361 π ι W₀.1 h_step_44149).hom (am l)) := by
    conv_lhs => rw [aux_sym_6589, map_mul, ← hr, map_sum]
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, hsplit, mul_assoc]
  have hunit : IsUnit (ι'.app W₀.1 v) :=
    IsUnit.of_mul_eq_one _ (mul_right_cancel₀ aux_sym_8036 (key.symm.trans (one_mul _).symm))
  refine ⟨X'.basicOpen v, W₀.2.basicOpen v, (X'.basicOpen_le v).trans h_step_44149,
    of_scheme_sheaf_lem_223 aux_sym_5952 W₀ h_step_44149 f hf aux_sym_8526 l v aux_sym_6589, ?_⟩
  have hmem : q ∈ ι' ⁻¹ᵁ X'.basicOpen v := by
    rw [Scheme.preimage_basicOpen, Scheme.basicOpen_of_isUnit _ hunit]
    exact hq
  exact hmem

theorem scheme_of_sheaf_ideal_lem_3 {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : AuxNs6572.AuxNs5124 π J)
    {A A' : Subalgebra k K} (h_step_10589 : A ≤ A') {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι]
    {n : ℕ} {am : Fin n → A} (aux_sym_5952 : idealDef_17 J ι = Ideal.span (Set.range am))
    (u : Fin n → K) (hu : ∀ m, u m ∈ A') (l : Fin n) (hua : ∀ m, u m * (am l : K) = am m)
    (hgen : ∀ y ∈ A', y ∈ Algebra.adjoin A (Set.range u)) (ha : am l ≠ 0)
    {ι' : Spec (CommRingCat.of A') ⟶ X'}
    (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_step_10589).toRingHom) ≫ ι) :
    IsOpenImmersion ι' := by
  refine IsZariskiLocalAtTarget.of_range_subset_iSup (P := @IsOpenImmersion)
    (fun W : {W : X'.Opens // IsAffineOpen W ∧
      ∃ hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤), schemeDef_35 π ι am l W hW} => W.1) ?_ ?_
  · rintro _ ⟨q, rfl⟩
    obtain ⟨W, h_step_42474, hW, hC, hq⟩ :=
      le_of_scheme_sheaf_lem_105 hπ h_step_10589 aux_sym_5952 u hu l hua ha hι' q
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨W, h_step_42474, hW, hC⟩, hq⟩
  · rintro ⟨W, h_step_42474, hW, hC⟩
    have := of_scheme_sheaf_lem_29 hπ h_step_10589 aux_sym_5952 u hu l hua hgen ha hι' h_step_42474 hW hC
    infer_instance

end aux_sym_5167.AuxNs5459.AuxNs4539
