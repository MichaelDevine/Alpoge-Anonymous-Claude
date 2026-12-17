import Proofs.Scheme.SchemeMvpolyIdeal4

namespace AuxNs4536.AuxNs1624

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial AuxNs3019.AuxNs3294 Limits

noncomputable section

namespace AuxNs1436

variable {K : aux_decl_563} {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) K} {G : AuxNs1624 K}
  {T : AuxNs3260 ρ}
  {ψ : ∀ (R : Type) [CommRing R] [Algebra K R], T.aux_sym_3628 R ≃+ Additive (Over.mk (schemeRingHomDef_27 (algebraMap K R)) ⟶ G.X)}
  {o : Fin (r + 1)} (ho : T.AuxStruct170 o) (hψ : AuxNs5742 T ψ)

include hψ in
theorem aux_lem_1872 : Mono (auxDef_10895 ψ ho) :=
  ⟨fun {Z} g₁ g₂ h => Z.affineCover.hom_ext g₁ g₂ fun _ =>
    eq_of_scheme_lem_258 ho hψ _ _ ((Category.assoc _ _ _).trans
      ((congrArg (Z.affineCover.f _ ≫ ·) h).trans (Category.assoc _ _ _).symm))⟩

theorem aux_le_lem_5432 : ⊤ ≤ auxDef_10895 ψ ho ⁻¹ᵁ auxDef_12275 hψ o :=
  (aux_iff_lem_2100 hψ (auxDef_1411 ho) o).2 ⟨_, aux_lem_10007 ho⟩

theorem aux_lem_477 {A : CommRingCat} (f : Spec A ⟶ G.X.left) (hf : ⊤ ≤ f ⁻¹ᵁ auxDef_12275 hψ o) :
    ∃ g : Spec A ⟶ Spec (.of (aux_sym_9361 ρ o)), g ≫ auxDef_10895 ψ ho = f := by
  letI := schemeDef_171 f
  have hP := eq_of_scheme_alg_hom_lem_2 (ψ := ψ) f (of_scheme_lem_42 f)
  obtain ⟨y, hy⟩ := (aux_iff_lem_2100 hψ (auxDef_6660 (ψ := ψ) f (of_scheme_lem_42 f)) o).1 (by rw [hP]; exact hf)
  exact ⟨_, (ring_hom_eq_lem_40 ho hψ hy).symm.trans hP⟩

theorem le_of_scheme_lem_30 {Y : Scheme} (f : Y ⟶ (auxDef_12275 hψ o).toScheme) :
    ⊤ ≤ (f ≫ (auxDef_12275 hψ o).ι) ⁻¹ᵁ auxDef_12275 hψ o := by
  rw [Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self]
  exact le_rfl

def aux_sym_2086 {A : CommRingCat} (f : Spec A ⟶ (auxDef_12275 hψ o).toScheme) : Spec A ⟶ Spec (.of (aux_sym_9361 ρ o)) :=
  (aux_lem_477 ho hψ (f ≫ (auxDef_12275 hψ o).ι) (le_of_scheme_lem_30 hψ f)).choose

theorem eq_of_scheme_lem_349 {A : CommRingCat} (f : Spec A ⟶ (auxDef_12275 hψ o).toScheme) :
    aux_sym_2086 ho hψ f ≫ auxDef_10895 ψ ho = f ≫ (auxDef_12275 hψ o).ι :=
  (aux_lem_477 ho hψ (f ≫ (auxDef_12275 hψ o).ι) (le_of_scheme_lem_30 hψ f)).choose_spec

def schemeDef_60 : (auxDef_12275 hψ o).toScheme ⟶ Spec (.of (aux_sym_9361 ρ o)) :=
  (auxDef_12275 hψ o).toScheme.affineCover.glueMorphisms 
    (fun i => aux_sym_2086 ho hψ ((auxDef_12275 hψ o).toScheme.affineCover.f i)) fun i k => by
    haveI := aux_lem_1872 ho hψ
    refine (cancel_mono (auxDef_10895 ψ ho)).1 ((Category.assoc _ _ _).trans ?_)
    refine ((congrArg (pullback.fst _ _ ≫ ·) (eq_of_scheme_lem_349 ho hψ _)).trans ?_).trans (Category.assoc _ _ _).symm
    refine (pullback.condition_assoc _).trans ?_
    exact (congrArg (pullback.snd _ _ ≫ ·) (eq_of_scheme_lem_349 ho hψ _)).symm

theorem aux_eq_lem_11175 : schemeDef_60 ho hψ ≫ auxDef_10895 ψ ho = (auxDef_12275 hψ o).ι :=
  Scheme.Cover.hom_ext (auxDef_12275 hψ o).toScheme.affineCover _ _ fun i =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ auxDef_10895 ψ ho) (Scheme.Cover.ι_glueMorphisms _ _ _ i)).trans
      (eq_of_scheme_lem_349 ho hψ _))

theorem aux_subset_lem_200 : Set.range (auxDef_10895 ψ ho) ⊆ Set.range (auxDef_12275 hψ o).ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨b, rfl⟩
  exact aux_le_lem_5432 ho hψ (show b ∈ ⊤ from trivial)

include ho in
theorem aux_lem_1582 : IsAffineOpen (auxDef_12275 hψ o) := by
  haveI := aux_lem_1872 ho hψ
  let u := IsOpenImmersion.lift (auxDef_12275 hψ o).ι (auxDef_10895 ψ ho) (aux_subset_lem_200 ho hψ)
  have hu : u ≫ (auxDef_12275 hψ o).ι = auxDef_10895 ψ ho := IsOpenImmersion.lift_fac _ _ _
  have h₁ : schemeDef_60 ho hψ ≫ u = 𝟙 _ := by
    rw [← cancel_mono (auxDef_12275 hψ o).ι, Category.assoc, hu, aux_eq_lem_11175, Category.id_comp]
  have h₂ : u ≫ schemeDef_60 ho hψ = 𝟙 _ := by
    rw [← cancel_mono (auxDef_10895 ψ ho), Category.assoc, aux_eq_lem_11175, hu, Category.id_comp]
  haveI : IsIso (schemeDef_60 ho hψ) := ⟨⟨u, h₁, h₂⟩⟩
  exact IsAffine.of_isIso (schemeDef_60 ho hψ)

end AuxNs1436

end

end AuxNs4536.AuxNs1624
