import Proofs.General.AuxModule55
import Proofs.Matrix.MatrixComplex10
import Proofs.NumberField.NumberFieldMatrixLinearMap2
import Proofs.Scheme.SchemeRingHomEq

namespace AuxNs372.aux_sym_6446

open AuxNs1944 CategoryTheory AlgebraicGeometry Limits
open scoped TensorProduct
variable {K : AuxStruct297} {A B : AuxNs4256 K}

theorem ring_hom_alg_hom_eq_lem_34 (g : AuxNs181 K) :
    schemeRingHomDef_27 (g.1 : aux_sym_4014 →+* aux_sym_4014) ≫ schemeRingHomDef_27 (algebraMap K aux_sym_4014) = schemeRingHomDef_27 (algebraMap K aux_sym_4014) := by
  rw [AuxNs335.aux_eq_lem_7905, ring_hom_alg_hom_eq_lem_40]

noncomputable def hat (A : AuxNs4256 K) (g : AuxNs181 K) :
    pullback A.X.hom (schemeRingHomDef_27 (algebraMap K aux_sym_4014)) ⟶ pullback A.X.hom (schemeRingHomDef_27 (algebraMap K aux_sym_4014)) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ schemeRingHomDef_27 (g.1 : aux_sym_4014 →+* aux_sym_4014)) (by
    rw [Category.assoc, ring_hom_alg_hom_eq_lem_34, pullback.condition])

noncomputable def aux_decl_349 (P : AuxStruct92 A) :
    Spec (.of aux_sym_4014) ⟶ pullback A.X.hom (schemeRingHomDef_27 (algebraMap K aux_sym_4014)) :=
  pullback.lift P.aux_decl_92 (𝟙 _) ((AuxNs335.eq_of_ring_hom_lem_393 P).trans (Category.id_comp _).symm)

theorem ring_hom_eq_lem_76 (g : AuxNs181 K) (P : AuxStruct92 A) :
    aux_decl_349 (g • P) ≫ hat A g = schemeRingHomDef_27 (g.1 : aux_sym_4014 →+* aux_sym_4014) ≫ aux_decl_349 P := by
  apply pullback.hom_ext
  · simp only [hat, aux_decl_349, Category.assoc, pullback.lift_fst]
    rfl
  · simp only [hat, aux_decl_349, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
      Category.id_comp, Category.comp_id]

theorem aux_lem_33048 {φ : AuxStruct92 A →+ AuxStruct92 B} (h : AuxNs6412 φ) (g : AuxNs181 K) :
    AuxNs6412 ((DistribSMul.toAddMonoidHom (AuxStruct92 B) g).comp
      (φ.comp (DistribSMul.toAddMonoidHom (AuxStruct92 A) g⁻¹))) := by
  obtain ⟨f, hf, h⟩ := h
  refine ⟨hat A g ≫ f, ?_, fun P s h₁ h₂ => ?_⟩
  · rw [Category.assoc, hf, hat, pullback.lift_snd_assoc, Category.assoc, ring_hom_alg_hom_eq_lem_34]
  · obtain rfl : s = aux_decl_349 (g • g⁻¹ • P) := pullback.hom_ext
      (by rw [h₁, smul_inv_smul, aux_decl_349, pullback.lift_fst]) (by rw [h₂, aux_decl_349, pullback.lift_snd])
    rw [← Category.assoc, ring_hom_eq_lem_76, Category.assoc,
      ← h _ (aux_decl_349 (g⁻¹ • P)) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)]
    rfl

theorem aux_lem_7012 {Ω : Type} [Field Ω] (B : AuxNs4256 K) (m : Spec (.of Ω) ⟶ B.X.left) :
    ∃ (R : CommRingCat) (j : Spec R ⟶ B.X.left) (_ : IsOpenImmersion j) (a : R ⟶ .of Ω)
      (b : CommRingCat.of K ⟶ R), Spec.map a ≫ j = m ∧ Spec.map b = j ≫ B.X.hom ∧
        b.hom.FiniteType := by
  obtain ⟨x⟩ : Nonempty (Spec (.of Ω)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (TopologicalSpace.Opens.mem_top (m x))
  have hr : Set.range m ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j m hr)
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ B.X.hom)
  refine ⟨R, j, inferInstance, a, b, by rw [ha, IsOpenImmersion.lift_fac], hb, ?_⟩
  rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hb]
  infer_instance

theorem ring_hom_finset_eq_lem {R : Type} [CommRing R] [Algebra K R] (c : R ⊗[K] aux_sym_4014) : ∃ S : Finset aux_sym_4014,
    ∀ σ : R ⊗[K] aux_sym_4014 →+* R ⊗[K] aux_sym_4014, (∀ r : R, σ (r ⊗ₜ 1) = r ⊗ₜ 1) →
      (∀ z ∈ S, σ (1 ⊗ₜ z) = 1 ⊗ₜ z) → σ c = c := by
  classical
  induction c using TensorProduct.induction_on with
  | zero => exact ⟨∅, fun σ _ _ => map_zero σ⟩
  | tmul r z =>
    refine ⟨{z}, fun σ h h' => ?_⟩
    have : r ⊗ₜ[K] z = (r ⊗ₜ 1) * (1 ⊗ₜ z) := by simp
    rw [this, map_mul, h, h' z (by simp)]
  | add c d hc hd =>
    obtain ⟨S, hS⟩ := hc
    obtain ⟨T, hT⟩ := hd
    exact ⟨S ∪ T, fun σ h h' => by
      rw [map_add, hS σ h fun z hz => h' z (by simp [hz]), hT σ h fun z hz => h' z (by simp [hz])]⟩

theorem alg_hom_lem_184 (A : AuxNs4256 K) :
    IsIntegral (pullback A.X.hom (schemeRingHomDef_27 (algebraMap K aux_sym_4014))) :=
  have : IsLocallyNoetherian (pullback A.X.hom (schemeRingHomDef_27 (algebraMap K aux_sym_4014))) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd _ _)
  GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd _ _)

theorem aux_lem_9777 (A : AuxNs4256 K) : ∃ (Ω : Type) (_ : Field Ω)
    (η : Spec (.of Ω) ⟶ pullback A.X.hom (schemeRingHomDef_27 (algebraMap K aux_sym_4014))) (_ : IsDominant η)
    (σ : AuxNs181 K → Ω →+* Ω), (∀ g, schemeRingHomDef_27 (σ g) ≫ η = η ≫ hat A g) ∧
      ∀ x : Ω, ∃ S : Finset aux_sym_4014, ∀ g : AuxNs181 K, (∀ z ∈ S, g.1 z = z) → σ g x = x := by
  classical
  obtain ⟨R, j, _, a, b, -, hb, -⟩ := aux_lem_7012 A (0 : AuxStruct92 A).aux_decl_92
  let _ : Algebra K R := b.hom.toAlgebra
  have := alg_hom_lem_184 A
  have : Nontrivial (R ⊗[K] aux_sym_4014) := by
    have : Nontrivial R := a.hom.domain_nontrivial
    exact Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left K R aux_sym_4014
      (algebraMap K aux_sym_4014).injective
  let k : Spec (.of (R ⊗[K] aux_sym_4014)) ⟶ pullback A.X.hom (schemeRingHomDef_27 (algebraMap K aux_sym_4014)) :=
    (pullbackSpecIso K R aux_sym_4014).inv ≫ pullback.map _ _ _ _ j (𝟙 _) (𝟙 _)
      ((Category.comp_id _).trans hb) (by simp)
  have aux_sym_5336 : k ≫ pullback.fst _ _ = schemeRingHomDef_27 Algebra.TensorProduct.includeLeftRingHom ≫ j := by
    rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullbackSpecIso_inv_fst]
  have aux_sym_5555 : k ≫ pullback.snd _ _ =
      schemeRingHomDef_27 (Algebra.TensorProduct.includeRight (R := K) (A := R) (B := aux_sym_4014)).toRingHom := by
    rw [Category.assoc, pullback.lift_snd, Category.comp_id, pullbackSpecIso_inv_snd]
    rfl
  have : IsOpenImmersion k := inferInstance
  have : IsDomain (R ⊗[K] aux_sym_4014) :=
    (affine_isIntegral_iff (.of (R ⊗[K] aux_sym_4014))).1 (isIntegral_of_isOpenImmersion k)
  have : IsDominant k := ⟨k.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have inj := IsFractionRing.injective (R ⊗[K] aux_sym_4014) (FractionRing (R ⊗[K] aux_sym_4014))
  have : IsDominant (schemeRingHomDef_27 (algebraMap (R ⊗[K] aux_sym_4014) (FractionRing (R ⊗[K] aux_sym_4014)))) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2 
      (((RingHom.injective_iff_ker_eq_bot _).1 inj).trans_le bot_le)⟩
  let t : AuxNs181 K → R ⊗[K] aux_sym_4014 ≃+* R ⊗[K] aux_sym_4014 := fun g => (Algebra.TensorProduct.congr
    (AlgEquiv.refl (R := K) (A₁ := R)) 
      ({ g.1 with commutes' := fun z => g.2 z z.2 } : aux_sym_4014 ≃ₐ[K] aux_sym_4014)).toRingEquiv
  have ht : ∀ g (r : R) (z : aux_sym_4014), t g (r ⊗ₜ z) = r ⊗ₜ g.1 z := fun _ _ _ => rfl
  let σ : AuxNs181 K → FractionRing (R ⊗[K] aux_sym_4014) →+* FractionRing (R ⊗[K] aux_sym_4014) := fun g =>
    (IsFractionRing.ringEquivOfRingEquiv (t g) : FractionRing (R ⊗[K] aux_sym_4014) ≃+* _).toRingHom
  have hσ : ∀ g c, σ g (algebraMap (R ⊗[K] aux_sym_4014) _ c) = algebraMap (R ⊗[K] aux_sym_4014) _ (t g c) :=
    fun g c => IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _
  refine ⟨FractionRing (R ⊗[K] aux_sym_4014), inferInstance, schemeRingHomDef_27 (algebraMap _ _) ≫ k, inferInstance, σ,
    fun g => pullback.hom_ext ?_ ?_, fun x => ?_⟩
  · simp only [Category.assoc, hat, pullback.lift_fst, aux_sym_5336]
    simp only [← Category.assoc, AuxNs335.aux_eq_lem_7905]
    congr 2
    exact RingHom.ext fun r => (hσ g (r ⊗ₜ 1)).trans (by rw [ht, map_one]; rfl)
  · simp only [Category.assoc, hat, pullback.lift_snd, aux_sym_5555, reassoc_of% aux_sym_5555, AuxNs335.aux_eq_lem_7905]
    congr 1
    exact RingHom.ext fun z => hσ g (1 ⊗ₜ z)
  · obtain ⟨c, d, -, rfl⟩ := IsFractionRing.div_surjective (A := R ⊗[K] aux_sym_4014) x
    obtain ⟨S, hS⟩ := ring_hom_finset_eq_lem c
    obtain ⟨T, hT⟩ := ring_hom_finset_eq_lem d
    refine ⟨S ∪ T, fun g hg => ?_⟩
    have e1 : ∀ r : R, t g (r ⊗ₜ 1) = r ⊗ₜ 1 := fun r => by rw [ht, map_one]
    have e2 : ∀ z ∈ S ∪ T, t g (1 ⊗ₜ z) = 1 ⊗ₜ z := fun z hz => by rw [ht, hg z hz]
    rw [map_div₀, hσ, hσ]
    exact congrArg₂ (fun u v => algebraMap _ _ u / algebraMap _ _ v)
      (hS (t g).toRingHom e1 fun z hz => e2 z (by simp [hz]))
      (hT (t g).toRingHom e1 fun z hz => e2 z (by simp [hz]))

theorem finset_eq_lem_86 {φ : AuxStruct92 A →+ AuxStruct92 B} (h : AuxNs6412 φ) : ∃ S : Finset aux_sym_4014, ∀ g : AuxNs181 K,
    (∀ z ∈ S, g.1 z = z) → ∀ P, φ (g • P) = g • φ P := by
  classical
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨Ω, _, η, _, σ, h1, h2⟩ := aux_lem_9777 A
  obtain ⟨R, j, _, a, b, ha, hb, hft⟩ := aux_lem_7012 B (η ≫ f)
  let _ : Algebra K R := b.hom.toAlgebra
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := K) (A := R) (self := hft)
  choose S hS using h2
  refine ⟨T.biUnion fun r => S (a r), fun g hg P => aux_sym_3628.ext ?_⟩
  have aux_sym_7136 : (hat A g ≫ f) ≫ B.X.hom = f ≫ B.X.hom := by
    rw [Category.assoc, hf, hat, pullback.lift_snd_assoc, Category.assoc, ring_hom_alg_hom_eq_lem_34]
  have e0 : b ≫ a ≫ CommRingCat.ofHom (σ g) = b ≫ a := by
    apply Spec.map_injective
    simp only [Spec.map_comp, Category.assoc, hb, reassoc_of% ha]
    rw [reassoc_of% h1 g, ← Category.assoc (hat A g), aux_sym_7136]
  have e1 : a ≫ CommRingCat.ofHom (σ g) = a := by
    ext z
    have hz : z ∈ Algebra.adjoin K (T : Set R) := hT ▸ trivial
    show σ g (a z) = a z
    induction hz using Algebra.adjoin_induction with
    | mem y hy => exact hS _ g fun w hw => hg w (Finset.mem_biUnion.2 ⟨y, hy, hw⟩)
    | algebraMap y => exact congrArg (fun f : CommRingCat.of K ⟶ .of Ω => f y) e0
    | add y y' _ _ h h' => rw [map_add, map_add, h, h']
    | mul y y' _ _ h h' => rw [map_mul, map_mul, h, h']
  have := alg_hom_lem_184 A
  have e2 : hat A g ≫ f = f := ext_of_isDominant_of_isSeparated B.X.hom aux_sym_7136 η (by
    rw [← reassoc_of% h1 g, ← ha, ← Category.assoc, ← Spec.map_comp, e1])
  show _ = schemeRingHomDef_27 (g.1 : aux_sym_4014 →+* aux_sym_4014) ≫ (φ P).aux_decl_92
  rw [h P (aux_decl_349 P) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _),
    h _ (aux_decl_349 (g • P)) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _), ← Category.assoc,
    ← ring_hom_eq_lem_76, Category.assoc, e2]

end AuxNs372.aux_sym_6446
