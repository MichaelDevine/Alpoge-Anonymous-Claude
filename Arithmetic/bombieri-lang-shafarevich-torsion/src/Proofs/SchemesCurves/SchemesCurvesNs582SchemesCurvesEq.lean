import Proofs.CoreArithmetic.CoreArithmeticUnitPart41
import Proofs.CoreArithmetic.CoreArithmeticNs3620PolynomialRingsChain
import Proofs.CoreArithmetic.CoreArithmeticNs3620MatrixEqPred44
import Proofs.SchemesCurves.SchemesCurvesNs34SchemesCurvesEq

namespace SchemesCurvesNs36.SchemesCurvesNs582

open ArtinGaloisNs790 CategoryTheory AlgebraicGeometry Limits
open scoped TensorProduct
variable {K : AlgClosureLoc10} {A B : SchemesCurvesNs602 K}

theorem schemes_curves_eq_lem_2628 (g : CoreArithmeticNs92 K) :
    specMap (g.1 : AlgebraicNumbers →+* AlgebraicNumbers) ≫ specMap (algebraMap K AlgebraicNumbers) = specMap (algebraMap K AlgebraicNumbers) := by
  rw [SchemesCurvesNs34.schemes_curves_eq_lem_1962, schemes_curves_eq_lem_3324]

noncomputable def hat (A : SchemesCurvesNs602 K) (g : CoreArithmeticNs92 K) :
    pullback A.X.hom (specMap (algebraMap K AlgebraicNumbers)) ⟶ pullback A.X.hom (specMap (algebraMap K AlgebraicNumbers)) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ specMap (g.1 : AlgebraicNumbers →+* AlgebraicNumbers)) (by
    rw [Category.assoc, schemes_curves_eq_lem_2628, pullback.condition])

noncomputable def coeffSumDef_2 (P : CoreArithmeticNs1034 A) :
    Spec (.of AlgebraicNumbers) ⟶ pullback A.X.hom (specMap (algebraMap K AlgebraicNumbers)) :=
  pullback.lift P.artinGaloisDef_16 (𝟙 _) ((SchemesCurvesNs34.schemes_curves_eq_lem_3556 P).trans (Category.id_comp _).symm)

theorem schemes_curves_eq_lem_2870 (g : CoreArithmeticNs92 K) (P : CoreArithmeticNs1034 A) :
    coeffSumDef_2 (g • P) ≫ hat A g = specMap (g.1 : AlgebraicNumbers →+* AlgebraicNumbers) ≫ coeffSumDef_2 P := by
  apply pullback.hom_ext
  · simp only [hat, coeffSumDef_2, Category.assoc, pullback.lift_fst]
    rfl
  · simp only [hat, coeffSumDef_2, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
      Category.id_comp, Category.comp_id]

theorem schemes_curves_prop_lem_1668 {φ : CoreArithmeticNs1034 A →+ CoreArithmeticNs1034 B} (h : SchemesCurvesNs918 φ) (g : CoreArithmeticNs92 K) :
    SchemesCurvesNs918 ((DistribSMul.toAddMonoidHom (CoreArithmeticNs1034 B) g).comp
      (φ.comp (DistribSMul.toAddMonoidHom (CoreArithmeticNs1034 A) g⁻¹))) := by
  obtain ⟨f, hf, h⟩ := h
  refine ⟨hat A g ≫ f, ?_, fun P s h₁ h₂ => ?_⟩
  · rw [Category.assoc, hf, hat, pullback.lift_snd_assoc, Category.assoc, schemes_curves_eq_lem_2628]
  · obtain rfl : s = coeffSumDef_2 (g • g⁻¹ • P) := pullback.hom_ext
      (by rw [h₁, smul_inv_smul, coeffSumDef_2, pullback.lift_fst]) (by rw [h₂, coeffSumDef_2, pullback.lift_snd])
    rw [← Category.assoc, schemes_curves_eq_lem_2870, Category.assoc,
      ← h _ (coeffSumDef_2 (g⁻¹ • P)) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)]
    rfl

theorem convex_measure_exists_lem_112 {Ω : Type} [Field Ω] (B : SchemesCurvesNs602 K) (m : Spec (.of Ω) ⟶ B.X.left) :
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

theorem schemes_curves_mem_lem_400 {R : Type} [CommRing R] [Algebra K R] (c : R ⊗[K] AlgebraicNumbers) : ∃ S : Finset AlgebraicNumbers,
    ∀ σ : R ⊗[K] AlgebraicNumbers →+* R ⊗[K] AlgebraicNumbers, (∀ r : R, σ (r ⊗ₜ 1) = r ⊗ₜ 1) →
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

theorem schemes_curves_prop_lem_1392 (A : SchemesCurvesNs602 K) :
    IsIntegral (pullback A.X.hom (specMap (algebraMap K AlgebraicNumbers))) :=
  have : IsLocallyNoetherian (pullback A.X.hom (specMap (algebraMap K AlgebraicNumbers))) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd _ _)
  GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd _ _)

theorem mvpoly_poly_eq_zero_lem_108 (A : SchemesCurvesNs602 K) : ∃ (Ω : Type) (_ : Field Ω)
    (η : Spec (.of Ω) ⟶ pullback A.X.hom (specMap (algebraMap K AlgebraicNumbers))) (_ : IsDominant η)
    (σ : CoreArithmeticNs92 K → Ω →+* Ω), (∀ g, specMap (σ g) ≫ η = η ≫ hat A g) ∧
      ∀ x : Ω, ∃ S : Finset AlgebraicNumbers, ∀ g : CoreArithmeticNs92 K, (∀ z ∈ S, g.1 z = z) → σ g x = x := by
  classical
  obtain ⟨R, j, _, a, b, -, hb, -⟩ := convex_measure_exists_lem_112 A (0 : CoreArithmeticNs1034 A).artinGaloisDef_16
  let _ : Algebra K R := b.hom.toAlgebra
  have := schemes_curves_prop_lem_1392 A
  have : Nontrivial (R ⊗[K] AlgebraicNumbers) := by
    have : Nontrivial R := a.hom.domain_nontrivial
    exact Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left K R AlgebraicNumbers
      (algebraMap K AlgebraicNumbers).injective
  let k : Spec (.of (R ⊗[K] AlgebraicNumbers)) ⟶ pullback A.X.hom (specMap (algebraMap K AlgebraicNumbers)) :=
    (pullbackSpecIso K R AlgebraicNumbers).inv ≫ pullback.map _ _ _ _ j (𝟙 _) (𝟙 _)
      ((Category.comp_id _).trans hb) (by simp)
  have linear_recurrence_eq_lem_486 : k ≫ pullback.fst _ _ = specMap Algebra.TensorProduct.includeLeftRingHom ≫ j := by
    rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullbackSpecIso_inv_fst]
  have linear_recurrence_eq_lem_500 : k ≫ pullback.snd _ _ =
      specMap (Algebra.TensorProduct.includeRight (R := K) (A := R) (B := AlgebraicNumbers)).toRingHom := by
    rw [Category.assoc, pullback.lift_snd, Category.comp_id, pullbackSpecIso_inv_snd]
    rfl
  have : IsOpenImmersion k := inferInstance
  have : IsDomain (R ⊗[K] AlgebraicNumbers) :=
    (affine_isIntegral_iff (.of (R ⊗[K] AlgebraicNumbers))).1 (isIntegral_of_isOpenImmersion k)
  have : IsDominant k := ⟨k.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have inj := IsFractionRing.injective (R ⊗[K] AlgebraicNumbers) (FractionRing (R ⊗[K] AlgebraicNumbers))
  have : IsDominant (specMap (algebraMap (R ⊗[K] AlgebraicNumbers) (FractionRing (R ⊗[K] AlgebraicNumbers)))) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2 
      (((RingHom.injective_iff_ker_eq_bot _).1 inj).trans_le bot_le)⟩
  let t : CoreArithmeticNs92 K → R ⊗[K] AlgebraicNumbers ≃+* R ⊗[K] AlgebraicNumbers := fun g => (Algebra.TensorProduct.congr
    (AlgEquiv.refl (R := K) (A₁ := R)) 
      ({ g.1 with commutes' := fun z => g.2 z z.2 } : AlgebraicNumbers ≃ₐ[K] AlgebraicNumbers)).toRingEquiv
  have ht : ∀ g (r : R) (z : AlgebraicNumbers), t g (r ⊗ₜ z) = r ⊗ₜ g.1 z := fun _ _ _ => rfl
  let σ : CoreArithmeticNs92 K → FractionRing (R ⊗[K] AlgebraicNumbers) →+* FractionRing (R ⊗[K] AlgebraicNumbers) := fun g =>
    (IsFractionRing.ringEquivOfRingEquiv (t g) : FractionRing (R ⊗[K] AlgebraicNumbers) ≃+* _).toRingHom
  have hσ : ∀ g c, σ g (algebraMap (R ⊗[K] AlgebraicNumbers) _ c) = algebraMap (R ⊗[K] AlgebraicNumbers) _ (t g c) :=
    fun g c => IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _
  refine ⟨FractionRing (R ⊗[K] AlgebraicNumbers), inferInstance, specMap (algebraMap _ _) ≫ k, inferInstance, σ,
    fun g => pullback.hom_ext ?_ ?_, fun x => ?_⟩
  · simp only [Category.assoc, hat, pullback.lift_fst, linear_recurrence_eq_lem_486]
    simp only [← Category.assoc, SchemesCurvesNs34.schemes_curves_eq_lem_1962]
    congr 2
    exact RingHom.ext fun r => (hσ g (r ⊗ₜ 1)).trans (by rw [ht, map_one]; rfl)
  · simp only [Category.assoc, hat, pullback.lift_snd, linear_recurrence_eq_lem_500, reassoc_of% linear_recurrence_eq_lem_500, SchemesCurvesNs34.schemes_curves_eq_lem_1962]
    congr 1
    exact RingHom.ext fun z => hσ g (1 ⊗ₜ z)
  · obtain ⟨c, d, -, rfl⟩ := IsFractionRing.div_surjective (A := R ⊗[K] AlgebraicNumbers) x
    obtain ⟨S, hS⟩ := schemes_curves_mem_lem_400 c
    obtain ⟨T, hT⟩ := schemes_curves_mem_lem_400 d
    refine ⟨S ∪ T, fun g hg => ?_⟩
    have e1 : ∀ r : R, t g (r ⊗ₜ 1) = r ⊗ₜ 1 := fun r => by rw [ht, map_one]
    have e2 : ∀ z ∈ S ∪ T, t g (1 ⊗ₜ z) = 1 ⊗ₜ z := fun z hz => by rw [ht, hg z hz]
    rw [map_div₀, hσ, hσ]
    exact congrArg₂ (fun u v => algebraMap _ _ u / algebraMap _ _ v)
      (hS (t g).toRingHom e1 fun z hz => e2 z (by simp [hz]))
      (hT (t g).toRingHom e1 fun z hz => e2 z (by simp [hz]))

theorem schemes_curves_mem_lem_242 {φ : CoreArithmeticNs1034 A →+ CoreArithmeticNs1034 B} (h : SchemesCurvesNs918 φ) : ∃ S : Finset AlgebraicNumbers, ∀ g : CoreArithmeticNs92 K,
    (∀ z ∈ S, g.1 z = z) → ∀ P, φ (g • P) = g • φ P := by
  classical
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨Ω, _, η, _, σ, h1, h2⟩ := mvpoly_poly_eq_zero_lem_108 A
  obtain ⟨R, j, _, a, b, ha, hb, hft⟩ := convex_measure_exists_lem_112 B (η ≫ f)
  let _ : Algebra K R := b.hom.toAlgebra
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := K) (A := R) (self := hft)
  choose S hS using h2
  refine ⟨T.biUnion fun r => S (a r), fun g hg P => ArtinGaloisNs1088.ext ?_⟩
  have matrix_linear_eventually_lem_124 : (hat A g ≫ f) ≫ B.X.hom = f ≫ B.X.hom := by
    rw [Category.assoc, hf, hat, pullback.lift_snd_assoc, Category.assoc, schemes_curves_eq_lem_2628]
  have e0 : b ≫ a ≫ CommRingCat.ofHom (σ g) = b ≫ a := by
    apply Spec.map_injective
    simp only [Spec.map_comp, Category.assoc, hb, reassoc_of% ha]
    rw [reassoc_of% h1 g, ← Category.assoc (hat A g), matrix_linear_eventually_lem_124]
  have e1 : a ≫ CommRingCat.ofHom (σ g) = a := by
    ext z
    have hz : z ∈ Algebra.adjoin K (T : Set R) := hT ▸ trivial
    show σ g (a z) = a z
    induction hz using Algebra.adjoin_induction with
    | mem y hy => exact hS _ g fun w hw => hg w (Finset.mem_biUnion.2 ⟨y, hy, hw⟩)
    | algebraMap y => exact congrArg (fun f : CommRingCat.of K ⟶ .of Ω => f y) e0
    | add y y' _ _ h h' => rw [map_add, map_add, h, h']
    | mul y y' _ _ h h' => rw [map_mul, map_mul, h, h']
  have := schemes_curves_prop_lem_1392 A
  have e2 : hat A g ≫ f = f := ext_of_isDominant_of_isSeparated B.X.hom matrix_linear_eventually_lem_124 η (by
    rw [← reassoc_of% h1 g, ← ha, ← Category.assoc, ← Spec.map_comp, e1])
  show _ = specMap (g.1 : AlgebraicNumbers →+* AlgebraicNumbers) ≫ (φ P).artinGaloisDef_16
  rw [h P (coeffSumDef_2 P) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _),
    h _ (coeffSumDef_2 (g • P)) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _), ← Category.assoc,
    ← schemes_curves_eq_lem_2870, Category.assoc, e2]

end SchemesCurvesNs36.SchemesCurvesNs582
