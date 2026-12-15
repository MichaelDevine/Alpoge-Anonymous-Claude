import Proofs.SchemesCurves.SchemesCurvesNs232MvpolyPolyExists
import Proofs.SchemesCurves.AbelianSettingSpecOver
import Proofs.SchemesCurves.AbelianSettingMatrixLinearNe

namespace AbelianSetting.SchemesCurvesNs232

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial Corollaries.LogCotangent AbelianVariety

noncomputable section

variable {K : Ground} (G : SchemesCurvesNs232 K)

instance h_step_hyp_16094 : IsCommMonObj G.X := G.comm

namespace SchemesCurvesNs930

abbrev ArtinGaloisNs1088 (R : Type) [CommRing R] [Algebra K R] : Type := Over.mk (specMap (algebraMap K R)) ⟶ G.X

variable {G} {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

def schemesCurvesDef_512 (f : R →ₐ[K] S) : ArtinGaloisNs1088 G R →* ArtinGaloisNs1088 G S where
  toFun P := specOver f ≫ P
  map_one' := MonObj.comp_one _
  map_mul' P Q := MonObj.comp_mul _ _ _

variable (G) in
def schemesCurvesDef_786 (R : Type) [CommRing R] [Algebra K R] : ArtinGaloisNs1088 G R →* G.base.CoreArithmeticNs62 (algebraMap K R) where
  toFun P := P ≫ G.proj.hom.hom
  map_one' := MonObj.one_comp _
  map_mul' P Q := MonObj.mul_comp _ _ _

theorem convex_measure_prop_lem_20 (P : G.base.CoreArithmeticNs62 (algebraMap K R)) :
    ∃ s : Set R, Ideal.span s = ⊤ ∧ ∀ f ∈ s, ∃ Q : ArtinGaloisNs1088 G (Localization.Away f),
      Q ≫ G.proj.hom.hom = specOver (IsScalarTower.toAlgHom K R (Localization.Away f)) ≫ P := by
  classical
  choose U sec hxU h_step_hyp_7254 using G.schemes_curves_prop_of_ideal_lem_288
  choose I hI using fun x => IdealSchemeStruct50 P.left (U x)
  refine ⟨⋃ x, (I x : Set R), ?_, fun f hf => ?_⟩
  · by_contra coeff_ne_zero_of_val_lem
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ coeff_ne_zero_of_val_lem
    letI : Field (R ⧸ M) := Ideal.Quotient.field M
    have : Subsingleton (Spec (.of (R ⧸ M))) := inferInstanceAs (Subsingleton (PrimeSpectrum (R ⧸ M)))
    obtain ⟨x₀⟩ : Nonempty (Spec (.of (R ⧸ M))) := inferInstanceAs (Nonempty (PrimeSpectrum (R ⧸ M)))
    have htop : ⊤ ≤ (specMap (Ideal.Quotient.mk M) ≫ P.left) ⁻¹ᵁ U ((specMap (Ideal.Quotient.mk M) ≫ P.left) x₀) := by
      intro y _
      rw [Subsingleton.elim y x₀]
      exact hxU _
    have h1 := (hI _ (R ⧸ M) (Ideal.Quotient.mk M)).1 htop
    have h2 : (I ((specMap (Ideal.Quotient.mk M) ≫ P.left) x₀) : Set R) ⊆ M := fun a ha =>
      hle (Ideal.subset_span (Set.mem_iUnion.2 ⟨_, ha⟩))
    have h3 := Ideal.map_mono (f := Ideal.Quotient.mk M) h2
    rw [Ideal.map_quotient_self, h1] at h3
    exact top_ne_bot (le_bot_iff.1 h3)
  · obtain ⟨x, hfx⟩ := Set.mem_iUnion.1 hf
    have htop : ⊤ ≤ (specMap (algebraMap R (Localization.Away f)) ≫ P.left) ⁻¹ᵁ U x :=
      (hI x _ (algebraMap R (Localization.Away f))).2 (Ideal.eq_top_of_isUnit_mem _
        (Ideal.mem_map_of_mem _ hfx) (IsLocalization.Away.algebraMap_isUnit f))
    have hrange : Set.range (specMap (algebraMap R (Localization.Away f)) ≫ P.left) ⊆ Set.range (U x).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨y, rfl⟩
      exact htop trivial
    have hgs : IsOpenImmersion.lift (U x).ι _ hrange ≫ sec x ≫ G.proj.hom.hom.left =
        specMap (algebraMap R (Localization.Away f)) ≫ P.left := by
      rw [h_step_hyp_7254, IsOpenImmersion.lift_fac]
    refine ⟨Over.homMk (IsOpenImmersion.lift (U x).ι _ hrange ≫ sec x) ?_, ?_⟩
    · simp only [Over.mk_hom]
      rw [← Over.w G.proj.hom.hom, Category.assoc, reassoc_of% hgs, Over.w P]
      simp only [Over.mk_hom, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
    · apply Over.OverMorphism.ext
      simp only [Over.comp_left, Over.homMk_left, specOver, Category.assoc, IsScalarTower.coe_toAlgHom]
      exact hgs

variable {r n : ℕ} (c : G.base.WittSubspaceNs1084 (r + 1)) (ρ : Fin n → MvPolynomial (Fin (r + 1)) K)
  (core_arithmetic_eq_lem_15176 : ∀ i k, c.mvpolyPolyDef_444 k (ρ i) = 0)
  (hk : ∀ k q, c.mvpolyPolyDef_444 k q = 0 → ∀ (R : Type) [CommRing R] [Algebra K R] (x : Fin (r + 1) → R), x k = 1 →
    (∀ i, aeval x (ρ i) = 0) → aeval x q = 0)

variable (G) in
def polynomialRingsDef_36 : PolynomialRingsNs1118 (schemesCurvesDef_48 c ρ core_arithmetic_eq_lem_15176 hk) G.t where
  ArtinGaloisNs1088 R _ _ := Additive (ArtinGaloisNs1088 G R)
  group R _ _ := inferInstance
  map f := (schemesCurvesDef_512 f).toAdditive
  map_id P := by
    change specOver (AlgHom.id K _) ≫ Additive.toMul P = Additive.toMul P
    rw [schemes_curves_eq_lem_1606, Category.id_comp]
  map_map f f' P := by
    change specOver f' ≫ specOver f ≫ Additive.toMul P = specOver (f'.comp f) ≫ Additive.toMul P
    rw [schemes_curves_eq_lem_1722, Category.assoc]
  proj := (schemesCurvesDef_786 G _).toAdditive
  proj_map f P := by
    change (specOver f ≫ Additive.toMul P) ≫ G.proj.hom.hom = specOver f ≫ Additive.toMul P ≫ G.proj.hom.hom
    rw [Category.assoc]
  convexMeasureDef_208 := (G.convexMeasureDef_208 _).toAdditive
  prop_fld_874 {R S} _ _ _ _ f u := by
    change specOver f ≫ G.convexMeasureDef_208 _ u = G.convexMeasureDef_208 _ fun j => Units.map (f : R →* S) (u j)
    have h := G.prop_fld_1644 (algebraMap K R) (f : R →+* S) u
    have key : ∀ i : K →+* S, i = algebraMap K S → ∀ v, (G.convexMeasureDef_208 i v).left = (G.convexMeasureDef_208 (algebraMap K S) v).left := by
      rintro _ rfl _
      rfl
    rw [key _ (AlgHom.comp_algebraMap f)] at h
    apply Over.OverMorphism.ext
    simp only [specOver, Over.comp_left, Over.homMk_left]
    exact h.symm
  inj_eq_fld {R} _ _ _ _ h := G.inj_eq_fld (algebraMap K R) h
  exact {R} _ _ P := (G.exact (algebraMap K R) (Additive.toMul P)).trans
    ⟨fun ⟨u, hu⟩ => ⟨.ofMul u, hu⟩, fun ⟨u, hu⟩ => ⟨u.toMul, hu⟩⟩
  lift P := by
    obtain ⟨s, hs, h⟩ := convex_measure_prop_lem_20 (Additive.toMul P)
    exact ⟨s, hs, fun f hf => (h f hf).imp fun Q hQ => hQ⟩

end SchemesCurvesNs930

open SchemesCurvesNs930 in
theorem schemes_curves_eq_lem_1494 : SchemesCurvesNs930 := by
  intro core_arithmetic_eq_lem_8948 K _ G
  obtain ⟨m, ⟨c⟩⟩ := core_arithmetic_eq_lem_8948 K G.base
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (AbelianSetting.SchemesCurvesNs818.matrix_linear_ne_zero_lem_18 c)
  obtain ⟨n, ρ, hh, core_arithmetic_eq_lem_15176, hk⟩ := mvpoly_poly_exists_lem_122 c
  exact ⟨r, n, ρ, schemesCurvesDef_48 c ρ core_arithmetic_eq_lem_15176 hk, polynomialRingsDef_36 G c ρ core_arithmetic_eq_lem_15176 hk, fun R _ _ => AddEquiv.refl _, hh,
    fun _ => trivial, fun R S _ _ _ _ f P => rfl⟩

end

end AbelianSetting.SchemesCurvesNs232
