import Proofs.SchemesCurves.AbelianSettingMvpolyPolyMem
import Proofs.SchemesCurves.AbelianSettingIdealSchemeStruct50
import Proofs.SchemesCurves.AbelianSettingSchemesCurvesExists

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial Corollaries.LogCotangent

noncomputable section

namespace AbelianVariety

variable {K : Ground} (A : AbelianVariety K)

instance h_step_hyp_16094 : IsCommMonObj A.X :=
  haveI := A.proper
  haveI := A.integral
  isCommMonObj_of_isProper_of_geometricallyIntegral A.X

variable {A} {R S T : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

def specOver (f : R →ₐ[K] S) :
    Over.mk (specMap (algebraMap K S)) ⟶ Over.mk (specMap (algebraMap K R)) :=
  Over.homMk (specMap (f : R →+* S)) (by
    simp only [Over.mk_hom, specMap]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap])

theorem schemes_curves_eq_lem_1606 : specOver (AlgHom.id K R) = 𝟙 _ := by
  ext1
  simp [specOver, specMap]

theorem schemes_curves_eq_lem_1722 (f : R →ₐ[K] S) (f' : S →ₐ[K] T) :
    specOver (f'.comp f) = specOver f' ≫ specOver f := by
  ext1
  simp [specOver, specMap, ← Spec.map_comp]
  rfl

def schemesCurvesDef_512 (f : R →ₐ[K] S) : A.CoreArithmeticNs62 (algebraMap K R) →* A.CoreArithmeticNs62 (algebraMap K S) where
  toFun P := specOver f ≫ P
  map_one' := MonObj.comp_one _
  map_mul' P Q := MonObj.comp_mul _ _ _

end AbelianVariety

open AbelianVariety

variable {K : Ground} {A : AbelianVariety K} {r : ℕ} (c : A.WittSubspaceNs1084 (r + 1)) {n : ℕ}
  (ρ : Fin n → MvPolynomial (Fin (r + 1)) K)

def schemesCurvesDef_48 (core_arithmetic_eq_lem_15176 : ∀ i k, c.mvpolyPolyDef_444 k (ρ i) = 0)
    (hk : ∀ k q, c.mvpolyPolyDef_444 k q = 0 → ∀ (R : Type) [CommRing R] [Algebra K R] (x : Fin (r + 1) → R), x k = 1 →
        (∀ i, aeval x (ρ i) = 0) → aeval x q = 0) : PolynomialRingsNs1094 ρ where
  ArtinGaloisNs1088 R _ _ := Additive (A.CoreArithmeticNs62 (algebraMap K R))
  group R _ _ := inferInstance
  map f := (schemesCurvesDef_512 f).toAdditive
  map_id P := by
    change specOver (AlgHom.id K _) ≫ Additive.toMul P = Additive.toMul P
    rw [schemes_curves_eq_lem_1606, Category.id_comp]
  map_map f f' P := by
    change specOver f' ≫ specOver f ≫ Additive.toMul P = specOver (f'.comp f) ≫ Additive.toMul P
    rw [schemes_curves_eq_lem_1722, Category.assoc]
  ArtinGaloisNs1958 P j x := ⊤ ≤ P.toMul.left ⁻¹ᵁ c.domain j ∧ ∀ i, x i = value_2 P.toMul.left _ (c.ratio j i)
  IsChart _ := True
  schemes_curves_mem_lem_198 _ := trivial
  matrix_linear_iff_lem_538 := by
    rintro R _ _ P j x ⟨hP, hx⟩
    have hx' : x = fun i => value_2 P.toMul.left _ (c.ratio j i) := funext hx
    subst hx'
    refine ⟨c.schemes_curves_iff_lem_110 hP, fun i => ?_⟩
    rw [aeval_def, ← c.schemes_curves_eq_of_mvpoly_poly_lem_48 _ hP, core_arithmetic_eq_lem_15176, schemes_curves_le_lem_78 hP, map_zero]
  schemes_curves_exists_lem_120 := by
    intro R _ _ j x _ hxj hρ
    have surj := c.surj_eq_lem_8 j
    let φ := (c.mvpolyPolyDef_444 j).liftOfRightInverse _ (Function.rightInverse_surjInv surj)
      ⟨(aeval x).toRingHom, fun q hq => hk j q hq R x hxj hρ⟩
    have hφ : ∀ q, φ (c.mvpolyPolyDef_444 j q) = aeval x q := fun q =>
      RingHom.liftOfRightInverse_comp_apply _ _ _ _ q
    have hc : φ.comp (c.const j) = algebraMap K R := by
      ext a
      have := hφ (C a)
      simp only [AbelianVariety.WittSubspaceNs1084.mvpolyPolyDef_444, coe_eval₂Hom, eval₂_C, aeval_C] at this
      exact this
    obtain ⟨P, hP, zmodDef_48⟩ := c.mvpoly_poly_ne_zero_lem_8 φ hc
    refine ⟨Additive.ofMul P, hP, fun i => ?_⟩
    change x i = value_2 P.left _ (c.ratio j i)
    rw [zmodDef_48]
    have := hφ (X i)
    simp only [AbelianVariety.WittSubspaceNs1084.mvpolyPolyDef_444, coe_eval₂Hom, eval₂_X, aeval_X] at this
    exact this.symm
  ext := by
    rintro R _ _ P Q j x ⟨hP, hx⟩ ⟨hQ, hy⟩
    exact c.polynomial_rings_eq_of_mvpoly_poly_lem_744 hP hQ fun i => (hx i).symm.trans (hy i)
  prop_fld_2234 := by
    rintro R _ _ P i j x y ⟨h_step_hyp_54458, hx⟩ ⟨hPi, hy⟩
    funext l
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hx l, hx i, hy l]
    exact c.ratio_mul R _ i j l hPi h_step_hyp_54458
  smul := by
    rintro R _ _ P i j x u - ⟨hP, hx⟩ hu
    have hi : ⊤ ≤ P.toMul.left ⁻¹ᵁ c.domain i :=
      (c.schemes_curves_iff_lem_68 hP i).2 (hx i ▸ ⟨⟨x i, u, by rw [mul_comm]; exact hu, hu⟩, rfl⟩)
    refine ⟨hi, fun l => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hx l, c.ratio_mul R _ i j l hi hP, ← _root_.mul_assoc, ← hx i, hu, _root_.one_mul]
  abelian_heights_iff_lem_144 := by
    rintro R S _ _ _ _ f P j x ⟨hP, hx⟩
    obtain ⟨h', hv'⟩ := schemes_curves_le_lem_460 hP (f : R →+* S)
    refine ⟨h', fun l => ?_⟩
    change f (x l) = value_2 (specMap (f : R →+* S) ≫ P.toMul.left) _ _
    rw [hx l]
    exact (hv' _).symm
  cover := by
    intro L _ _ P
    have : Subsingleton (Spec (.of L)) := inferInstanceAs (Subsingleton (PrimeSpectrum L))
    obtain ⟨x₀⟩ : Nonempty (Spec (.of L)) := inferInstanceAs (Nonempty (PrimeSpectrum L))
    have hy : P.toMul.left x₀ ∈ (⨆ j, c.domain j) := by rw [c.cover]; trivial
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 hy
    exact ⟨j, _, fun x _ => Subsingleton.elim x₀ x ▸ hj, fun _ => rfl⟩
  isOpen := by
    intro R _ _ P j
    obtain ⟨I, hI⟩ := IdealSchemeStruct50 P.toMul.left (c.domain j)
    refine ⟨I, fun S _ _ f => ?_⟩
    exact Iff.trans ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, fun _ => rfl⟩⟩ (hI S (f : R →+* S))

theorem schemes_curves_eq_lem_958 : SchemesCurvesNs398 := by
  intro K A r c
  obtain ⟨n, ρ, hh, core_arithmetic_eq_lem_15176, hk⟩ := mvpoly_poly_exists_lem_122 c
  refine ⟨n, ρ, schemesCurvesDef_48 c ρ core_arithmetic_eq_lem_15176 hk, AddEquiv.refl _, hh, fun _ => trivial, fun P y => ?_⟩
  constructor
  · rintro ⟨j, hj, hP, hy⟩
    refine ⟨j, hP, Ne.isUnit hj, fun i => ?_⟩
    have : (y j)⁻¹ * y i = value_2 P.left _ (c.ratio j i) := hy i
    rw [← this, ← _root_.mul_assoc, mul_inv_cancel₀ hj, _root_.one_mul]
  · rintro ⟨j, hP, hu, hy⟩
    refine ⟨j, hu.ne_zero, hP, fun i => ?_⟩
    change (y j)⁻¹ * y i = value_2 P.left _ (c.ratio j i)
    rw [hy i, ← _root_.mul_assoc, inv_mul_cancel₀ hu.ne_zero, _root_.one_mul]

end

end AbelianSetting
