import Proofs.CoreArithmetic.CoreArithmeticUnitPart3
import Proofs.SchemesCurves.SchemesCurvesNs36PointsSchemesCurvesNs918
import Proofs.PolynomialRings.SchemesCurvesNs536PolynomialRings1264
import Proofs.ArtinGalois.KArtinGaloisEqPart3
import Proofs.PolynomialRings.KConvexMeasureEq
import Proofs.SchemesCurves.SchemesCurvesNs36SchemesCurvesExists
import Proofs.SchemesCurves.SchemesCurvesNs36SchemesCurvesEq
import Proofs.SchemesCurves.ArtinGaloisNs1956AddSchemesCurvesEq
import Proofs.SchemesCurves.SchemesCurvesNs450SchemesCurvesEq
import Proofs.ArtinGalois.CoreArithmeticNs2384ArtinGalois258
import Proofs.SchemesCurves.ArtinGaloisNs1956AddPolynomialRingsExists

namespace SchemesCurvesNs36

open ArtinGaloisNs790 CategoryTheory AlgebraicGeometry Limits MonObj MonoidalCategory CartesianMonoidalCategory
namespace TensorLiouvilleNs146

variable {K : AlgClosureLoc10}

theorem schemes_curves_eq_lem_2112 (L : Type) [Field L] [Algebra K L] : IsReduced (TensorProduct K L AlgebraicNumbers) := by
  refine IsReduced.tensorProduct_of_flat_of_forall_fg fun B hB => ?_
  have := (Subalgebra.fg_iff_finiteType B).1 hB
  let _ : Field B := (Subalgebra.isField_of_algebraic B).toField
  have : Algebra.IsAlgebraic K B := .of_injective B.val Subtype.val_injective
  have : Algebra.FormallyUnramified K B := .of_isSeparable K B
  exact Algebra.FormallyUnramified.isReduced_of_field L _

instance : GeometricallyReduced (specMap (algebraMap K AlgebraicNumbers)) := by
  refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.2 fun L _ _ => ?_⟩
  have := schemes_curves_eq_lem_2112 (K := K) L
  exact isReduced_of_isOpenImmersion (pullbackSymmetry _ _ ≪≫ pullbackSpecIso K L AlgebraicNumbers).hom

instance : Flat (specMap (algebraMap K AlgebraicNumbers)) := inferInstance

instance : Surjective (specMap (algebraMap K AlgebraicNumbers)) := inferInstance

theorem polynomial_rings_eq_lem_1838 {Ω : Type} [Field Ω] {e e' : AlgebraicNumbers →+* Ω}
    (h : e.comp (algebraMap K AlgebraicNumbers) = e'.comp (algebraMap K AlgebraicNumbers)) :
    ∃ g : CoreArithmeticNs92 K, e.comp (g.1 : AlgebraicNumbers →+* AlgebraicNumbers) = e' := by
  let _ : Algebra AlgebraicNumbers Ω := e.toAlgebra
  let φ : AlgebraicNumbers →ₐ[K] Ω := ⟨e', fun x => (RingHom.congr_fun h x).symm⟩
  exact ⟨⟨(φ.restrictNormal' AlgebraicNumbers).toRingEquiv, fun z hz => (φ.restrictNormal' AlgebraicNumbers).commutes ⟨z, hz⟩⟩,
    RingHom.ext fun x => φ.restrictNormal_commutes AlgebraicNumbers x⟩

variable {A B : SchemesCurvesNs602 K} {φ : CoreArithmeticNs1034 A →+ CoreArithmeticNs1034 B}

theorem schemes_curves_eq_lem_2960 (h : SchemesCurvesStruct148 φ) (g : CoreArithmeticNs92 K) : ArtinGaloisNs1956.absDef_436 A g ≫ ArtinGaloisNs1956.artinGaloisDef_16 h.alg = ArtinGaloisNs1956.artinGaloisDef_16 h.alg :=
  ArtinGaloisNs1956.schemes_curves_eq_lem_3946 ((ArtinGaloisNs1956.schemes_curves_eq_lem_3762 h.alg rfl).trans (ArtinGaloisNs1956.schemes_curves_eq_lem_3386 h.alg).symm) fun P => by
    rw [← smul_inv_smul g P, ArtinGaloisNs1956.schemes_curves_eq_lem_1278 h.alg rfl, ArtinGaloisNs1956.schemes_curves_eq_lem_3652, smul_inv_smul, ← h.smul,
      smul_inv_smul]

theorem core_arithmetic_eq_of_disjoint_lem (h : SchemesCurvesStruct148 φ) {Ω : Type} [Field Ω] {a b : Spec (.of Ω) ⟶ ArtinGaloisNs1956.IsPolynomialRingsExistsPred102 A}
    (e : a ≫ pullback.fst _ _ = b ≫ pullback.fst _ _) : a ≫ ArtinGaloisNs1956.artinGaloisDef_16 h.alg = b ≫ ArtinGaloisNs1956.artinGaloisDef_16 h.alg := by
  obtain ⟨⟨e₁⟩, h₁⟩ := Spec.map_surjective (a ≫ pullback.snd _ _)
  obtain ⟨⟨e₂⟩, h₂⟩ := Spec.map_surjective (b ≫ pullback.snd _ _)
  change specMap e₁ = _ at h₁
  change specMap e₂ = _ at h₂
  obtain ⟨g, rfl⟩ := polynomial_rings_eq_lem_1838 (K := K) (e := e₁) (e' := e₂) (by
    have : specMap (e₁.comp (algebraMap K AlgebraicNumbers)) = specMap (e₂.comp (algebraMap K AlgebraicNumbers)) := by
      rw [← SchemesCurvesNs34.schemes_curves_eq_lem_1962, ← SchemesCurvesNs34.schemes_curves_eq_lem_1962, h₁, h₂, Category.assoc, Category.assoc,
        ← pullback.condition, reassoc_of% e]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective this))
  have : b = a ≫ ArtinGaloisNs1956.absDef_436 A g := pullback.hom_ext
    (by rw [ArtinGaloisNs1956.absDef_436, Category.assoc, pullback.lift_fst, e])
    (by rw [ArtinGaloisNs1956.absDef_436, Category.assoc, pullback.lift_snd, ← h₂, ← Category.assoc, ← h₁,
      SchemesCurvesNs34.schemes_curves_eq_lem_1962])
  rw [this, Category.assoc, schemes_curves_eq_lem_2960 h]

theorem inj_eq_of_mvpoly_poly_lem {u v : A.X ⟶ B.X} (h : ∀ P : CoreArithmeticNs1034 A, P.hom ≫ u = P.hom ≫ v) : u = v := by
  apply Over.OverMorphism.ext
  rw [← cancel_epi (pullback.fst A.X.hom (specMap (algebraMap K AlgebraicNumbers)))]
  refine ArtinGaloisNs1956.schemes_curves_eq_lem_3946 (by rw [Category.assoc, Category.assoc, Over.w, Over.w]) fun P => ?_
  rw [ArtinGaloisNs1956.schemes_curves_eq_lem_216_assoc, ArtinGaloisNs1956.schemes_curves_eq_lem_216_assoc]
  exact congrArg CommaMorphism.left (h P)

theorem schemes_curves_eq_lem_1538 (h : SchemesCurvesStruct148 φ) : ∃ f : A.X ⟶ B.X, ∀ P, (φ P).hom = P.hom ≫ f := by
  let p := pullback.fst A.X.hom (specMap (algebraMap K AlgebraicNumbers))
  have : IsLocallyNoetherian (ArtinGaloisNs1956.IsPolynomialRingsExistsPred102 A) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd A.X.hom (specMap (algebraMap K AlgebraicNumbers)))
  have k : pullback.fst p p ≫ ArtinGaloisNs1956.artinGaloisDef_16 h.alg = pullback.snd p p ≫ ArtinGaloisNs1956.artinGaloisDef_16 h.alg :=
    ext_of_fromSpecResidueField_eq _ _ B.X.hom Set.univ dense_univ
      (fun x _ => by
        rw [← Category.assoc, ← Category.assoc]
        exact core_arithmetic_eq_of_disjoint_lem h (Ω := (pullback p p).residueField x) (by
          rw [Category.assoc, Category.assoc, pullback.condition]))
      (by rw [Category.assoc, Category.assoc, ArtinGaloisNs1956.schemes_curves_eq_lem_3386, ← pullback.condition,
        pullback.condition_assoc])
  let f := EffectiveEpi.desc p (ArtinGaloisNs1956.artinGaloisDef_16 h.alg) fun a b e => by
    rw [← pullback.lift_fst a b e, Category.assoc, k, pullback.lift_snd_assoc]
  have hf : p ≫ f = ArtinGaloisNs1956.artinGaloisDef_16 h.alg := EffectiveEpi.fac _ _ _
  refine ⟨Over.homMk f (by rw [← cancel_epi p, reassoc_of% hf, ArtinGaloisNs1956.schemes_curves_eq_lem_3386, pullback.condition]),
    fun P => Over.OverMorphism.ext ?_⟩
  change (φ P).artinGaloisDef_16 = P.artinGaloisDef_16 ≫ f
  rw [← ArtinGaloisNs1956.schemes_curves_eq_lem_3652 h.alg, ← hf, ArtinGaloisNs1956.schemes_curves_eq_lem_216_assoc]

end TensorLiouvilleNs146

end SchemesCurvesNs36
