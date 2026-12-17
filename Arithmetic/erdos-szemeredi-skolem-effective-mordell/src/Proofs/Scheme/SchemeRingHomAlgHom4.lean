import Proofs.General.AuxModule4
import Proofs.Scheme.SchemeNumberFieldAlgHom
import Proofs.MvPolynomial.MvpolyPolyRingHom37
import Proofs.IntermediateField.IntermediateFieldMvpolyLocalizationNonempty
import Proofs.MvPolynomial.MvpolyRingHomComplexEq3
import Proofs.NumberField.NumberFieldRingHomComplex
import Proofs.Matrix.MatrixFilter
import Proofs.Scheme.SchemeRingHomAlgHomEq2
import Proofs.Scheme.SchemeMatrixSubmoduleEq
import Proofs.Galois.GaloisAlgHomPrime
import Proofs.Scheme.SchemeRingHomAlgHom5

namespace AuxNs372

open AuxNs1944 CategoryTheory AlgebraicGeometry Limits MonObj MonoidalCategory CartesianMonoidalCategory
namespace aux_sym_7606

variable {K : AuxStruct297}

theorem aux_lem_17157 (L : Type) [Field L] [Algebra K L] : IsReduced (TensorProduct K L aux_sym_4014) := by
  refine IsReduced.tensorProduct_of_flat_of_forall_fg fun B hB => ?_
  have := (Subalgebra.fg_iff_finiteType B).1 hB
  let _ : Field B := (Subalgebra.isField_of_algebraic B).toField
  have : Algebra.IsAlgebraic K B := .of_injective B.val Subtype.val_injective
  have : Algebra.FormallyUnramified K B := .of_isSeparable K B
  exact Algebra.FormallyUnramified.isReduced_of_field L _

instance : GeometricallyReduced (schemeRingHomDef_27 (algebraMap K aux_sym_4014)) := by
  refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.2 fun L _ _ => ?_⟩
  have := aux_lem_17157 (K := K) L
  exact isReduced_of_isOpenImmersion (pullbackSymmetry _ _ ≪≫ pullbackSpecIso K L aux_sym_4014).hom

instance : Flat (schemeRingHomDef_27 (algebraMap K aux_sym_4014)) := inferInstance

instance : Surjective (schemeRingHomDef_27 (algebraMap K aux_sym_4014)) := inferInstance

theorem aux_eq_lem_4319 {Ω : Type} [Field Ω] {e e' : aux_sym_4014 →+* Ω}
    (h : e.comp (algebraMap K aux_sym_4014) = e'.comp (algebraMap K aux_sym_4014)) :
    ∃ g : AuxNs181 K, e.comp (g.1 : aux_sym_4014 →+* aux_sym_4014) = e' := by
  let _ : Algebra aux_sym_4014 Ω := e.toAlgebra
  let φ : aux_sym_4014 →ₐ[K] Ω := ⟨e', fun x => (RingHom.congr_fun h x).symm⟩
  exact ⟨⟨(φ.restrictNormal' aux_sym_4014).toRingEquiv, fun z hz => (φ.restrictNormal' aux_sym_4014).commutes ⟨z, hz⟩⟩,
    RingHom.ext fun x => φ.restrictNormal_commutes aux_sym_4014 x⟩

variable {A B : AuxNs4256 K} {φ : AuxStruct92 A →+ AuxStruct92 B}

theorem aux_eq_lem_12044 (h : AuxStruct189 φ) (g : AuxNs181 K) : aux_sym_6736.aux_sym_8248 A g ≫ aux_sym_6736.aux_decl_92 h.alg = aux_sym_6736.aux_decl_92 h.alg :=
  aux_sym_6736.aux_lem_32278 ((aux_sym_6736.alg_hom_eq_lem_385 h.alg rfl).trans (aux_sym_6736.alg_hom_eq_lem_343 h.alg).symm) fun P => by
    rw [← smul_inv_smul g P, aux_sym_6736.ring_hom_eq_lem_42 h.alg rfl, aux_sym_6736.ring_hom_eq_lem_92, smul_inv_smul, ← h.smul,
      smul_inv_smul]

theorem aux_decl_353 (h : AuxStruct189 φ) {Ω : Type} [Field Ω] {a b : Spec (.of Ω) ⟶ aux_sym_6736.aux_sym_2528 A}
    (e : a ≫ pullback.fst _ _ = b ≫ pullback.fst _ _) : a ≫ aux_sym_6736.aux_decl_92 h.alg = b ≫ aux_sym_6736.aux_decl_92 h.alg := by
  obtain ⟨⟨e₁⟩, h₁⟩ := Spec.map_surjective (a ≫ pullback.snd _ _)
  obtain ⟨⟨e₂⟩, h₂⟩ := Spec.map_surjective (b ≫ pullback.snd _ _)
  change schemeRingHomDef_27 e₁ = _ at h₁
  change schemeRingHomDef_27 e₂ = _ at h₂
  obtain ⟨g, rfl⟩ := aux_eq_lem_4319 (K := K) (e := e₁) (e' := e₂) (by
    have : schemeRingHomDef_27 (e₁.comp (algebraMap K aux_sym_4014)) = schemeRingHomDef_27 (e₂.comp (algebraMap K aux_sym_4014)) := by
      rw [← AuxNs335.aux_eq_lem_7905, ← AuxNs335.aux_eq_lem_7905, h₁, h₂, Category.assoc, Category.assoc,
        ← pullback.condition, reassoc_of% e]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective this))
  have : b = a ≫ aux_sym_6736.aux_sym_8248 A g := pullback.hom_ext
    (by rw [aux_sym_6736.aux_sym_8248, Category.assoc, pullback.lift_fst, e])
    (by rw [aux_sym_6736.aux_sym_8248, Category.assoc, pullback.lift_snd, ← h₂, ← Category.assoc, ← h₁,
      AuxNs335.aux_eq_lem_7905])
  rw [this, Category.assoc, aux_eq_lem_12044 h]

theorem aux_eq_lem_244 {u v : A.X ⟶ B.X} (h : ∀ P : AuxStruct92 A, P.hom ≫ u = P.hom ≫ v) : u = v := by
  apply Over.OverMorphism.ext
  rw [← cancel_epi (pullback.fst A.X.hom (schemeRingHomDef_27 (algebraMap K aux_sym_4014)))]
  refine aux_sym_6736.aux_lem_32278 (by rw [Category.assoc, Category.assoc, Over.w, Over.w]) fun P => ?_
  rw [aux_sym_6736.eq_of_ring_hom_alg_hom_lem_6_assoc, aux_sym_6736.eq_of_ring_hom_alg_hom_lem_6_assoc]
  exact congrArg CommaMorphism.left (h P)

theorem aux_eq_lem_6249 (h : AuxStruct189 φ) : ∃ f : A.X ⟶ B.X, ∀ P, (φ P).hom = P.hom ≫ f := by
  let p := pullback.fst A.X.hom (schemeRingHomDef_27 (algebraMap K aux_sym_4014))
  have : IsLocallyNoetherian (aux_sym_6736.aux_sym_2528 A) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd A.X.hom (schemeRingHomDef_27 (algebraMap K aux_sym_4014)))
  have k : pullback.fst p p ≫ aux_sym_6736.aux_decl_92 h.alg = pullback.snd p p ≫ aux_sym_6736.aux_decl_92 h.alg :=
    ext_of_fromSpecResidueField_eq _ _ B.X.hom Set.univ dense_univ
      (fun x _ => by
        rw [← Category.assoc, ← Category.assoc]
        exact aux_decl_353 h (Ω := (pullback p p).residueField x) (by
          rw [Category.assoc, Category.assoc, pullback.condition]))
      (by rw [Category.assoc, Category.assoc, aux_sym_6736.alg_hom_eq_lem_343, ← pullback.condition,
        pullback.condition_assoc])
  let f := EffectiveEpi.desc p (aux_sym_6736.aux_decl_92 h.alg) fun a b e => by
    rw [← pullback.lift_fst a b e, Category.assoc, k, pullback.lift_snd_assoc]
  have hf : p ≫ f = aux_sym_6736.aux_decl_92 h.alg := EffectiveEpi.fac _ _ _
  refine ⟨Over.homMk f (by rw [← cancel_epi p, reassoc_of% hf, aux_sym_6736.alg_hom_eq_lem_343, pullback.condition]),
    fun P => Over.OverMorphism.ext ?_⟩
  change (φ P).aux_decl_92 = P.aux_decl_92 ≫ f
  rw [← aux_sym_6736.ring_hom_eq_lem_92 h.alg, ← hf, aux_sym_6736.eq_of_ring_hom_alg_hom_lem_6_assoc]

end aux_sym_7606

end AuxNs372
