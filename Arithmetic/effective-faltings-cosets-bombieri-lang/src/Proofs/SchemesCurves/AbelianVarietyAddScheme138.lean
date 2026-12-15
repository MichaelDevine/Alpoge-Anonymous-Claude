import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.ExtremalEpi
import Proofs.SchemesCurves.AbelianVarietySchemesCurvesNs526

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.AbelianVariety

open CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F : artinGaloisDef_1604} {A : SchemesCurvesPointsNs K} {B : SchemesCurvesPointsNs F}

noncomputable abbrev schemeDef_138 (A : SchemesCurvesPointsNs K) : Scheme.{0} :=
  pullback A.X.hom (schemesCurvesDef_794 (algebraMap K artinGaloisDef_782))

instance : IsIntegral (schemeDef_138 A) :=
  GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω'] {a : K →+* Ω} {b : F →+* Ω}

def schemesCurvesDef_162 (x : schemesCurvesDef_462 a ⟶ A.X) : SchemesCurvesPointsNs2 A a := Additive.ofMul x

theorem schemes_curves_eq_lem_238 (K : artinGaloisDef_1604) :
    (RingHom.id artinGaloisDef_782).comp (algebraMap K artinGaloisDef_782) = algebraMap K artinGaloisDef_782 := rfl

noncomputable def core_arithmetic_eq_lem_20738 (e : artinGaloisDef_782 →+* Ω) (ha : e.comp (algebraMap K artinGaloisDef_782) = a)
    (P : SchemesCurvesPointsNs2 A a) :
    Spec (.of Ω) ⟶ schemeDef_138 A :=
  pullback.lift P.schemesCurvesDef (schemesCurvesDef_794 e) (by
    rw [schemes_curves_eq_lem_78, schemes_curves_eq_lem_1108, ha])

@[reassoc] theorem schemes_curves_eq_lem_300 (e : artinGaloisDef_782 →+* Ω) (ha : e.comp (algebraMap K artinGaloisDef_782) = a)
    (P : SchemesCurvesPointsNs2 A a) :
    core_arithmetic_eq_lem_20738 e ha P ≫ pullback.fst _ _ = P.schemesCurvesDef := pullback.lift_fst _ _ _

@[reassoc] theorem schemes_curves_eq_lem_1268 (e : artinGaloisDef_782 →+* Ω) (ha : e.comp (algebraMap K artinGaloisDef_782) = a)
    (P : SchemesCurvesPointsNs2 A a) :
    core_arithmetic_eq_lem_20738 e ha P ≫ pullback.snd _ _ = schemesCurvesDef_794 e := pullback.lift_snd _ _ _

theorem scheme_eq_lem_302 (R : Type) [CommRing R] : schemesCurvesDef_794 (RingHom.id R) = 𝟙 _ := by
  simp [schemesCurvesDef_794]

variable {φ φ' : SchemesCurvesStruct92 A →+ SchemesCurvesStruct92 B}
section Add
variable {T : Scheme.{0}} (t : T ⟶ Spec (.of artinGaloisDef_782))

noncomputable def schemesCurvesDef_300 {e : artinGaloisDef_782 →+* Ω} (ha : e.comp (algebraMap K artinGaloisDef_782) = a)
    (s : Spec (.of Ω) ⟶ T) (hs : s ≫ t = schemesCurvesDef_794 e) :
    schemesCurvesDef_462 a ⟶ Over.mk (t ≫ schemesCurvesDef_794 (algebraMap K artinGaloisDef_782)) :=
  Over.homMk s (by
    change s ≫ t ≫ _ = schemesCurvesDef_794 a
    rw [reassoc_of% hs, schemes_curves_eq_lem_1108, ha])

end Add

end ExplicitBounds.AbelianVariety

end

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.AbelianVariety

open CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F : artinGaloisDef_1604} {A : SchemesCurvesPointsNs K} {B : SchemesCurvesPointsNs F}

theorem schemes_curves_eq_of_scheme_lem_516 {W Y S : Scheme.{0}} (t : W ⟶ Spec (.of artinGaloisDef_782))
    [LocallyOfFiniteType t]
    [IsReduced W] (i : Y ⟶ S) [IsSeparated i] {f g : W ⟶ Y} (h : f ≫ i = g ≫ i)
    (H : ∀ s : Spec (.of artinGaloisDef_782) ⟶ W, s ≫ t = 𝟙 _ → s ≫ f = s ≫ g) : f = g := by
  have : JacobsonSpace W := LocallyOfFiniteType.jacobsonSpace t
  refine ext_of_fromSpecResidueField_eq f g i (closedPoints W) ?_ (fun x hx => ?_) h
  · rw [dense_iff_closure_eq, closure_closedPoints]
  · rw [← cancel_epi (Spec.map (residueFieldIsoBase t x hx).hom), ← Category.assoc,
      ← Category.assoc]
    exact H (pointOfClosedPoint t x hx) (pointOfClosedPoint_comp t x hx)

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω'] {a : K →+* Ω} {b : F →+* Ω}

noncomputable def schemesCurvesDef_630 (m : Spec (.of Ω) ⟶ A.X.left)
    (h : m ≫ A.X.hom = schemesCurvesDef_794 a) : SchemesCurvesPointsNs2 A a :=
  schemesCurvesDef_162 (Over.homMk m h)

theorem schemes_curves_eq_lem_1330 {f g : schemeDef_138 A ⟶ B.X.left} (h : f ≫ B.X.hom = g ≫ B.X.hom)
    (H : ∀ P : SchemesCurvesStruct92 A,
      core_arithmetic_eq_lem_20738 (RingHom.id artinGaloisDef_782) (schemes_curves_eq_lem_238 K) P ≫ f = core_arithmetic_eq_lem_20738
      (RingHom.id artinGaloisDef_782) (schemes_curves_eq_lem_238 K) P ≫ g) : f = g := by
  refine schemes_curves_eq_of_scheme_lem_516 (pullback.snd _ _) B.X.hom h fun s hs => ?_
  have e : s = core_arithmetic_eq_lem_20738 (RingHom.id artinGaloisDef_782) (schemes_curves_eq_lem_238 K)
    (schemesCurvesDef_630 (s ≫ pullback.fst _ _)
      (by rw [Category.assoc, pullback.condition, reassoc_of% hs])) :=
    pullback.hom_ext (by rw [schemes_curves_eq_lem_300]; rfl) (by rw [schemes_curves_eq_lem_1268, scheme_eq_lem_302, hs])
  rw [e]
  exact H _

variable {φ φ' : SchemesCurvesStruct92 A →+ SchemesCurvesStruct92 B}

noncomputable def schemesCurvesDef_524 (h : SchemesCurvesNs526 φ) : schemeDef_138 A ⟶ B.X.left := h.choose

@[reassoc] theorem schemes_curves_eq_lem_3228 (h : SchemesCurvesNs526 φ) :
    schemesCurvesDef_524 h ≫ B.X.hom = pullback.snd _ _ ≫ schemesCurvesDef_794 (algebraMap F artinGaloisDef_782) :=
      h.choose_spec.1

theorem schemes_curves_eq_lem_2062 (h : SchemesCurvesNs526 φ) (P : SchemesCurvesStruct92 A) :
    core_arithmetic_eq_lem_20738 (RingHom.id artinGaloisDef_782) (schemes_curves_eq_lem_238 K) P ≫ schemesCurvesDef_524 h =
    (φ P).schemesCurvesDef :=
  (h.choose_spec.2 P _ (schemes_curves_eq_lem_300 _ _ _) (by rw [schemes_curves_eq_lem_1268, scheme_eq_lem_302])).symm

noncomputable def schemesCurvesDef_196 (h : SchemesCurvesNs526 φ) (e : artinGaloisDef_782 →+* Ω)
    (ha : e.comp (algebraMap K artinGaloisDef_782) = a)
    (hb : e.comp (algebraMap F artinGaloisDef_782) = b) (P : SchemesCurvesPointsNs2 A a) : SchemesCurvesPointsNs2 B b :=
  schemesCurvesDef_630 (core_arithmetic_eq_lem_20738 e ha P ≫ schemesCurvesDef_524 h) (by
    rw [Category.assoc, schemes_curves_eq_lem_3228, schemes_curves_eq_lem_1268_assoc, schemes_curves_eq_lem_1108,
      hb])

theorem schemes_curves_eq_lem_462 (h : SchemesCurvesNs526 φ) (P : SchemesCurvesStruct92 A) :
    schemesCurvesDef_196 h (RingHom.id artinGaloisDef_782) (schemes_curves_eq_lem_238 K)
    (schemes_curves_eq_lem_238 F) P = φ P :=
  SchemesCurvesPointsNs2.ext (schemes_curves_eq_lem_2062 h P)

section Add
variable {T : Scheme.{0}} (t : T ⟶ Spec (.of artinGaloisDef_782))

noncomputable def schemesCurvesDef_580 (h : SchemesCurvesNs526 φ)
    (x : Over.mk (t ≫ schemesCurvesDef_794 (algebraMap K artinGaloisDef_782)) ⟶ A.X) :
    Over.mk (t ≫ schemesCurvesDef_794 (algebraMap F artinGaloisDef_782)) ⟶ B.X :=
  Over.homMk (pullback.lift x.left t (Over.w x) ≫ schemesCurvesDef_524 h) ((Category.assoc _ _ _).trans (by
    rw [schemes_curves_eq_lem_3228, pullback.lift_snd_assoc]; rfl))

theorem schemes_curves_eq_lem_2406 (h : SchemesCurvesNs526 φ) {e : artinGaloisDef_782 →+* Ω}
    (ha : e.comp (algebraMap K artinGaloisDef_782) = a)
    (hb : e.comp (algebraMap F artinGaloisDef_782) = b) (s : Spec (.of Ω) ⟶ T) (hs : s ≫ t = schemesCurvesDef_794 e)
    (x : Over.mk (t ≫ schemesCurvesDef_794 (algebraMap K artinGaloisDef_782)) ⟶ A.X) :
    schemesCurvesDef_300 t hb s hs ≫ schemesCurvesDef_580 t h x =
      (schemesCurvesDef_196 h e ha hb (schemesCurvesDef_162 (schemesCurvesDef_300 t ha s hs ≫ x))).schemesCurvesDef_356 := by
  apply Over.OverMorphism.ext
  change s ≫ pullback.lift _ _ _ ≫ schemesCurvesDef_524 h = core_arithmetic_eq_lem_20738 _ _ _ ≫ schemesCurvesDef_524 h
  rw [← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, schemes_curves_eq_lem_300]; rfl
  · rw [Category.assoc, pullback.lift_snd, schemes_curves_eq_lem_1268, hs]

theorem schemes_curves_eq_lem_1296 [LocallyOfFiniteType t] [IsReduced T] (h : SchemesCurvesNs526 φ)
    (x y : Over.mk (t ≫ schemesCurvesDef_794 (algebraMap K artinGaloisDef_782)) ⟶ A.X) :
    schemesCurvesDef_580 t h (x * y) = schemesCurvesDef_580 t h x * schemesCurvesDef_580 t h y := by
  apply Over.OverMorphism.ext
  refine schemes_curves_eq_of_scheme_lem_516 t B.X.hom ((Over.w _).trans (Over.w _).symm) fun s hs => ?_
  have hs' : s ≫ t = schemesCurvesDef_794 (RingHom.id artinGaloisDef_782) := by rw [hs, scheme_eq_lem_302]
  have k : schemesCurvesDef_300 t (schemes_curves_eq_lem_238 F) s hs' ≫ schemesCurvesDef_580 t h (x * y) =
      schemesCurvesDef_300 t (schemes_curves_eq_lem_238 F) s hs' ≫
        (schemesCurvesDef_580 t h x * schemesCurvesDef_580 t h y) := by
    rw [MonObj.comp_mul, schemes_curves_eq_lem_2406 t h (schemes_curves_eq_lem_238 K),
      schemes_curves_eq_lem_2406 t h (schemes_curves_eq_lem_238 K),
      schemes_curves_eq_lem_2406 t h (schemes_curves_eq_lem_238 K), schemes_curves_eq_lem_462,
        schemes_curves_eq_lem_462, schemes_curves_eq_lem_462, MonObj.comp_mul]
    exact congrArg SchemesCurvesPointsNs2.schemesCurvesDef_356 (φ.map_add _ _)
  exact congrArg CommaMorphism.left k

end Add

theorem schemes_curves_eq_lem_156 (h : SchemesCurvesNs526 φ) (e : artinGaloisDef_782 →+* Ω)
    (ha : e.comp (algebraMap K artinGaloisDef_782) = a)
    (hb : e.comp (algebraMap F artinGaloisDef_782) = b) (P Q : SchemesCurvesPointsNs2 A a) :
    schemesCurvesDef_196 h e ha hb (P + Q) = schemesCurvesDef_196 h e ha hb P + schemesCurvesDef_196 h e ha hb Q := by
  let u : schemeDef_138 A ⟶ Spec (.of artinGaloisDef_782) := pullback.snd _ _
  let t : pullback u u ⟶ Spec (.of artinGaloisDef_782) := pullback.fst u u ≫ u
  have : IsLocallyNoetherian (schemeDef_138 A) := LocallyOfFiniteType.isLocallyNoetherian u
  have : IsIntegral (pullback u u) := inferInstance
  let x : Over.mk (t ≫ schemesCurvesDef_794 (algebraMap K artinGaloisDef_782)) ⟶ A.X :=
    Over.homMk (pullback.fst u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition]; exact (Category.assoc _ _ _).symm))
  let y : Over.mk (t ≫ schemesCurvesDef_794 (algebraMap K artinGaloisDef_782)) ⟶ A.X :=
    Over.homMk (pullback.snd u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ _) pullback.condition.symm))
  let s : Spec (.of Ω) ⟶ pullback u u := pullback.lift (core_arithmetic_eq_lem_20738 e ha P) (core_arithmetic_eq_lem_20738 e ha Q)
    ((schemes_curves_eq_lem_1268 _ _ _).trans (schemes_curves_eq_lem_1268 _ _ _).symm)
  have hs : s ≫ t = schemesCurvesDef_794 e := (pullback.lift_fst_assoc _ _ _ _).trans (schemes_curves_eq_lem_1268 _ _ _)
  have hx : schemesCurvesDef_300 t ha s hs ≫ x = P.schemesCurvesDef_356 :=
    Over.OverMorphism.ext ((pullback.lift_fst_assoc _ _ _ _).trans (schemes_curves_eq_lem_300 _ _ _))
  have hy : schemesCurvesDef_300 t ha s hs ≫ y = Q.schemesCurvesDef_356 :=
    Over.OverMorphism.ext ((pullback.lift_snd_assoc _ _ _ _).trans (schemes_curves_eq_lem_300 _ _ _))
  have k := congrArg (schemesCurvesDef_300 t hb s hs ≫ ·) (schemes_curves_eq_lem_1296 t h x y)
  simp only [MonObj.comp_mul, schemes_curves_eq_lem_2406 t h ha] at k
  rw [hx, hy] at k
  exact k

noncomputable def core_arithmetic_eq_lem_19234 (h : SchemesCurvesNs526 φ) (e : artinGaloisDef_782 →+* Ω)
    (ha : e.comp (algebraMap K artinGaloisDef_782) = a)
    (hb : e.comp (algebraMap F artinGaloisDef_782) = b) : SchemesCurvesPointsNs2 A a →+ SchemesCurvesPointsNs2 B b :=
  AddMonoidHom.mk' (schemesCurvesDef_196 h e ha hb) (schemes_curves_eq_lem_156 h e ha hb)

theorem schemes_curves_eq_lem_2816 (h : SchemesCurvesNs526 φ) {e : artinGaloisDef_782 →+* Ω}
    (ha : e.comp (algebraMap K artinGaloisDef_782) = a)
    (hb : e.comp (algebraMap F artinGaloisDef_782) = b) {a' : K →+* Ω'} {b' : F →+* Ω'} (ψ : Ω →+* Ω')
    (ha' : ψ.comp a = a') (hb' : ψ.comp b = b') {e' : artinGaloisDef_782 →+* Ω'} (he : ψ.comp e = e')
    (ha'' : e'.comp (algebraMap K artinGaloisDef_782) = a') (h_eq_hyp_5382 : e'.comp (algebraMap F artinGaloisDef_782) = b')
      (P : SchemesCurvesPointsNs2 A a) :
    SchemesCurvesPointsNs2.schemesCurvesDef_528 B ψ hb' (core_arithmetic_eq_lem_19234 h e ha hb P) = core_arithmetic_eq_lem_19234 h e' ha'' h_eq_hyp_5382
      (SchemesCurvesPointsNs2.schemesCurvesDef_528 A ψ ha' P) := by
  apply SchemesCurvesPointsNs2.ext
  change schemesCurvesDef_794 ψ ≫ core_arithmetic_eq_lem_20738 _ _ _ ≫ schemesCurvesDef_524 h = core_arithmetic_eq_lem_20738 _ _ _ ≫ schemesCurvesDef_524 h
  rw [← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, schemes_curves_eq_lem_300, schemes_curves_eq_lem_300]; rfl
  · rw [Category.assoc, schemes_curves_eq_lem_1268, schemes_curves_eq_lem_1268, schemes_curves_eq_lem_1108, he]

theorem schemes_curves_eq_lem_3122 (h : SchemesCurvesNs526 φ) {e : artinGaloisDef_782 →+* Ω}
    (ha : e.comp (algebraMap K artinGaloisDef_782) = a)
    (hb : e.comp (algebraMap F artinGaloisDef_782) = b) (P : SchemesCurvesStruct92 A) :
    core_arithmetic_eq_lem_19234 h e ha hb (SchemesCurvesPointsNs2.schemesCurvesDef_528 A e ha P) = SchemesCurvesPointsNs2.schemesCurvesDef_528 B e hb (φ P) := by
  rw [← schemes_curves_eq_lem_462 h P]
  exact (schemes_curves_eq_lem_2816 h (schemes_curves_eq_lem_238 K) (schemes_curves_eq_lem_238 F) e ha hb
    rfl ha hb P).symm

noncomputable def schemesCurvesDef_124 (A : SchemesCurvesPointsNs K) (g : primeDef_158 K) :
    schemeDef_138 A ⟶ schemeDef_138 A :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ schemesCurvesDef_794
    (g.1 : artinGaloisDef_782 →+* artinGaloisDef_782)) (by
    rw [Category.assoc, schemes_curves_eq_lem_1108, schemes_curves_eq_lem_2488, pullback.condition])

theorem schemes_curves_eq_lem_1556 (g : primeDef_158 K) {e e' : artinGaloisDef_782 →+* Ω}
    (he : e.comp (g.1 : artinGaloisDef_782 →+* artinGaloisDef_782) = e')
    (ha : e.comp (algebraMap K artinGaloisDef_782) = a) (ha' : e'.comp (algebraMap K artinGaloisDef_782) = a)
      (P : SchemesCurvesPointsNs2 A a) :
    core_arithmetic_eq_lem_20738 e ha P ≫ schemesCurvesDef_124 A g = core_arithmetic_eq_lem_20738 e' ha' P := by
  refine pullback.hom_ext ?_ ?_
  · rw [schemesCurvesDef_124, Category.assoc, pullback.lift_fst, schemes_curves_eq_lem_300, schemes_curves_eq_lem_300]
  · rw [schemesCurvesDef_124, Category.assoc, pullback.lift_snd, schemes_curves_eq_lem_1268_assoc, schemes_curves_eq_lem_1268,
      schemes_curves_eq_lem_1108, he]

theorem schemes_curves_eq_lem_842 (h : SchemesCurvesNs526 φ) {g : primeDef_158 K} {g' : primeDef_158 F}
    (hg : g.1 = g'.1) (P : SchemesCurvesStruct92 A) :
    core_arithmetic_eq_lem_20738 (RingHom.id artinGaloisDef_782) (schemes_curves_eq_lem_238 K)
      (g • P) ≫ schemesCurvesDef_124 A g ≫ schemesCurvesDef_524 h = (g' • φ P).schemesCurvesDef := by
  rw [← Category.assoc, schemes_curves_eq_lem_1556 g (e' :=
    g.1) rfl (schemes_curves_eq_lem_238 K) (schemes_curves_eq_lem_2488 g)]
  exact congrArg SchemesCurvesPointsNs2.schemesCurvesDef ((schemes_curves_eq_lem_3122 h (schemes_curves_eq_lem_2488 g)
    (hg ▸ schemes_curves_eq_lem_2488 g') P).trans (by
    apply SchemesCurvesPointsNs2.ext
    change schemesCurvesDef_794 _ ≫ _ = schemesCurvesDef_794 _ ≫ _
    rw [hg]))

theorem schemes_curves_eq_lem_1554 (h : SchemesCurvesNs526 φ) {g : primeDef_158 K}
    {g' : primeDef_158 F} (hg : g.1 = g'.1) :
    (schemesCurvesDef_124 A g ≫ schemesCurvesDef_524 h) ≫ B.X.hom = pullback.snd _ _ ≫ schemesCurvesDef_794
      (algebraMap F artinGaloisDef_782) := by
  rw [Category.assoc, schemes_curves_eq_lem_3228, schemesCurvesDef_124, pullback.lift_snd_assoc,
    Category.assoc, schemes_curves_eq_lem_1108, hg,
    schemes_curves_eq_lem_2488]

end ExplicitBounds.AbelianVariety

end

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.AbelianVariety

open CategoryTheory AlgebraicGeometry Limits MonObj MonoidalCategory CartesianMonoidalCategory
section
variable {K : artinGaloisDef_1604}

theorem schemes_curves_prop_lem_1324 (L : Type) [Field L] [Algebra K L] :
    IsReduced (TensorProduct K L artinGaloisDef_782) := by
  refine IsReduced.tensorProduct_of_flat_of_forall_fg fun B hB => ?_
  have := (Subalgebra.fg_iff_finiteType B).1 hB
  let _ : Field B := (Subalgebra.isField_of_algebraic B).toField
  have : Algebra.IsAlgebraic K B := .of_injective B.val Subtype.val_injective
  have : Algebra.FormallyUnramified K B := .of_isSeparable K B
  exact Algebra.FormallyUnramified.isReduced_of_field L _

instance : GeometricallyReduced (schemesCurvesDef_794 (algebraMap K artinGaloisDef_782)) := by
  refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.2 fun L _ _ => ?_⟩
  have := schemes_curves_prop_lem_1324 (K := K) L
  exact isReduced_of_isOpenImmersion (pullbackSymmetry _ _ ≪≫ pullbackSpecIso K L artinGaloisDef_782).hom

instance : Flat (schemesCurvesDef_794 (algebraMap K artinGaloisDef_782)) := inferInstance

instance : Surjective (schemesCurvesDef_794 (algebraMap K artinGaloisDef_782)) := inferInstance

theorem schemes_curves_eq_lem_102 {Ω : Type} [Field Ω] {e e' : artinGaloisDef_782 →+* Ω}
    (h : e.comp (algebraMap K artinGaloisDef_782) = e'.comp (algebraMap K artinGaloisDef_782)) :
    ∃ g : primeDef_158 K, e.comp (g.1 : artinGaloisDef_782 →+* artinGaloisDef_782) = e' := by
  let _ : Algebra artinGaloisDef_782 Ω := e.toAlgebra
  let φ : artinGaloisDef_782 →ₐ[K] Ω := ⟨e', fun x => (RingHom.congr_fun h x).symm⟩
  exact ⟨⟨(φ.restrictNormal' artinGaloisDef_782).toRingEquiv, fun z hz =>
    (φ.restrictNormal' artinGaloisDef_782).commutes ⟨z, hz⟩⟩,
    RingHom.ext fun x => φ.restrictNormal_commutes artinGaloisDef_782 x⟩

variable {A B : SchemesCurvesPointsNs K} {φ : SchemesCurvesStruct92 A →+ SchemesCurvesStruct92 B}

theorem schemes_curves_eq_lem_1388 (h : SchemesCurvesStruct170 φ) (g : primeDef_158 K) :
    schemesCurvesDef_124 A g ≫ schemesCurvesDef_524 h.alg = schemesCurvesDef_524 h.alg :=
  schemes_curves_eq_lem_1330 ((schemes_curves_eq_lem_1554 h.alg rfl).trans
    (schemes_curves_eq_lem_3228 h.alg).symm) fun P => by
    rw [← smul_inv_smul g P, schemes_curves_eq_lem_842 h.alg rfl,
      schemes_curves_eq_lem_2062, smul_inv_smul, ← h.smul,
      smul_inv_smul]

theorem schemes_curves_eq_lem_1688 (h : SchemesCurvesStruct170 φ) {Ω : Type} [Field Ω]
    {a b : Spec (.of Ω) ⟶ schemeDef_138 A}
    (e : a ≫ pullback.fst _ _ = b ≫ pullback.fst _ _) :
      a ≫ schemesCurvesDef_524 h.alg = b ≫ schemesCurvesDef_524 h.alg := by
  obtain ⟨⟨e₁⟩, h₁⟩ := Spec.map_surjective (a ≫ pullback.snd _ _)
  obtain ⟨⟨e₂⟩, h₂⟩ := Spec.map_surjective (b ≫ pullback.snd _ _)
  change schemesCurvesDef_794 e₁ = _ at h₁
  change schemesCurvesDef_794 e₂ = _ at h₂
  obtain ⟨g, rfl⟩ := schemes_curves_eq_lem_102 (K := K) (e := e₁) (e' := e₂) (by
    have : schemesCurvesDef_794 (e₁.comp (algebraMap K artinGaloisDef_782)) = schemesCurvesDef_794
      (e₂.comp (algebraMap K artinGaloisDef_782)) := by
      rw [← schemes_curves_eq_lem_1108, ← schemes_curves_eq_lem_1108, h₁, h₂, Category.assoc, Category.assoc,
        ← pullback.condition, reassoc_of% e]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective this))
  have : b = a ≫ schemesCurvesDef_124 A g := pullback.hom_ext
    (by rw [schemesCurvesDef_124, Category.assoc, pullback.lift_fst, e])
    (by rw [schemesCurvesDef_124, Category.assoc, pullback.lift_snd, ← h₂, ← Category.assoc, ← h₁,
      schemes_curves_eq_lem_1108])
  rw [this, Category.assoc, schemes_curves_eq_lem_1388 h]

theorem schemes_curves_eq_lem_2806 {u v : A.X ⟶ B.X} (h : ∀ P : SchemesCurvesStruct92 A,
    P.schemesCurvesDef_356 ≫ u = P.schemesCurvesDef_356 ≫ v) : u = v := by
  apply Over.OverMorphism.ext
  rw [← cancel_epi (pullback.fst A.X.hom (schemesCurvesDef_794 (algebraMap K artinGaloisDef_782)))]
  refine schemes_curves_eq_lem_1330 (by rw [Category.assoc, Category.assoc, Over.w, Over.w]) fun P => ?_
  rw [schemes_curves_eq_lem_300_assoc, schemes_curves_eq_lem_300_assoc]
  exact congrArg CommaMorphism.left (h P)

theorem schemes_curves_eq_lem_2710 (h : SchemesCurvesStruct170 φ) :
    ∃ f : A.X ⟶ B.X, ∀ P, (φ P).schemesCurvesDef_356 = P.schemesCurvesDef_356 ≫ f := by
  let p := pullback.fst A.X.hom (schemesCurvesDef_794 (algebraMap K artinGaloisDef_782))
  have : IsLocallyNoetherian (schemeDef_138 A) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd A.X.hom
      (schemesCurvesDef_794 (algebraMap K artinGaloisDef_782)))
  have k : pullback.fst p p ≫ schemesCurvesDef_524 h.alg = pullback.snd p p ≫ schemesCurvesDef_524 h.alg :=
    ext_of_fromSpecResidueField_eq _ _ B.X.hom Set.univ dense_univ
      (fun x _ => by
        rw [← Category.assoc, ← Category.assoc]
        exact schemes_curves_eq_lem_1688 h (Ω := (pullback p p).residueField x) (by
          rw [Category.assoc, Category.assoc, pullback.condition]))
      (by rw [Category.assoc, Category.assoc, schemes_curves_eq_lem_3228, ← pullback.condition,
        pullback.condition_assoc])
  let f := EffectiveEpi.desc p (schemesCurvesDef_524 h.alg) fun a b e => by
    rw [← pullback.lift_fst a b e, Category.assoc, k, pullback.lift_snd_assoc]
  have hf : p ≫ f = schemesCurvesDef_524 h.alg := EffectiveEpi.fac _ _ _
  refine ⟨Over.homMk f (by
    rw [← cancel_epi p, reassoc_of% hf, schemes_curves_eq_lem_3228, pullback.condition]),
    fun P => Over.OverMorphism.ext ?_⟩
  change (φ P).schemesCurvesDef = P.schemesCurvesDef ≫ f
  rw [← schemes_curves_eq_lem_2062 h.alg, ← hf, schemes_curves_eq_lem_300_assoc]

end

end ExplicitBounds.AbelianVariety

end

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.AbelianVariety

open CategoryTheory AlgebraicGeometry Limits
open scoped TensorProduct
variable {K : artinGaloisDef_1604} {A B : SchemesCurvesPointsNs K}

theorem schemes_curves_eq_lem_2440 (g : primeDef_158 K) :
    schemesCurvesDef_794 (g.1 : artinGaloisDef_782 →+* artinGaloisDef_782) ≫ schemesCurvesDef_794
      (algebraMap K artinGaloisDef_782) = schemesCurvesDef_794 (algebraMap K artinGaloisDef_782) := by
  rw [schemes_curves_eq_lem_1108, schemes_curves_eq_lem_2488]

noncomputable def schemesCurvesDef_244 (A : SchemesCurvesPointsNs K) (g : primeDef_158 K) :
    pullback A.X.hom (schemesCurvesDef_794 (algebraMap K artinGaloisDef_782)) ⟶ pullback A.X.hom
      (schemesCurvesDef_794 (algebraMap K artinGaloisDef_782)) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ schemesCurvesDef_794
    (g.1 : artinGaloisDef_782 →+* artinGaloisDef_782)) (by
    rw [Category.assoc, schemes_curves_eq_lem_2440, pullback.condition])

noncomputable def schemesCurvesDef_824 (P : SchemesCurvesStruct92 A) :
    Spec (.of artinGaloisDef_782) ⟶ pullback A.X.hom (schemesCurvesDef_794 (algebraMap K artinGaloisDef_782)) :=
  pullback.lift P.schemesCurvesDef (𝟙 _) ((schemes_curves_eq_lem_78 P).trans (Category.id_comp _).symm)

theorem schemes_curves_eq_lem_2348 (g : primeDef_158 K) (P : SchemesCurvesStruct92 A) :
    schemesCurvesDef_824 (g • P) ≫ schemesCurvesDef_244 A g = schemesCurvesDef_794 (g.1 : artinGaloisDef_782 →+* artinGaloisDef_782) ≫
      schemesCurvesDef_824 P := by
  apply pullback.hom_ext
  · simp only [schemesCurvesDef_244, schemesCurvesDef_824, Category.assoc, pullback.lift_fst]
    rfl
  · simp only [schemesCurvesDef_244, schemesCurvesDef_824, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc,
      Category.id_comp, Category.comp_id]

theorem schemes_curves_prop_lem_1286 {φ : SchemesCurvesStruct92 A →+ SchemesCurvesStruct92 B} (h : SchemesCurvesNs526 φ)
    (g : primeDef_158 K) :
    SchemesCurvesNs526 ((DistribSMul.toAddMonoidHom (SchemesCurvesStruct92 B) g).comp
      (φ.comp (DistribSMul.toAddMonoidHom (SchemesCurvesStruct92 A) g⁻¹))) := by
  obtain ⟨f, hf, h⟩ := h
  refine ⟨schemesCurvesDef_244 A g ≫ f, ?_, fun P s h₁ h₂ => ?_⟩
  · rw [Category.assoc, hf, schemesCurvesDef_244, pullback.lift_snd_assoc, Category.assoc,
      schemes_curves_eq_lem_2440]
  · obtain rfl : s = schemesCurvesDef_824 (g • g⁻¹ • P) := pullback.hom_ext
      (by rw [h₁, smul_inv_smul, schemesCurvesDef_824, pullback.lift_fst]) (by
        rw [h₂, schemesCurvesDef_824, pullback.lift_snd])
    rw [← Category.assoc, schemes_curves_eq_lem_2348, Category.assoc,
      ← h _ (schemesCurvesDef_824 (g⁻¹ • P)) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)]
    rfl

end ExplicitBounds.AbelianVariety

end
