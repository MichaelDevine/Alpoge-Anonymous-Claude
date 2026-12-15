import Proofs.CoreArithmetic.CoreArithmeticUnitPart3
import Proofs.SchemesCurves.SchemesCurvesNs36PointsSchemesCurvesNs918
import Proofs.PolynomialRings.SchemesCurvesNs536PolynomialRings1264
import Proofs.ArtinGalois.KArtinGaloisEqPart3
import Proofs.PolynomialRings.KConvexMeasureEq
import Proofs.SchemesCurves.SchemesCurvesNs36SchemesCurvesExists
import Proofs.SchemesCurves.SchemesCurvesNs36SchemesCurvesEq
import Proofs.SchemesCurves.ArtinGaloisNs1956AddPolynomialRingsExists
import Proofs.SchemesCurves.SchemesCurvesNs34SchemesCurvesEq

namespace SchemesCurvesNs36.ArtinGaloisNs1956

open ArtinGaloisNs790 CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {B : SchemesCurvesNs602 F}

theorem schemes_curves_eq_of_scheme_lem_378 {W Y S : Scheme.{0}} (t : W ⟶ Spec (.of AlgebraicNumbers)) [LocallyOfFiniteType t]
    [IsReduced W] (i : Y ⟶ S) [IsSeparated i] {f g : W ⟶ Y} (h : f ≫ i = g ≫ i)
    (H : ∀ s : Spec (.of AlgebraicNumbers) ⟶ W, s ≫ t = 𝟙 _ → s ≫ f = s ≫ g) : f = g := by
  have : JacobsonSpace W := LocallyOfFiniteType.jacobsonSpace t
  refine ext_of_fromSpecResidueField_eq f g i (closedPoints W) ?_ (fun x hx => ?_) h
  · rw [dense_iff_closure_eq, closure_closedPoints]
  · rw [← cancel_epi (Spec.map (residueFieldIsoBase t x hx).hom), ← Category.assoc,
      ← Category.assoc]
    exact H (pointOfClosedPoint t x hx) (pointOfClosedPoint_comp t x hx)

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω'] {a : K →+* Ω} {b : F →+* Ω}

noncomputable def IsSchemesCurvesEqPred272 (m : Spec (.of Ω) ⟶ A.X.left) (h : m ≫ A.X.hom = specMap a) : ArtinGaloisNs1088 A a :=
  schemesCurvesDef_6 (Over.homMk m h)

theorem schemes_curves_eq_lem_3946 {f g : IsPolynomialRingsExistsPred102 A ⟶ B.X.left} (h : f ≫ B.X.hom = g ≫ B.X.hom)
    (H : ∀ P : CoreArithmeticNs1034 A, coeffSumDef_2 (RingHom.id AlgebraicNumbers) (schemes_curves_eq_lem_1826 K) P ≫ f = coeffSumDef_2 (RingHom.id AlgebraicNumbers) (schemes_curves_eq_lem_1826 K) P ≫ g) : f = g := by
  refine schemes_curves_eq_of_scheme_lem_378 (pullback.snd _ _) B.X.hom h fun s hs => ?_
  have e : s = coeffSumDef_2 (RingHom.id AlgebraicNumbers) (schemes_curves_eq_lem_1826 K) (IsSchemesCurvesEqPred272 (s ≫ pullback.fst _ _)
      (by rw [Category.assoc, pullback.condition, reassoc_of% hs])) :=
    pullback.hom_ext (by rw [schemes_curves_eq_lem_216]; rfl) (by rw [schemes_curves_eq_lem_1148, scheme_eq_lem_82, hs])
  rw [e]
  exact H _

variable {φ φ' : CoreArithmeticNs1034 A →+ CoreArithmeticNs1034 B}

noncomputable def artinGaloisDef_16 (h : SchemesCurvesNs918 φ) : IsPolynomialRingsExistsPred102 A ⟶ B.X.left := h.choose

@[reassoc] theorem schemes_curves_eq_lem_3386 (h : SchemesCurvesNs918 φ) :
    artinGaloisDef_16 h ≫ B.X.hom = pullback.snd _ _ ≫ specMap (algebraMap F AlgebraicNumbers) := h.choose_spec.1

theorem schemes_curves_eq_lem_3652 (h : SchemesCurvesNs918 φ) (P : CoreArithmeticNs1034 A) : coeffSumDef_2 (RingHom.id AlgebraicNumbers) (schemes_curves_eq_lem_1826 K) P ≫ artinGaloisDef_16 h = (φ P).artinGaloisDef_16 :=
  (h.choose_spec.2 P _ (schemes_curves_eq_lem_216 _ _ _) (by rw [schemes_curves_eq_lem_1148, scheme_eq_lem_82])).symm

noncomputable def schemesCurvesDef_304 (h : SchemesCurvesNs918 φ) (e : AlgebraicNumbers →+* Ω) (ha : e.comp (algebraMap K AlgebraicNumbers) = a)
    (hb : e.comp (algebraMap F AlgebraicNumbers) = b) (P : ArtinGaloisNs1088 A a) : ArtinGaloisNs1088 B b :=
  IsSchemesCurvesEqPred272 (coeffSumDef_2 e ha P ≫ artinGaloisDef_16 h) (by
    rw [Category.assoc, schemes_curves_eq_lem_3386, schemes_curves_eq_lem_1148_assoc, SchemesCurvesNs34.schemes_curves_eq_lem_1962, hb])

theorem scheme_eq_lem_20 (h : SchemesCurvesNs918 φ) (P : CoreArithmeticNs1034 A) : schemesCurvesDef_304 h (RingHom.id AlgebraicNumbers) (schemes_curves_eq_lem_1826 K) (schemes_curves_eq_lem_1826 F) P = φ P :=
  ArtinGaloisNs1088.ext (schemes_curves_eq_lem_3652 h P)

section Add
variable {T : Scheme.{0}} (t : T ⟶ Spec (.of AlgebraicNumbers))

noncomputable def val (h : SchemesCurvesNs918 φ) (x : Over.mk (t ≫ specMap (algebraMap K AlgebraicNumbers)) ⟶ A.X) :
    Over.mk (t ≫ specMap (algebraMap F AlgebraicNumbers)) ⟶ B.X :=
  Over.homMk (pullback.lift x.left t (Over.w x) ≫ artinGaloisDef_16 h) ((Category.assoc _ _ _).trans (by
    rw [schemes_curves_eq_lem_3386, pullback.lift_snd_assoc]; rfl))

theorem schemes_curves_eq_lem_330 (h : SchemesCurvesNs918 φ) {e : AlgebraicNumbers →+* Ω} (ha : e.comp (algebraMap K AlgebraicNumbers) = a)
    (hb : e.comp (algebraMap F AlgebraicNumbers) = b) (s : Spec (.of Ω) ⟶ T) (hs : s ≫ t = specMap e)
    (x : Over.mk (t ≫ specMap (algebraMap K AlgebraicNumbers)) ⟶ A.X) :
    matrix_linear_mem_lem_1994 t hb s hs ≫ val t h x =
      (schemesCurvesDef_304 h e ha hb (schemesCurvesDef_6 (matrix_linear_mem_lem_1994 t ha s hs ≫ x))).hom := by
  apply Over.OverMorphism.ext
  change s ≫ pullback.lift _ _ _ ≫ artinGaloisDef_16 h = coeffSumDef_2 _ _ _ ≫ artinGaloisDef_16 h
  rw [← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, schemes_curves_eq_lem_216]; rfl
  · rw [Category.assoc, pullback.lift_snd, schemes_curves_eq_lem_1148, hs]

theorem artin_galois_mem_lem_24 [LocallyOfFiniteType t] [IsReduced T] (h : SchemesCurvesNs918 φ)
    (x y : Over.mk (t ≫ specMap (algebraMap K AlgebraicNumbers)) ⟶ A.X) :
    val t h (x * y) = val t h x * val t h y := by
  apply Over.OverMorphism.ext
  refine schemes_curves_eq_of_scheme_lem_378 t B.X.hom ((Over.w _).trans (Over.w _).symm) fun s hs => ?_
  have hs' : s ≫ t = specMap (RingHom.id AlgebraicNumbers) := by rw [hs, scheme_eq_lem_82]
  have k : matrix_linear_mem_lem_1994 t (schemes_curves_eq_lem_1826 F) s hs' ≫ val t h (x * y) =
      matrix_linear_mem_lem_1994 t (schemes_curves_eq_lem_1826 F) s hs' ≫ (val t h x * val t h y) := by
    rw [MonObj.comp_mul, schemes_curves_eq_lem_330 t h (schemes_curves_eq_lem_1826 K), schemes_curves_eq_lem_330 t h (schemes_curves_eq_lem_1826 K),
      schemes_curves_eq_lem_330 t h (schemes_curves_eq_lem_1826 K), scheme_eq_lem_20, scheme_eq_lem_20, scheme_eq_lem_20, MonObj.comp_mul]
    exact congrArg ArtinGaloisNs1088.hom (φ.map_add _ _)
  exact congrArg CommaMorphism.left k

end Add

theorem schemes_curves_eq_lem_2094 (h : SchemesCurvesNs918 φ) (e : AlgebraicNumbers →+* Ω) (ha : e.comp (algebraMap K AlgebraicNumbers) = a)
    (hb : e.comp (algebraMap F AlgebraicNumbers) = b) (P Q : ArtinGaloisNs1088 A a) :
    schemesCurvesDef_304 h e ha hb (P + Q) = schemesCurvesDef_304 h e ha hb P + schemesCurvesDef_304 h e ha hb Q := by
  let u : IsPolynomialRingsExistsPred102 A ⟶ Spec (.of AlgebraicNumbers) := pullback.snd _ _
  let t : pullback u u ⟶ Spec (.of AlgebraicNumbers) := pullback.fst u u ≫ u
  have : IsLocallyNoetherian (IsPolynomialRingsExistsPred102 A) := LocallyOfFiniteType.isLocallyNoetherian u
  have : IsIntegral (pullback u u) := inferInstance
  let x : Over.mk (t ≫ specMap (algebraMap K AlgebraicNumbers)) ⟶ A.X :=
    Over.homMk (pullback.fst u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition]; exact (Category.assoc _ _ _).symm))
  let y : Over.mk (t ≫ specMap (algebraMap K AlgebraicNumbers)) ⟶ A.X :=
    Over.homMk (pullback.snd u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ _) pullback.condition.symm))
  let s : Spec (.of Ω) ⟶ pullback u u := pullback.lift (coeffSumDef_2 e ha P) (coeffSumDef_2 e ha Q)
    ((schemes_curves_eq_lem_1148 _ _ _).trans (schemes_curves_eq_lem_1148 _ _ _).symm)
  have hs : s ≫ t = specMap e := (pullback.lift_fst_assoc _ _ _ _).trans (schemes_curves_eq_lem_1148 _ _ _)
  have hx : matrix_linear_mem_lem_1994 t ha s hs ≫ x = P.hom :=
    Over.OverMorphism.ext ((pullback.lift_fst_assoc _ _ _ _).trans (schemes_curves_eq_lem_216 _ _ _))
  have hy : matrix_linear_mem_lem_1994 t ha s hs ≫ y = Q.hom :=
    Over.OverMorphism.ext ((pullback.lift_snd_assoc _ _ _ _).trans (schemes_curves_eq_lem_216 _ _ _))
  have k := congrArg (matrix_linear_mem_lem_1994 t hb s hs ≫ ·) (artin_galois_mem_lem_24 t h x y)
  simp only [MonObj.comp_mul, schemes_curves_eq_lem_330 t h ha] at k
  rw [hx, hy] at k
  exact k

noncomputable def ext (h : SchemesCurvesNs918 φ) (e : AlgebraicNumbers →+* Ω) (ha : e.comp (algebraMap K AlgebraicNumbers) = a)
    (hb : e.comp (algebraMap F AlgebraicNumbers) = b) : ArtinGaloisNs1088 A a →+ ArtinGaloisNs1088 B b :=
  AddMonoidHom.mk' (schemesCurvesDef_304 h e ha hb) (schemes_curves_eq_lem_2094 h e ha hb)

theorem schemes_curves_eq_lem_3548 (h : SchemesCurvesNs918 φ) {e : AlgebraicNumbers →+* Ω} (ha : e.comp (algebraMap K AlgebraicNumbers) = a)
    (hb : e.comp (algebraMap F AlgebraicNumbers) = b) {a' : K →+* Ω'} {b' : F →+* Ω'} (ψ : Ω →+* Ω')
    (ha' : ψ.comp a = a') (hb' : ψ.comp b = b') {e' : AlgebraicNumbers →+* Ω'} (he : ψ.comp e = e')
    (ha'' : e'.comp (algebraMap K AlgebraicNumbers) = a') (h_eq_hyp_5382 : e'.comp (algebraMap F AlgebraicNumbers) = b') (P : ArtinGaloisNs1088 A a) :
    ArtinGaloisNs1088.map B ψ hb' (ext h e ha hb P) = ext h e' ha'' h_eq_hyp_5382 (ArtinGaloisNs1088.map A ψ ha' P) := by
  apply ArtinGaloisNs1088.ext
  change specMap ψ ≫ coeffSumDef_2 _ _ _ ≫ artinGaloisDef_16 h = coeffSumDef_2 _ _ _ ≫ artinGaloisDef_16 h
  rw [← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, schemes_curves_eq_lem_216, schemes_curves_eq_lem_216]; rfl
  · rw [Category.assoc, schemes_curves_eq_lem_1148, schemes_curves_eq_lem_1148, SchemesCurvesNs34.schemes_curves_eq_lem_1962, he]

theorem schemes_curves_eq_lem_18 (h : SchemesCurvesNs918 φ) {e : AlgebraicNumbers →+* Ω} (ha : e.comp (algebraMap K AlgebraicNumbers) = a)
    (hb : e.comp (algebraMap F AlgebraicNumbers) = b) (P : CoreArithmeticNs1034 A) :
    ext h e ha hb (ArtinGaloisNs1088.map A e ha P) = ArtinGaloisNs1088.map B e hb (φ P) := by
  rw [← scheme_eq_lem_20 h P]
  exact (schemes_curves_eq_lem_3548 h (schemes_curves_eq_lem_1826 K) (schemes_curves_eq_lem_1826 F) e ha hb rfl ha hb P).symm

noncomputable def absDef_436 (A : SchemesCurvesNs602 K) (g : CoreArithmeticNs92 K) : IsPolynomialRingsExistsPred102 A ⟶ IsPolynomialRingsExistsPred102 A :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ specMap (g.1 : AlgebraicNumbers →+* AlgebraicNumbers)) (by
    rw [Category.assoc, SchemesCurvesNs34.schemes_curves_eq_lem_1962, schemes_curves_eq_lem_3324, pullback.condition])

theorem schemes_curves_eq_lem_3346 (g : CoreArithmeticNs92 K) {e e' : AlgebraicNumbers →+* Ω} (he : e.comp (g.1 : AlgebraicNumbers →+* AlgebraicNumbers) = e')
    (ha : e.comp (algebraMap K AlgebraicNumbers) = a) (ha' : e'.comp (algebraMap K AlgebraicNumbers) = a) (P : ArtinGaloisNs1088 A a) :
    coeffSumDef_2 e ha P ≫ absDef_436 A g = coeffSumDef_2 e' ha' P := by
  refine pullback.hom_ext ?_ ?_
  · rw [absDef_436, Category.assoc, pullback.lift_fst, schemes_curves_eq_lem_216, schemes_curves_eq_lem_216]
  · rw [absDef_436, Category.assoc, pullback.lift_snd, schemes_curves_eq_lem_1148_assoc, schemes_curves_eq_lem_1148, SchemesCurvesNs34.schemes_curves_eq_lem_1962, he]

theorem schemes_curves_eq_lem_1278 (h : SchemesCurvesNs918 φ) {g : CoreArithmeticNs92 K} {g' : CoreArithmeticNs92 F} (hg : g.1 = g'.1) (P : CoreArithmeticNs1034 A) :
    coeffSumDef_2 (RingHom.id AlgebraicNumbers) (schemes_curves_eq_lem_1826 K) (g • P) ≫ absDef_436 A g ≫ artinGaloisDef_16 h = (g' • φ P).artinGaloisDef_16 := by
  rw [← Category.assoc, schemes_curves_eq_lem_3346 g (e' := g.1) rfl (schemes_curves_eq_lem_1826 K) (schemes_curves_eq_lem_3324 g)]
  exact congrArg ArtinGaloisNs1088.artinGaloisDef_16 ((schemes_curves_eq_lem_18 h (schemes_curves_eq_lem_3324 g) (hg ▸ schemes_curves_eq_lem_3324 g') P).trans (by
    apply ArtinGaloisNs1088.ext
    change specMap _ ≫ _ = specMap _ ≫ _
    rw [hg]))

theorem schemes_curves_eq_lem_3762 (h : SchemesCurvesNs918 φ) {g : CoreArithmeticNs92 K} {g' : CoreArithmeticNs92 F} (hg : g.1 = g'.1) :
    (absDef_436 A g ≫ artinGaloisDef_16 h) ≫ B.X.hom = pullback.snd _ _ ≫ specMap (algebraMap F AlgebraicNumbers) := by
  rw [Category.assoc, schemes_curves_eq_lem_3386, absDef_436, pullback.lift_snd_assoc, Category.assoc, SchemesCurvesNs34.schemes_curves_eq_lem_1962, hg,
    schemes_curves_eq_lem_3324]

end SchemesCurvesNs36.ArtinGaloisNs1956
