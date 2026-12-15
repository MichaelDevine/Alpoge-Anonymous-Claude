import Proofs.SchemesCurves.AbelianSettingSchemesCurvesNs232
import Proofs.SchemesCurves.AbelianSettingSpecOver

namespace AbelianSetting.SchemesCurvesNs232

open CategoryTheory AlgebraicGeometry MonObj MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace SchemesCurvesProductNs

variable {K : Ground} (t : ℕ)

abbrev SchemesCurvesStruct : Type := Abelianization (FreeGroup (Fin t))

abbrev splitTorus (K : Ground) : Over (Spec (.of K)) :=
  (Spec (.of (MonoidAlgebra K (SchemesCurvesStruct t)))).asOver (Spec (.of K))

def schemesCurvesDef_270 (R : Type) [CommRing R] : (Fin t → Rˣ) ≃* (SchemesCurvesStruct t →* R) where
  toFun u := (Units.coeHom R).comp (Abelianization.lift (FreeGroup.lift u))
  invFun φ j := φ.toHomUnits (Abelianization.of (FreeGroup.of j))
  left_inv u := funext fun j => Units.ext (by simp)
  right_inv φ := by
    ext
    simp
  map_mul' u v := by
    ext
    simp

def schemesCurvesDef_622 {R : Type} [CommRing R] (i : K →+* R) (u : Fin t → Rˣ) : MonoidAlgebra K (SchemesCurvesStruct t) →+* R :=
  MonoidAlgebra.liftNCRingHom i (schemesCurvesDef_270 t R u) fun _ _ => Commute.all _ _

theorem schemes_curves_eq_lem_3404 {R S : Type} [CommRing R] [CommRing S] (i : K →+* R) (f : R →+* S) (u : Fin t → Rˣ) :
    schemesCurvesDef_622 t (f.comp i) (fun j => Units.map (f : R →* S) (u j)) = f.comp (schemesCurvesDef_622 t i u) := by
  refine MonoidAlgebra.ringHom_ext (fun a => ?_) fun m => ?_
  · simp [schemesCurvesDef_622]
  · have h : schemesCurvesDef_270 t S (fun j => Units.map (f : R →* S) (u j)) = (f : R →* S).comp (schemesCurvesDef_270 t R u) := by
      ext
      simp [schemesCurvesDef_270]
    simp [schemesCurvesDef_622, h]

def polynomialRingsDef_796 {R : Type} [CommRing R] (i : K →+* R) : (Fin t → Rˣ) ≃* (Over.mk (specMap i) ⟶ splitTorus t K) :=
  letI := i.toAlgebra
  (schemesCurvesDef_270 t R).trans ((MonoidAlgebra.liftMulEquiv (R := K) (M := SchemesCurvesStruct t) (A := R)).trans Spec.mapMulEquiv)

theorem schemes_curves_eq_lem_1576 {R : Type} [CommRing R] (i : K →+* R) (u : Fin t → Rˣ) :
    (polynomialRingsDef_796 t i u).left = Spec.map (CommRingCat.ofHom (schemesCurvesDef_622 t i u)) := by
  letI := i.toAlgebra
  have h : (polynomialRingsDef_796 t i u).left = Spec.map (CommRingCat.ofHom
      (MonoidAlgebra.lift K R (SchemesCurvesStruct t) (schemesCurvesDef_270 t R u)).toRingHom) := rfl
  rw [h]
  congr 2

section Product

variable {Y M N : Over (Spec (.of K))} [MonObj M] [MonObj N]

def schemesCurvesDef_32 : (Y ⟶ M ⊗ N) ≃* (Y ⟶ M) × (Y ⟶ N) where
  toFun P := (P ≫ fst M N, P ≫ snd M N)
  invFun Q := lift Q.1 Q.2
  left_inv P := by simp
  right_inv Q := by simp
  map_mul' P Q := Prod.ext (MonObj.mul_comp _ _ _) (MonObj.mul_comp _ _ _)

end Product

variable (A : AbelianVariety K)

def artin_galois_prop_lem_18 : SchemesCurvesNs232 K where
  toGrp := A.toGrp ⊗ Grp.mk (splitTorus t K)
  comm := inferInstanceAs (IsCommMonObj (A.X ⊗ splitTorus t K))
  base := A
  proj := fst _ _
  t := t
  convexMeasureDef_208 i := schemesCurvesDef_32.symm.toMonoidHom.comp ((MonoidHom.inr _ _).comp (polynomialRingsDef_796 t i).toMonoidHom)
  prop_fld_1644 {R S} _ _ i f u := by
    let h : Over.mk (specMap (f.comp i)) ⟶ Over.mk (specMap i) := Over.homMk (specMap f)
      (Spec.map_comp (CommRingCat.ofHom i) (CommRingCat.ofHom f)).symm
    have hτ : h ≫ polynomialRingsDef_796 t i u = polynomialRingsDef_796 t (f.comp i) fun j => Units.map (f : R →* S) (u j) := by
      apply Over.OverMorphism.ext
      rw [Over.comp_left, schemes_curves_eq_lem_1576, schemes_curves_eq_lem_1576, schemes_curves_eq_lem_3404]
      exact (Spec.map_comp (CommRingCat.ofHom (schemesCurvesDef_622 t i u)) (CommRingCat.ofHom f)).symm
    have key : h ≫ lift (1 : Over.mk (specMap i) ⟶ A.X) (polynomialRingsDef_796 t i u) =
        lift (1 : Over.mk (specMap (f.comp i)) ⟶ A.X) (polynomialRingsDef_796 t (f.comp i) fun j => Units.map (f : R →* S) (u j)) := by
      rw [comp_lift, MonObj.comp_one, hτ]
    have := congrArg CommaMorphism.left key
    exact this.symm
  inj_eq_fld i _ _ hab := (polynomialRingsDef_796 t i).injective (congrArg Prod.snd (schemesCurvesDef_32.symm.injective hab))
  exact i P := by
    constructor
    · intro hP
      refine ⟨(polynomialRingsDef_796 t i).symm (P ≫ snd _ _), ?_⟩
      apply schemesCurvesDef_32.injective
      simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply, MonoidHom.inr_apply,
        MulEquiv.apply_symm_apply]
      exact Prod.ext hP.symm rfl
    · rintro ⟨u, rfl⟩
      exact congrArg Prod.fst (schemesCurvesDef_32.apply_symm_apply ((1 : _ ⟶ A.X), polynomialRingsDef_796 t i u))
  schemes_curves_prop_of_ideal_lem_288 x := ⟨⊤, (⊤ : A.X.left.Opens).ι ≫ (lift (𝟙 A.X) (toUnit A.X ≫ η[splitTorus t K])).left, trivial, by
    change _ ≫ _ ≫ (fst A.X (splitTorus t K)).left = _
    rw [← Over.comp_left, lift_fst, Over.id_left, Category.comp_id]⟩

end SchemesCurvesProductNs

open SchemesCurvesProductNs in
theorem schemes_curves_eq_lem_2630 : SchemesCurvesProductNs := fun _ A t => ⟨artin_galois_prop_lem_18 t A, rfl, rfl⟩

end

end AbelianSetting.SchemesCurvesNs232
