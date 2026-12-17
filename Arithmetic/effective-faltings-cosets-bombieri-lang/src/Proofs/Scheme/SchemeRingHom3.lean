import Proofs.Scheme.SchemeNumberFieldMvpolyDefs3
import Proofs.Scheme.SchemeMvpolyRingHom3

namespace AuxNs4536.AuxNs1624

open CategoryTheory AlgebraicGeometry MonObj MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace AuxNs4906

variable {K : aux_decl_563} (t : ℕ)

abbrev auxDef_19 : Type := Abelianization (FreeGroup (Fin t))

abbrev schemeDef_175 (K : aux_decl_563) : Over (Spec (.of K)) :=
  (Spec (.of (MonoidAlgebra K (auxDef_19 t)))).asOver (Spec (.of K))

def auxDef_4325 (R : Type) [CommRing R] : (Fin t → Rˣ) ≃* (auxDef_19 t →* R) where
  toFun u := (Units.coeHom R).comp (Abelianization.lift (FreeGroup.lift u))
  invFun φ j := φ.toHomUnits (Abelianization.of (FreeGroup.of j))
  left_inv u := funext fun j => Units.ext (by simp)
  right_inv φ := by
    ext
    simp
  map_mul' u v := by
    ext
    simp

def ringHomDef_115 {R : Type} [CommRing R] (i : K →+* R) (u : Fin t → Rˣ) : MonoidAlgebra K (auxDef_19 t) →+* R :=
  MonoidAlgebra.liftNCRingHom i (auxDef_4325 t R u) fun _ _ => Commute.all _ _

theorem eq_of_ring_hom_lem_379 {R S : Type} [CommRing R] [CommRing S] (i : K →+* R) (f : R →+* S) (u : Fin t → Rˣ) :
    ringHomDef_115 t (f.comp i) (fun j => Units.map (f : R →* S) (u j)) = f.comp (ringHomDef_115 t i u) := by
  refine MonoidAlgebra.ringHom_ext (fun a => ?_) fun m => ?_
  · simp [ringHomDef_115]
  · have h : auxDef_4325 t S (fun j => Units.map (f : R →* S) (u j)) = (f : R →* S).comp (auxDef_4325 t R u) := by
      ext
      simp [auxDef_4325]
    simp [ringHomDef_115, h]

def auxDef_8654 {R : Type} [CommRing R] (i : K →+* R) : (Fin t → Rˣ) ≃* (Over.mk (schemeRingHomDef_27 i) ⟶ schemeDef_175 t K) :=
  letI := i.toAlgebra
  (auxDef_4325 t R).trans ((MonoidAlgebra.liftMulEquiv (R := K) (M := auxDef_19 t) (A := R)).trans Spec.mapMulEquiv)

theorem scheme_eq_of_ring_hom_lem_6 {R : Type} [CommRing R] (i : K →+* R) (u : Fin t → Rˣ) :
    (auxDef_8654 t i u).left = Spec.map (CommRingCat.ofHom (ringHomDef_115 t i u)) := by
  letI := i.toAlgebra
  have h : (auxDef_8654 t i u).left = Spec.map (CommRingCat.ofHom
      (MonoidAlgebra.lift K R (auxDef_19 t) (auxDef_4325 t R u)).toRingHom) := rfl
  rw [h]
  congr 2

section Product

variable {Y M N : Over (Spec (.of K))} [MonObj M] [MonObj N]

def auxDef_254 : (Y ⟶ M ⊗ N) ≃* (Y ⟶ M) × (Y ⟶ N) where
  toFun P := (P ≫ fst M N, P ≫ snd M N)
  invFun Q := lift Q.1 Q.2
  left_inv P := by simp
  right_inv Q := by simp
  map_mul' P Q := Prod.ext (MonObj.mul_comp _ _ _) (MonObj.mul_comp _ _ _)

end Product

variable (A : AuxNs6036 K)

def aux_decl_263 : AuxNs1624 K where
  toGrp := A.toGrp ⊗ Grp.mk (schemeDef_175 t K)
  comm := inferInstanceAs (IsCommMonObj (A.X ⊗ schemeDef_175 t K))
  base := A
  proj := fst _ _
  t := t
  aux_sym_2624 i := auxDef_254.symm.toMonoidHom.comp ((MonoidHom.inr _ _).comp (auxDef_8654 t i).toMonoidHom)
  ring_hom_fld_6 {R S} _ _ i f u := by
    let h : Over.mk (schemeRingHomDef_27 (f.comp i)) ⟶ Over.mk (schemeRingHomDef_27 i) := Over.homMk (schemeRingHomDef_27 f)
      (Spec.map_comp (CommRingCat.ofHom i) (CommRingCat.ofHom f)).symm
    have hτ : h ≫ auxDef_8654 t i u = auxDef_8654 t (f.comp i) fun j => Units.map (f : R →* S) (u j) := by
      apply Over.OverMorphism.ext
      rw [Over.comp_left, scheme_eq_of_ring_hom_lem_6, scheme_eq_of_ring_hom_lem_6, eq_of_ring_hom_lem_379]
      exact (Spec.map_comp (CommRingCat.ofHom (ringHomDef_115 t i u)) (CommRingCat.ofHom f)).symm
    have key : h ≫ lift (1 : Over.mk (schemeRingHomDef_27 i) ⟶ A.X) (auxDef_8654 t i u) =
        lift (1 : Over.mk (schemeRingHomDef_27 (f.comp i)) ⟶ A.X) (auxDef_8654 t (f.comp i) fun j => Units.map (f : R →* S) (u j)) := by
      rw [comp_lift, MonObj.comp_one, hτ]
    have := congrArg CommaMorphism.left key
    exact this.symm
  fld_2189 i _ _ hab := (auxDef_8654 t i).injective (congrArg Prod.snd (auxDef_254.symm.injective hab))
  exact i P := by
    constructor
    · intro hP
      refine ⟨(auxDef_8654 t i).symm (P ≫ snd _ _), ?_⟩
      apply auxDef_254.injective
      simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply, MonoidHom.inr_apply,
        MulEquiv.apply_symm_apply]
      exact Prod.ext hP.symm rfl
    · rintro ⟨u, rfl⟩
      exact congrArg Prod.fst (auxDef_254.apply_symm_apply ((1 : _ ⟶ A.X), auxDef_8654 t i u))
  aux_sym_8354 x := ⟨⊤, (⊤ : A.X.left.Opens).ι ≫ (lift (𝟙 A.X) (toUnit A.X ≫ η[schemeDef_175 t K])).left, trivial, by
    change _ ≫ _ ≫ (fst A.X (schemeDef_175 t K)).left = _
    rw [← Over.comp_left, lift_fst, Over.id_left, Category.comp_id]⟩

end AuxNs4906

open AuxNs4906 in
theorem aux_lem_21495 : AuxNs4906 := fun _ A t => ⟨aux_decl_263 t A, rfl, rfl⟩

end

end AuxNs4536.AuxNs1624
