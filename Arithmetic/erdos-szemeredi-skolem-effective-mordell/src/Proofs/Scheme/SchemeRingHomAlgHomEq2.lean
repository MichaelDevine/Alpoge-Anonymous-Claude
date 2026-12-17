import Proofs.General.AuxModule4
import Proofs.Scheme.SchemeNumberFieldAlgHom
import Proofs.MvPolynomial.MvpolyPolyRingHom37
import Proofs.IntermediateField.IntermediateFieldMvpolyLocalizationNonempty
import Proofs.MvPolynomial.MvpolyRingHomComplexEq3
import Proofs.NumberField.NumberFieldRingHomComplex
import Proofs.Matrix.MatrixFilter
import Proofs.Scheme.SchemeRingHomAlgHom5
import Proofs.Scheme.SchemeRingHomEq

namespace AuxNs372.aux_sym_6736

open AuxNs1944 CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F : AuxStruct297} {A : AuxNs4256 K} {B : AuxNs4256 F}

theorem eq_of_scheme_lem_177 {W Y S : Scheme.{0}} (t : W ⟶ Spec (.of aux_sym_4014)) [LocallyOfFiniteType t]
    [IsReduced W] (i : Y ⟶ S) [IsSeparated i] {f g : W ⟶ Y} (h : f ≫ i = g ≫ i)
    (H : ∀ s : Spec (.of aux_sym_4014) ⟶ W, s ≫ t = 𝟙 _ → s ≫ f = s ≫ g) : f = g := by
  have : JacobsonSpace W := LocallyOfFiniteType.jacobsonSpace t
  refine ext_of_fromSpecResidueField_eq f g i (closedPoints W) ?_ (fun x hx => ?_) h
  · rw [dense_iff_closure_eq, closure_closedPoints]
  · rw [← cancel_epi (Spec.map (residueFieldIsoBase t x hx).hom), ← Category.assoc,
      ← Category.assoc]
    exact H (pointOfClosedPoint t x hx) (pointOfClosedPoint_comp t x hx)

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω'] {a : K →+* Ω} {b : F →+* Ω}

noncomputable def schemeDef_182 (m : Spec (.of Ω) ⟶ A.X.left) (h : m ≫ A.X.hom = schemeRingHomDef_27 a) : aux_sym_3628 A a :=
  auxDef_44 (Over.homMk m h)

theorem aux_lem_32278 {f g : aux_sym_2528 A ⟶ B.X.left} (h : f ≫ B.X.hom = g ≫ B.X.hom)
    (H : ∀ P : AuxStruct92 A, aux_decl_349 (RingHom.id aux_sym_4014) (aux_sym_5118 K) P ≫ f = aux_decl_349 (RingHom.id aux_sym_4014) (aux_sym_5118 K) P ≫ g) : f = g := by
  refine eq_of_scheme_lem_177 (pullback.snd _ _) B.X.hom h fun s hs => ?_
  have e : s = aux_decl_349 (RingHom.id aux_sym_4014) (aux_sym_5118 K) (schemeDef_182 (s ≫ pullback.fst _ _)
      (by rw [Category.assoc, pullback.condition, reassoc_of% hs])) :=
    pullback.hom_ext (by rw [eq_of_ring_hom_alg_hom_lem_6]; rfl) (by rw [eq_of_ring_hom_alg_hom_lem_17, aux_eq_lem_3547, hs])
  rw [e]
  exact H _

variable {φ φ' : AuxStruct92 A →+ AuxStruct92 B}

noncomputable def aux_decl_92 (h : AuxNs6412 φ) : aux_sym_2528 A ⟶ B.X.left := h.choose

@[reassoc] theorem alg_hom_eq_lem_343 (h : AuxNs6412 φ) :
    aux_decl_92 h ≫ B.X.hom = pullback.snd _ _ ≫ schemeRingHomDef_27 (algebraMap F aux_sym_4014) := h.choose_spec.1

theorem ring_hom_eq_lem_92 (h : AuxNs6412 φ) (P : AuxStruct92 A) : aux_decl_349 (RingHom.id aux_sym_4014) (aux_sym_5118 K) P ≫ aux_decl_92 h = (φ P).aux_decl_92 :=
  (h.choose_spec.2 P _ (eq_of_ring_hom_alg_hom_lem_6 _ _ _) (by rw [eq_of_ring_hom_alg_hom_lem_17, aux_eq_lem_3547])).symm

noncomputable def ringHomAlgHomDef_32 (h : AuxNs6412 φ) (e : aux_sym_4014 →+* Ω) (ha : e.comp (algebraMap K aux_sym_4014) = a)
    (hb : e.comp (algebraMap F aux_sym_4014) = b) (P : aux_sym_3628 A a) : aux_sym_3628 B b :=
  schemeDef_182 (aux_decl_349 e ha P ≫ aux_decl_92 h) (by
    rw [Category.assoc, alg_hom_eq_lem_343, eq_of_ring_hom_alg_hom_lem_17_assoc, AuxNs335.aux_eq_lem_7905, hb])

theorem ring_hom_eq_lem_11 (h : AuxNs6412 φ) (P : AuxStruct92 A) : ringHomAlgHomDef_32 h (RingHom.id aux_sym_4014) (aux_sym_5118 K) (aux_sym_5118 F) P = φ P :=
  aux_sym_3628.ext (ring_hom_eq_lem_92 h P)

section Add
variable {T : Scheme.{0}} (t : T ⟶ Spec (.of aux_sym_4014))

noncomputable def val (h : AuxNs6412 φ) (x : Over.mk (t ≫ schemeRingHomDef_27 (algebraMap K aux_sym_4014)) ⟶ A.X) :
    Over.mk (t ≫ schemeRingHomDef_27 (algebraMap F aux_sym_4014)) ⟶ B.X :=
  Over.homMk (pullback.lift x.left t (Over.w x) ≫ aux_decl_92 h) ((Category.assoc _ _ _).trans (by
    rw [alg_hom_eq_lem_343, pullback.lift_snd_assoc]; rfl))

theorem of_scheme_ring_hom_lem (h : AuxNs6412 φ) {e : aux_sym_4014 →+* Ω} (ha : e.comp (algebraMap K aux_sym_4014) = a)
    (hb : e.comp (algebraMap F aux_sym_4014) = b) (s : Spec (.of Ω) ⟶ T) (hs : s ≫ t = schemeRingHomDef_27 e)
    (x : Over.mk (t ≫ schemeRingHomDef_27 (algebraMap K aux_sym_4014)) ⟶ A.X) :
    aux_sym_7916 t hb s hs ≫ val t h x =
      (ringHomAlgHomDef_32 h e ha hb (auxDef_44 (aux_sym_7916 t ha s hs ≫ x))).hom := by
  apply Over.OverMorphism.ext
  change s ≫ pullback.lift _ _ _ ≫ aux_decl_92 h = aux_decl_349 _ _ _ ≫ aux_decl_92 h
  rw [← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, eq_of_ring_hom_alg_hom_lem_6]; rfl
  · rw [Category.assoc, pullback.lift_snd, eq_of_ring_hom_alg_hom_lem_17, hs]

theorem aux_lem_585 [LocallyOfFiniteType t] [IsReduced T] (h : AuxNs6412 φ)
    (x y : Over.mk (t ≫ schemeRingHomDef_27 (algebraMap K aux_sym_4014)) ⟶ A.X) :
    val t h (x * y) = val t h x * val t h y := by
  apply Over.OverMorphism.ext
  refine eq_of_scheme_lem_177 t B.X.hom ((Over.w _).trans (Over.w _).symm) fun s hs => ?_
  have hs' : s ≫ t = schemeRingHomDef_27 (RingHom.id aux_sym_4014) := by rw [hs, aux_eq_lem_3547]
  have k : aux_sym_7916 t (aux_sym_5118 F) s hs' ≫ val t h (x * y) =
      aux_sym_7916 t (aux_sym_5118 F) s hs' ≫ (val t h x * val t h y) := by
    rw [MonObj.comp_mul, of_scheme_ring_hom_lem t h (aux_sym_5118 K), of_scheme_ring_hom_lem t h (aux_sym_5118 K),
      of_scheme_ring_hom_lem t h (aux_sym_5118 K), ring_hom_eq_lem_11, ring_hom_eq_lem_11, ring_hom_eq_lem_11, MonObj.comp_mul]
    exact congrArg aux_sym_3628.hom (φ.map_add _ _)
  exact congrArg CommaMorphism.left k

end Add

theorem eq_of_ring_hom_alg_hom_lem_26 (h : AuxNs6412 φ) (e : aux_sym_4014 →+* Ω) (ha : e.comp (algebraMap K aux_sym_4014) = a)
    (hb : e.comp (algebraMap F aux_sym_4014) = b) (P Q : aux_sym_3628 A a) :
    ringHomAlgHomDef_32 h e ha hb (P + Q) = ringHomAlgHomDef_32 h e ha hb P + ringHomAlgHomDef_32 h e ha hb Q := by
  let u : aux_sym_2528 A ⟶ Spec (.of aux_sym_4014) := pullback.snd _ _
  let t : pullback u u ⟶ Spec (.of aux_sym_4014) := pullback.fst u u ≫ u
  have : IsLocallyNoetherian (aux_sym_2528 A) := LocallyOfFiniteType.isLocallyNoetherian u
  have : IsIntegral (pullback u u) := inferInstance
  let x : Over.mk (t ≫ schemeRingHomDef_27 (algebraMap K aux_sym_4014)) ⟶ A.X :=
    Over.homMk (pullback.fst u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition]; exact (Category.assoc _ _ _).symm))
  let y : Over.mk (t ≫ schemeRingHomDef_27 (algebraMap K aux_sym_4014)) ⟶ A.X :=
    Over.homMk (pullback.snd u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ _) pullback.condition.symm))
  let s : Spec (.of Ω) ⟶ pullback u u := pullback.lift (aux_decl_349 e ha P) (aux_decl_349 e ha Q)
    ((eq_of_ring_hom_alg_hom_lem_17 _ _ _).trans (eq_of_ring_hom_alg_hom_lem_17 _ _ _).symm)
  have hs : s ≫ t = schemeRingHomDef_27 e := (pullback.lift_fst_assoc _ _ _ _).trans (eq_of_ring_hom_alg_hom_lem_17 _ _ _)
  have hx : aux_sym_7916 t ha s hs ≫ x = P.hom :=
    Over.OverMorphism.ext ((pullback.lift_fst_assoc _ _ _ _).trans (eq_of_ring_hom_alg_hom_lem_6 _ _ _))
  have hy : aux_sym_7916 t ha s hs ≫ y = Q.hom :=
    Over.OverMorphism.ext ((pullback.lift_snd_assoc _ _ _ _).trans (eq_of_ring_hom_alg_hom_lem_6 _ _ _))
  have k := congrArg (aux_sym_7916 t hb s hs ≫ ·) (aux_lem_585 t h x y)
  simp only [MonObj.comp_mul, of_scheme_ring_hom_lem t h ha] at k
  rw [hx, hy] at k
  exact k

noncomputable def ext (h : AuxNs6412 φ) (e : aux_sym_4014 →+* Ω) (ha : e.comp (algebraMap K aux_sym_4014) = a)
    (hb : e.comp (algebraMap F aux_sym_4014) = b) : aux_sym_3628 A a →+ aux_sym_3628 B b :=
  AddMonoidHom.mk' (ringHomAlgHomDef_32 h e ha hb) (eq_of_ring_hom_alg_hom_lem_26 h e ha hb)

theorem eq_of_ring_hom_alg_hom_lem_46 (h : AuxNs6412 φ) {e : aux_sym_4014 →+* Ω} (ha : e.comp (algebraMap K aux_sym_4014) = a)
    (hb : e.comp (algebraMap F aux_sym_4014) = b) {a' : K →+* Ω'} {b' : F →+* Ω'} (ψ : Ω →+* Ω')
    (ha' : ψ.comp a = a') (hb' : ψ.comp b = b') {e' : aux_sym_4014 →+* Ω'} (he : ψ.comp e = e')
    (ha'' : e'.comp (algebraMap K aux_sym_4014) = a') (h_step_30975 : e'.comp (algebraMap F aux_sym_4014) = b') (P : aux_sym_3628 A a) :
    aux_sym_3628.map B ψ hb' (ext h e ha hb P) = ext h e' ha'' h_step_30975 (aux_sym_3628.map A ψ ha' P) := by
  apply aux_sym_3628.ext
  change schemeRingHomDef_27 ψ ≫ aux_decl_349 _ _ _ ≫ aux_decl_92 h = aux_decl_349 _ _ _ ≫ aux_decl_92 h
  rw [← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, eq_of_ring_hom_alg_hom_lem_6, eq_of_ring_hom_alg_hom_lem_6]; rfl
  · rw [Category.assoc, eq_of_ring_hom_alg_hom_lem_17, eq_of_ring_hom_alg_hom_lem_17, AuxNs335.aux_eq_lem_7905, he]

theorem aux_eq_lem_62 (h : AuxNs6412 φ) {e : aux_sym_4014 →+* Ω} (ha : e.comp (algebraMap K aux_sym_4014) = a)
    (hb : e.comp (algebraMap F aux_sym_4014) = b) (P : AuxStruct92 A) :
    ext h e ha hb (aux_sym_3628.map A e ha P) = aux_sym_3628.map B e hb (φ P) := by
  rw [← ring_hom_eq_lem_11 h P]
  exact (eq_of_ring_hom_alg_hom_lem_46 h (aux_sym_5118 K) (aux_sym_5118 F) e ha hb rfl ha hb P).symm

noncomputable def aux_sym_8248 (A : AuxNs4256 K) (g : AuxNs181 K) : aux_sym_2528 A ⟶ aux_sym_2528 A :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ schemeRingHomDef_27 (g.1 : aux_sym_4014 →+* aux_sym_4014)) (by
    rw [Category.assoc, AuxNs335.aux_eq_lem_7905, ring_hom_alg_hom_eq_lem_40, pullback.condition])

theorem eq_of_ring_hom_alg_hom_lem_44 (g : AuxNs181 K) {e e' : aux_sym_4014 →+* Ω} (he : e.comp (g.1 : aux_sym_4014 →+* aux_sym_4014) = e')
    (ha : e.comp (algebraMap K aux_sym_4014) = a) (ha' : e'.comp (algebraMap K aux_sym_4014) = a) (P : aux_sym_3628 A a) :
    aux_decl_349 e ha P ≫ aux_sym_8248 A g = aux_decl_349 e' ha' P := by
  refine pullback.hom_ext ?_ ?_
  · rw [aux_sym_8248, Category.assoc, pullback.lift_fst, eq_of_ring_hom_alg_hom_lem_6, eq_of_ring_hom_alg_hom_lem_6]
  · rw [aux_sym_8248, Category.assoc, pullback.lift_snd, eq_of_ring_hom_alg_hom_lem_17_assoc, eq_of_ring_hom_alg_hom_lem_17, AuxNs335.aux_eq_lem_7905, he]

theorem ring_hom_eq_lem_42 (h : AuxNs6412 φ) {g : AuxNs181 K} {g' : AuxNs181 F} (hg : g.1 = g'.1) (P : AuxStruct92 A) :
    aux_decl_349 (RingHom.id aux_sym_4014) (aux_sym_5118 K) (g • P) ≫ aux_sym_8248 A g ≫ aux_decl_92 h = (g' • φ P).aux_decl_92 := by
  rw [← Category.assoc, eq_of_ring_hom_alg_hom_lem_44 g (e' := g.1) rfl (aux_sym_5118 K) (ring_hom_alg_hom_eq_lem_40 g)]
  exact congrArg aux_sym_3628.aux_decl_92 ((aux_eq_lem_62 h (ring_hom_alg_hom_eq_lem_40 g) (hg ▸ ring_hom_alg_hom_eq_lem_40 g') P).trans (by
    apply aux_sym_3628.ext
    change schemeRingHomDef_27 _ ≫ _ = schemeRingHomDef_27 _ ≫ _
    rw [hg]))

theorem alg_hom_eq_lem_385 (h : AuxNs6412 φ) {g : AuxNs181 K} {g' : AuxNs181 F} (hg : g.1 = g'.1) :
    (aux_sym_8248 A g ≫ aux_decl_92 h) ≫ B.X.hom = pullback.snd _ _ ≫ schemeRingHomDef_27 (algebraMap F aux_sym_4014) := by
  rw [Category.assoc, alg_hom_eq_lem_343, aux_sym_8248, pullback.lift_snd_assoc, Category.assoc, AuxNs335.aux_eq_lem_7905, hg,
    ring_hom_alg_hom_eq_lem_40]

end AuxNs372.aux_sym_6736
