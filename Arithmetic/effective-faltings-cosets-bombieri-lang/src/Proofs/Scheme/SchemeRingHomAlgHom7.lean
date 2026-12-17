import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.ExtremalEpi
import Proofs.Scheme.SchemeNumberFieldRingHom5

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs6036

open CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F : intermediateFieldDef_80} {A : AuxNs4790 K} {B : AuxNs4790 F}

noncomputable abbrev schemeAlgHomDef_10 (A : AuxNs4790 K) : Scheme.{0} :=
  pullback A.X.hom (schemeRingHomDef_28 (algebraMap K auxDef_6726))

instance : IsIntegral (schemeAlgHomDef_10 A) :=
  GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω'] {a : K →+* Ω} {b : F →+* Ω}

def auxDef_2455 (x : schemeRingHomDef_17 a ⟶ A.X) : AuxNs5425 A a := Additive.ofMul x

theorem ring_hom_alg_hom_eq_lem_5 (K : intermediateFieldDef_80) :
    (RingHom.id auxDef_6726).comp (algebraMap K auxDef_6726) = algebraMap K auxDef_6726 := rfl

noncomputable def aux_sym_8918 (e : auxDef_6726 →+* Ω) (ha : e.comp (algebraMap K auxDef_6726) = a)
    (P : AuxNs5425 A a) :
    Spec (.of Ω) ⟶ schemeAlgHomDef_10 A :=
  pullback.lift P.schemeRingHomDef (schemeRingHomDef_28 e) (by
    rw [eq_of_ring_hom_lem_15, eq_of_ring_hom_lem_136, ha])

@[reassoc] theorem eq_of_ring_hom_alg_hom_lem_10 (e : auxDef_6726 →+* Ω) (ha : e.comp (algebraMap K auxDef_6726) = a)
    (P : AuxNs5425 A a) :
    aux_sym_8918 e ha P ≫ pullback.fst _ _ = P.schemeRingHomDef := pullback.lift_fst _ _ _

@[reassoc] theorem eq_of_ring_hom_alg_hom_lem_18 (e : auxDef_6726 →+* Ω) (ha : e.comp (algebraMap K auxDef_6726) = a)
    (P : AuxNs5425 A a) :
    aux_sym_8918 e ha P ≫ pullback.snd _ _ = schemeRingHomDef_28 e := pullback.lift_snd _ _ _

theorem ring_hom_eq_lem_86 (R : Type) [CommRing R] : schemeRingHomDef_28 (RingHom.id R) = 𝟙 _ := by
  simp [schemeRingHomDef_28]

variable {φ φ' : auxDef_4766 A →+ auxDef_4766 B}
section Add
variable {T : Scheme.{0}} (t : T ⟶ Spec (.of auxDef_6726))

noncomputable def schemeRingHomAlgHomDef_3 {e : auxDef_6726 →+* Ω} (ha : e.comp (algebraMap K auxDef_6726) = a)
    (s : Spec (.of Ω) ⟶ T) (hs : s ≫ t = schemeRingHomDef_28 e) :
    schemeRingHomDef_17 a ⟶ Over.mk (t ≫ schemeRingHomDef_28 (algebraMap K auxDef_6726)) :=
  Over.homMk s (by
    change s ≫ t ≫ _ = schemeRingHomDef_28 a
    rw [reassoc_of% hs, eq_of_ring_hom_lem_136, ha])

end Add

end aux_sym_4781.AuxNs6036

end

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs6036

open CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F : intermediateFieldDef_80} {A : AuxNs4790 K} {B : AuxNs4790 F}

theorem eq_of_scheme_lem_236 {W Y S : Scheme.{0}} (t : W ⟶ Spec (.of auxDef_6726))
    [LocallyOfFiniteType t]
    [IsReduced W] (i : Y ⟶ S) [IsSeparated i] {f g : W ⟶ Y} (h : f ≫ i = g ≫ i)
    (H : ∀ s : Spec (.of auxDef_6726) ⟶ W, s ≫ t = 𝟙 _ → s ≫ f = s ≫ g) : f = g := by
  have : JacobsonSpace W := LocallyOfFiniteType.jacobsonSpace t
  refine ext_of_fromSpecResidueField_eq f g i (closedPoints W) ?_ (fun x hx => ?_) h
  · rw [dense_iff_closure_eq, closure_closedPoints]
  · rw [← cancel_epi (Spec.map (residueFieldIsoBase t x hx).hom), ← Category.assoc,
      ← Category.assoc]
    exact H (pointOfClosedPoint t x hx) (pointOfClosedPoint_comp t x hx)

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω'] {a : K →+* Ω} {b : F →+* Ω}

noncomputable def schemeDef_201 (m : Spec (.of Ω) ⟶ A.X.left)
    (h : m ≫ A.X.hom = schemeRingHomDef_28 a) : AuxNs5425 A a :=
  auxDef_2455 (Over.homMk m h)

theorem eq_of_ring_hom_lem_159 {f g : schemeAlgHomDef_10 A ⟶ B.X.left} (h : f ≫ B.X.hom = g ≫ B.X.hom)
    (H : ∀ P : auxDef_4766 A,
      aux_sym_8918 (RingHom.id auxDef_6726) (ring_hom_alg_hom_eq_lem_5 K) P ≫ f = aux_sym_8918
      (RingHom.id auxDef_6726) (ring_hom_alg_hom_eq_lem_5 K) P ≫ g) : f = g := by
  refine eq_of_scheme_lem_236 (pullback.snd _ _) B.X.hom h fun s hs => ?_
  have e : s = aux_sym_8918 (RingHom.id auxDef_6726) (ring_hom_alg_hom_eq_lem_5 K)
    (schemeDef_201 (s ≫ pullback.fst _ _)
      (by rw [Category.assoc, pullback.condition, reassoc_of% hs])) :=
    pullback.hom_ext (by rw [eq_of_ring_hom_alg_hom_lem_10]; rfl) (by rw [eq_of_ring_hom_alg_hom_lem_18, ring_hom_eq_lem_86, hs])
  rw [e]
  exact H _

variable {φ φ' : auxDef_4766 A →+ auxDef_4766 B}

noncomputable def auxDef_8077 (h : AuxNs3622 φ) : schemeAlgHomDef_10 A ⟶ B.X.left := h.choose

@[reassoc] theorem alg_hom_eq_lem_323 (h : AuxNs3622 φ) :
    auxDef_8077 h ≫ B.X.hom = pullback.snd _ _ ≫ schemeRingHomDef_28 (algebraMap F auxDef_6726) :=
      h.choose_spec.1

theorem ring_hom_lem_15 (h : AuxNs3622 φ) (P : auxDef_4766 A) :
    aux_sym_8918 (RingHom.id auxDef_6726) (ring_hom_alg_hom_eq_lem_5 K) P ≫ auxDef_8077 h =
    (φ P).schemeRingHomDef :=
  (h.choose_spec.2 P _ (eq_of_ring_hom_alg_hom_lem_10 _ _ _) (by rw [eq_of_ring_hom_alg_hom_lem_18, ring_hom_eq_lem_86])).symm

noncomputable def ringHomAlgHomDef_18 (h : AuxNs3622 φ) (e : auxDef_6726 →+* Ω)
    (ha : e.comp (algebraMap K auxDef_6726) = a)
    (hb : e.comp (algebraMap F auxDef_6726) = b) (P : AuxNs5425 A a) : AuxNs5425 B b :=
  schemeDef_201 (aux_sym_8918 e ha P ≫ auxDef_8077 h) (by
    rw [Category.assoc, alg_hom_eq_lem_323, eq_of_ring_hom_alg_hom_lem_18_assoc, eq_of_ring_hom_lem_136,
      hb])

theorem ring_hom_eq_lem_20 (h : AuxNs3622 φ) (P : auxDef_4766 A) :
    ringHomAlgHomDef_18 h (RingHom.id auxDef_6726) (ring_hom_alg_hom_eq_lem_5 K)
    (ring_hom_alg_hom_eq_lem_5 F) P = φ P :=
  AuxNs5425.ext (ring_hom_lem_15 h P)

section Add
variable {T : Scheme.{0}} (t : T ⟶ Spec (.of auxDef_6726))

noncomputable def algHomDef_180 (h : AuxNs3622 φ)
    (x : Over.mk (t ≫ schemeRingHomDef_28 (algebraMap K auxDef_6726)) ⟶ A.X) :
    Over.mk (t ≫ schemeRingHomDef_28 (algebraMap F auxDef_6726)) ⟶ B.X :=
  Over.homMk (pullback.lift x.left t (Over.w x) ≫ auxDef_8077 h) ((Category.assoc _ _ _).trans (by
    rw [alg_hom_eq_lem_323, pullback.lift_snd_assoc]; rfl))

theorem of_scheme_ring_hom_lem_3 (h : AuxNs3622 φ) {e : auxDef_6726 →+* Ω}
    (ha : e.comp (algebraMap K auxDef_6726) = a)
    (hb : e.comp (algebraMap F auxDef_6726) = b) (s : Spec (.of Ω) ⟶ T) (hs : s ≫ t = schemeRingHomDef_28 e)
    (x : Over.mk (t ≫ schemeRingHomDef_28 (algebraMap K auxDef_6726)) ⟶ A.X) :
    schemeRingHomAlgHomDef_3 t hb s hs ≫ algHomDef_180 t h x =
      (ringHomAlgHomDef_18 h e ha hb (auxDef_2455 (schemeRingHomAlgHomDef_3 t ha s hs ≫ x))).aux_sym_4280 := by
  apply Over.OverMorphism.ext
  change s ≫ pullback.lift _ _ _ ≫ auxDef_8077 h = aux_sym_8918 _ _ _ ≫ auxDef_8077 h
  rw [← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, eq_of_ring_hom_alg_hom_lem_10]; rfl
  · rw [Category.assoc, pullback.lift_snd, eq_of_ring_hom_alg_hom_lem_18, hs]

theorem eq_of_alg_hom_lem_89 [LocallyOfFiniteType t] [IsReduced T] (h : AuxNs3622 φ)
    (x y : Over.mk (t ≫ schemeRingHomDef_28 (algebraMap K auxDef_6726)) ⟶ A.X) :
    algHomDef_180 t h (x * y) = algHomDef_180 t h x * algHomDef_180 t h y := by
  apply Over.OverMorphism.ext
  refine eq_of_scheme_lem_236 t B.X.hom ((Over.w _).trans (Over.w _).symm) fun s hs => ?_
  have hs' : s ≫ t = schemeRingHomDef_28 (RingHom.id auxDef_6726) := by rw [hs, ring_hom_eq_lem_86]
  have k : schemeRingHomAlgHomDef_3 t (ring_hom_alg_hom_eq_lem_5 F) s hs' ≫ algHomDef_180 t h (x * y) =
      schemeRingHomAlgHomDef_3 t (ring_hom_alg_hom_eq_lem_5 F) s hs' ≫
        (algHomDef_180 t h x * algHomDef_180 t h y) := by
    rw [MonObj.comp_mul, of_scheme_ring_hom_lem_3 t h (ring_hom_alg_hom_eq_lem_5 K),
      of_scheme_ring_hom_lem_3 t h (ring_hom_alg_hom_eq_lem_5 K),
      of_scheme_ring_hom_lem_3 t h (ring_hom_alg_hom_eq_lem_5 K), ring_hom_eq_lem_20,
        ring_hom_eq_lem_20, ring_hom_eq_lem_20, MonObj.comp_mul]
    exact congrArg AuxNs5425.aux_sym_4280 (φ.map_add _ _)
  exact congrArg CommaMorphism.left k

end Add

theorem eq_of_ring_hom_alg_hom_lem_4 (h : AuxNs3622 φ) (e : auxDef_6726 →+* Ω)
    (ha : e.comp (algebraMap K auxDef_6726) = a)
    (hb : e.comp (algebraMap F auxDef_6726) = b) (P Q : AuxNs5425 A a) :
    ringHomAlgHomDef_18 h e ha hb (P + Q) = ringHomAlgHomDef_18 h e ha hb P + ringHomAlgHomDef_18 h e ha hb Q := by
  let u : schemeAlgHomDef_10 A ⟶ Spec (.of auxDef_6726) := pullback.snd _ _
  let t : pullback u u ⟶ Spec (.of auxDef_6726) := pullback.fst u u ≫ u
  have : IsLocallyNoetherian (schemeAlgHomDef_10 A) := LocallyOfFiniteType.isLocallyNoetherian u
  have : IsIntegral (pullback u u) := inferInstance
  let x : Over.mk (t ≫ schemeRingHomDef_28 (algebraMap K auxDef_6726)) ⟶ A.X :=
    Over.homMk (pullback.fst u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition]; exact (Category.assoc _ _ _).symm))
  let y : Over.mk (t ≫ schemeRingHomDef_28 (algebraMap K auxDef_6726)) ⟶ A.X :=
    Over.homMk (pullback.snd u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ _) pullback.condition.symm))
  let s : Spec (.of Ω) ⟶ pullback u u := pullback.lift (aux_sym_8918 e ha P) (aux_sym_8918 e ha Q)
    ((eq_of_ring_hom_alg_hom_lem_18 _ _ _).trans (eq_of_ring_hom_alg_hom_lem_18 _ _ _).symm)
  have hs : s ≫ t = schemeRingHomDef_28 e := (pullback.lift_fst_assoc _ _ _ _).trans (eq_of_ring_hom_alg_hom_lem_18 _ _ _)
  have hx : schemeRingHomAlgHomDef_3 t ha s hs ≫ x = P.aux_sym_4280 :=
    Over.OverMorphism.ext ((pullback.lift_fst_assoc _ _ _ _).trans (eq_of_ring_hom_alg_hom_lem_10 _ _ _))
  have hy : schemeRingHomAlgHomDef_3 t ha s hs ≫ y = Q.aux_sym_4280 :=
    Over.OverMorphism.ext ((pullback.lift_snd_assoc _ _ _ _).trans (eq_of_ring_hom_alg_hom_lem_10 _ _ _))
  have k := congrArg (schemeRingHomAlgHomDef_3 t hb s hs ≫ ·) (eq_of_alg_hom_lem_89 t h x y)
  simp only [MonObj.comp_mul, of_scheme_ring_hom_lem_3 t h ha] at k
  rw [hx, hy] at k
  exact k

noncomputable def aux_decl_859 (h : AuxNs3622 φ) (e : auxDef_6726 →+* Ω)
    (ha : e.comp (algebraMap K auxDef_6726) = a)
    (hb : e.comp (algebraMap F auxDef_6726) = b) : AuxNs5425 A a →+ AuxNs5425 B b :=
  AddMonoidHom.mk' (ringHomAlgHomDef_18 h e ha hb) (eq_of_ring_hom_alg_hom_lem_4 h e ha hb)

theorem eq_of_ring_hom_alg_hom_lem_36 (h : AuxNs3622 φ) {e : auxDef_6726 →+* Ω}
    (ha : e.comp (algebraMap K auxDef_6726) = a)
    (hb : e.comp (algebraMap F auxDef_6726) = b) {a' : K →+* Ω'} {b' : F →+* Ω'} (ψ : Ω →+* Ω')
    (ha' : ψ.comp a = a') (hb' : ψ.comp b = b') {e' : auxDef_6726 →+* Ω'} (he : ψ.comp e = e')
    (ha'' : e'.comp (algebraMap K auxDef_6726) = a') (h_step_30975 : e'.comp (algebraMap F auxDef_6726) = b')
      (P : AuxNs5425 A a) :
    AuxNs5425.ringHomDef_94 B ψ hb' (aux_decl_859 h e ha hb P) = aux_decl_859 h e' ha'' h_step_30975
      (AuxNs5425.ringHomDef_94 A ψ ha' P) := by
  apply AuxNs5425.ext
  change schemeRingHomDef_28 ψ ≫ aux_sym_8918 _ _ _ ≫ auxDef_8077 h = aux_sym_8918 _ _ _ ≫ auxDef_8077 h
  rw [← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, eq_of_ring_hom_alg_hom_lem_10, eq_of_ring_hom_alg_hom_lem_10]; rfl
  · rw [Category.assoc, eq_of_ring_hom_alg_hom_lem_18, eq_of_ring_hom_alg_hom_lem_18, eq_of_ring_hom_lem_136, he]

theorem eq_of_ring_hom_alg_hom_lem_40 (h : AuxNs3622 φ) {e : auxDef_6726 →+* Ω}
    (ha : e.comp (algebraMap K auxDef_6726) = a)
    (hb : e.comp (algebraMap F auxDef_6726) = b) (P : auxDef_4766 A) :
    aux_decl_859 h e ha hb (AuxNs5425.ringHomDef_94 A e ha P) = AuxNs5425.ringHomDef_94 B e hb (φ P) := by
  rw [← ring_hom_eq_lem_20 h P]
  exact (eq_of_ring_hom_alg_hom_lem_36 h (ring_hom_alg_hom_eq_lem_5 K) (ring_hom_alg_hom_eq_lem_5 F) e ha hb
    rfl ha hb P).symm

noncomputable def ringHomDef_19 (A : AuxNs4790 K) (g : auxDef_8156 K) :
    schemeAlgHomDef_10 A ⟶ schemeAlgHomDef_10 A :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ schemeRingHomDef_28
    (g.1 : auxDef_6726 →+* auxDef_6726)) (by
    rw [Category.assoc, eq_of_ring_hom_lem_136, ring_hom_alg_hom_eq_lem_32, pullback.condition])

theorem eq_of_ring_hom_alg_hom_lem_20 (g : auxDef_8156 K) {e e' : auxDef_6726 →+* Ω}
    (he : e.comp (g.1 : auxDef_6726 →+* auxDef_6726) = e')
    (ha : e.comp (algebraMap K auxDef_6726) = a) (ha' : e'.comp (algebraMap K auxDef_6726) = a)
      (P : AuxNs5425 A a) :
    aux_sym_8918 e ha P ≫ ringHomDef_19 A g = aux_sym_8918 e' ha' P := by
  refine pullback.hom_ext ?_ ?_
  · rw [ringHomDef_19, Category.assoc, pullback.lift_fst, eq_of_ring_hom_alg_hom_lem_10, eq_of_ring_hom_alg_hom_lem_10]
  · rw [ringHomDef_19, Category.assoc, pullback.lift_snd, eq_of_ring_hom_alg_hom_lem_18_assoc, eq_of_ring_hom_alg_hom_lem_18,
      eq_of_ring_hom_lem_136, he]

theorem ring_hom_eq_lem_28 (h : AuxNs3622 φ) {g : auxDef_8156 K} {g' : auxDef_8156 F}
    (hg : g.1 = g'.1) (P : auxDef_4766 A) :
    aux_sym_8918 (RingHom.id auxDef_6726) (ring_hom_alg_hom_eq_lem_5 K)
      (g • P) ≫ ringHomDef_19 A g ≫ auxDef_8077 h = (g' • φ P).schemeRingHomDef := by
  rw [← Category.assoc, eq_of_ring_hom_alg_hom_lem_20 g (e' :=
    g.1) rfl (ring_hom_alg_hom_eq_lem_5 K) (ring_hom_alg_hom_eq_lem_32 g)]
  exact congrArg AuxNs5425.schemeRingHomDef ((eq_of_ring_hom_alg_hom_lem_40 h (ring_hom_alg_hom_eq_lem_32 g)
    (hg ▸ ring_hom_alg_hom_eq_lem_32 g') P).trans (by
    apply AuxNs5425.ext
    change schemeRingHomDef_28 _ ≫ _ = schemeRingHomDef_28 _ ≫ _
    rw [hg]))

theorem alg_hom_eq_lem_145 (h : AuxNs3622 φ) {g : auxDef_8156 K}
    {g' : auxDef_8156 F} (hg : g.1 = g'.1) :
    (ringHomDef_19 A g ≫ auxDef_8077 h) ≫ B.X.hom = pullback.snd _ _ ≫ schemeRingHomDef_28
      (algebraMap F auxDef_6726) := by
  rw [Category.assoc, alg_hom_eq_lem_323, ringHomDef_19, pullback.lift_snd_assoc,
    Category.assoc, eq_of_ring_hom_lem_136, hg,
    ring_hom_alg_hom_eq_lem_32]

end aux_sym_4781.AuxNs6036

end

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs6036

open CategoryTheory AlgebraicGeometry Limits MonObj MonoidalCategory CartesianMonoidalCategory
section
variable {K : intermediateFieldDef_80}

theorem aux_lem_26715 (L : Type) [Field L] [Algebra K L] :
    IsReduced (TensorProduct K L auxDef_6726) := by
  refine IsReduced.tensorProduct_of_flat_of_forall_fg fun B hB => ?_
  have := (Subalgebra.fg_iff_finiteType B).1 hB
  let _ : Field B := (Subalgebra.isField_of_algebraic B).toField
  have : Algebra.IsAlgebraic K B := .of_injective B.val Subtype.val_injective
  have : Algebra.FormallyUnramified K B := .of_isSeparable K B
  exact Algebra.FormallyUnramified.isReduced_of_field L _

instance : GeometricallyReduced (schemeRingHomDef_28 (algebraMap K auxDef_6726)) := by
  refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.2 fun L _ _ => ?_⟩
  have := aux_lem_26715 (K := K) L
  exact isReduced_of_isOpenImmersion (pullbackSymmetry _ _ ≪≫ pullbackSpecIso K L auxDef_6726).hom

instance : Flat (schemeRingHomDef_28 (algebraMap K auxDef_6726)) := inferInstance

instance : Surjective (schemeRingHomDef_28 (algebraMap K auxDef_6726)) := inferInstance

theorem ring_hom_eq_of_alg_hom_lem {Ω : Type} [Field Ω] {e e' : auxDef_6726 →+* Ω}
    (h : e.comp (algebraMap K auxDef_6726) = e'.comp (algebraMap K auxDef_6726)) :
    ∃ g : auxDef_8156 K, e.comp (g.1 : auxDef_6726 →+* auxDef_6726) = e' := by
  let _ : Algebra auxDef_6726 Ω := e.toAlgebra
  let φ : auxDef_6726 →ₐ[K] Ω := ⟨e', fun x => (RingHom.congr_fun h x).symm⟩
  exact ⟨⟨(φ.restrictNormal' auxDef_6726).toRingEquiv, fun z hz =>
    (φ.restrictNormal' auxDef_6726).commutes ⟨z, hz⟩⟩,
    RingHom.ext fun x => φ.restrictNormal_commutes auxDef_6726 x⟩

variable {A B : AuxNs4790 K} {φ : auxDef_4766 A →+ auxDef_4766 B}

theorem aux_eq_lem_5631 (h : AuxStruct210 φ) (g : auxDef_8156 K) :
    ringHomDef_19 A g ≫ auxDef_8077 h.alg = auxDef_8077 h.alg :=
  eq_of_ring_hom_lem_159 ((alg_hom_eq_lem_145 h.alg rfl).trans
    (alg_hom_eq_lem_323 h.alg).symm) fun P => by
    rw [← smul_inv_smul g P, ring_hom_eq_lem_28 h.alg rfl,
      ring_hom_lem_15, smul_inv_smul, ← h.smul,
      smul_inv_smul]

theorem eq_of_scheme_lem_232 (h : AuxStruct210 φ) {Ω : Type} [Field Ω]
    {a b : Spec (.of Ω) ⟶ schemeAlgHomDef_10 A}
    (e : a ≫ pullback.fst _ _ = b ≫ pullback.fst _ _) :
      a ≫ auxDef_8077 h.alg = b ≫ auxDef_8077 h.alg := by
  obtain ⟨⟨e₁⟩, h₁⟩ := Spec.map_surjective (a ≫ pullback.snd _ _)
  obtain ⟨⟨e₂⟩, h₂⟩ := Spec.map_surjective (b ≫ pullback.snd _ _)
  change schemeRingHomDef_28 e₁ = _ at h₁
  change schemeRingHomDef_28 e₂ = _ at h₂
  obtain ⟨g, rfl⟩ := ring_hom_eq_of_alg_hom_lem (K := K) (e := e₁) (e' := e₂) (by
    have : schemeRingHomDef_28 (e₁.comp (algebraMap K auxDef_6726)) = schemeRingHomDef_28
      (e₂.comp (algebraMap K auxDef_6726)) := by
      rw [← eq_of_ring_hom_lem_136, ← eq_of_ring_hom_lem_136, h₁, h₂, Category.assoc, Category.assoc,
        ← pullback.condition, reassoc_of% e]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective this))
  have : b = a ≫ ringHomDef_19 A g := pullback.hom_ext
    (by rw [ringHomDef_19, Category.assoc, pullback.lift_fst, e])
    (by rw [ringHomDef_19, Category.assoc, pullback.lift_snd, ← h₂, ← Category.assoc, ← h₁,
      eq_of_ring_hom_lem_136])
  rw [this, Category.assoc, aux_eq_lem_5631 h]

theorem aux_eq_lem_11535 {u v : A.X ⟶ B.X} (h : ∀ P : auxDef_4766 A,
    P.aux_sym_4280 ≫ u = P.aux_sym_4280 ≫ v) : u = v := by
  apply Over.OverMorphism.ext
  rw [← cancel_epi (pullback.fst A.X.hom (schemeRingHomDef_28 (algebraMap K auxDef_6726)))]
  refine eq_of_ring_hom_lem_159 (by rw [Category.assoc, Category.assoc, Over.w, Over.w]) fun P => ?_
  rw [eq_of_ring_hom_alg_hom_lem_10_assoc, eq_of_ring_hom_alg_hom_lem_10_assoc]
  exact congrArg CommaMorphism.left (h P)

theorem aux_eq_lem_11139 (h : AuxStruct210 φ) :
    ∃ f : A.X ⟶ B.X, ∀ P, (φ P).aux_sym_4280 = P.aux_sym_4280 ≫ f := by
  let p := pullback.fst A.X.hom (schemeRingHomDef_28 (algebraMap K auxDef_6726))
  have : IsLocallyNoetherian (schemeAlgHomDef_10 A) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd A.X.hom
      (schemeRingHomDef_28 (algebraMap K auxDef_6726)))
  have k : pullback.fst p p ≫ auxDef_8077 h.alg = pullback.snd p p ≫ auxDef_8077 h.alg :=
    ext_of_fromSpecResidueField_eq _ _ B.X.hom Set.univ dense_univ
      (fun x _ => by
        rw [← Category.assoc, ← Category.assoc]
        exact eq_of_scheme_lem_232 h (Ω := (pullback p p).residueField x) (by
          rw [Category.assoc, Category.assoc, pullback.condition]))
      (by rw [Category.assoc, Category.assoc, alg_hom_eq_lem_323, ← pullback.condition,
        pullback.condition_assoc])
  let f := EffectiveEpi.desc p (auxDef_8077 h.alg) fun a b e => by
    rw [← pullback.lift_fst a b e, Category.assoc, k, pullback.lift_snd_assoc]
  have hf : p ≫ f = auxDef_8077 h.alg := EffectiveEpi.fac _ _ _
  refine ⟨Over.homMk f (by
    rw [← cancel_epi p, reassoc_of% hf, alg_hom_eq_lem_323, pullback.condition]),
    fun P => Over.OverMorphism.ext ?_⟩
  change (φ P).schemeRingHomDef = P.schemeRingHomDef ≫ f
  rw [← ring_hom_lem_15 h.alg, ← hf, eq_of_ring_hom_alg_hom_lem_10_assoc]

end

end aux_sym_4781.AuxNs6036

end

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs6036

open CategoryTheory AlgebraicGeometry Limits
open scoped TensorProduct
variable {K : intermediateFieldDef_80} {A B : AuxNs4790 K}

theorem ring_hom_alg_hom_eq_lem_31 (g : auxDef_8156 K) :
    schemeRingHomDef_28 (g.1 : auxDef_6726 →+* auxDef_6726) ≫ schemeRingHomDef_28
      (algebraMap K auxDef_6726) = schemeRingHomDef_28 (algebraMap K auxDef_6726) := by
  rw [eq_of_ring_hom_lem_136, ring_hom_alg_hom_eq_lem_32]

noncomputable def ringHomAlgHomDef_22 (A : AuxNs4790 K) (g : auxDef_8156 K) :
    pullback A.X.hom (schemeRingHomDef_28 (algebraMap K auxDef_6726)) ⟶ pullback A.X.hom
      (schemeRingHomDef_28 (algebraMap K auxDef_6726)) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ schemeRingHomDef_28
    (g.1 : auxDef_6726 →+* auxDef_6726)) (by
    rw [Category.assoc, ring_hom_alg_hom_eq_lem_31, pullback.condition])

noncomputable def schemeAlgHomDef_18 (P : auxDef_4766 A) :
    Spec (.of auxDef_6726) ⟶ pullback A.X.hom (schemeRingHomDef_28 (algebraMap K auxDef_6726)) :=
  pullback.lift P.schemeRingHomDef (𝟙 _) ((eq_of_ring_hom_lem_15 P).trans (Category.id_comp _).symm)

theorem ring_hom_eq_lem_68 (g : auxDef_8156 K) (P : auxDef_4766 A) :
    schemeAlgHomDef_18 (g • P) ≫ ringHomAlgHomDef_22 A g = schemeRingHomDef_28 (g.1 : auxDef_6726 →+* auxDef_6726) ≫
      schemeAlgHomDef_18 P := by
  apply pullback.hom_ext
  · simp only [ringHomAlgHomDef_22, schemeAlgHomDef_18, Category.assoc, pullback.lift_fst]
    rfl
  · simp only [ringHomAlgHomDef_22, schemeAlgHomDef_18, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc,
      Category.id_comp, Category.comp_id]

theorem aux_lem_25838 {φ : auxDef_4766 A →+ auxDef_4766 B} (h : AuxNs3622 φ)
    (g : auxDef_8156 K) :
    AuxNs3622 ((DistribSMul.toAddMonoidHom (auxDef_4766 B) g).comp
      (φ.comp (DistribSMul.toAddMonoidHom (auxDef_4766 A) g⁻¹))) := by
  obtain ⟨f, hf, h⟩ := h
  refine ⟨ringHomAlgHomDef_22 A g ≫ f, ?_, fun P s h₁ h₂ => ?_⟩
  · rw [Category.assoc, hf, ringHomAlgHomDef_22, pullback.lift_snd_assoc, Category.assoc,
      ring_hom_alg_hom_eq_lem_31]
  · obtain rfl : s = schemeAlgHomDef_18 (g • g⁻¹ • P) := pullback.hom_ext
      (by rw [h₁, smul_inv_smul, schemeAlgHomDef_18, pullback.lift_fst]) (by
        rw [h₂, schemeAlgHomDef_18, pullback.lift_snd])
    rw [← Category.assoc, ring_hom_eq_lem_68, Category.assoc,
      ← h _ (schemeAlgHomDef_18 (g⁻¹ • P)) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)]
    rfl

end aux_sym_4781.AuxNs6036

end
