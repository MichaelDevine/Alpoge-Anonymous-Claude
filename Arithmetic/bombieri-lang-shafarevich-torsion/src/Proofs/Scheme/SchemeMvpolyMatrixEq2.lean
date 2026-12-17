import Proofs.General.AuxModule4
import Proofs.Scheme.SchemeNumberFieldAlgHom
import Proofs.MvPolynomial.MvpolyPolyRingHom37
import Proofs.IntermediateField.IntermediateFieldMvpolyLocalizationNonempty
import Proofs.MvPolynomial.MvpolyRingHomComplexEq3
import Proofs.NumberField.NumberFieldRingHomComplex
import Proofs.Matrix.MatrixFilter
import Proofs.Scheme.SchemeRingHomAlgHomEq2
import Proofs.Scheme.SchemeMatrixSubmoduleEq
import Proofs.Matrix.MatrixRingHomComplexEq7
import Proofs.IntermediateField.IntermediateFieldNumberFieldRingHomEq
import Proofs.Matrix.MatrixDetRingHom3
import Proofs.Matrix.MatrixRingHomComplexEq2
import Proofs.MvPolynomial.MvpolyRingHomSubfieldEq

open AuxNs1944 AuxNs372 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace aux_sym_4240.aux_sym_7528

variable {K F M M' : AuxStruct297} {A : AuxNs4256 K} {B : AuxNs4256 F} {e : aux_sym_4014 →+* ℂ} {ε : ℚ → aux_sym_4014} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ AuxStruct232 A e}
  {j' : V (Fin g') →+ AuxStruct232 B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : aux_sym_9092 (Fin g) →+ AuxNs372.AuxStruct92 A} {π' : aux_sym_9092 (Fin g') →+ AuxNs372.AuxStruct92 B}
section
open Limits aux_sym_6736 MonObj

theorem ring_hom_complex_eq_of_scheme_lem_2 {Z : Scheme.{0}} (y : Spec (.of ℂ) ⟶ Z) {R : CommRingCat.{0}} (θ : Spec R ⟶ Z)
    [IsOpenImmersion θ] (h : y (IsLocalRing.closedPoint ℂ) ∈ Set.range θ) :
    ∃ w : R →+* ℂ, y = schemeRingHomDef_27 w ≫ θ := by
  obtain ⟨w, hw⟩ := Spec.map_surjective (IsOpenImmersion.lift θ y (by
    rintro _ ⟨x, rfl⟩
    rwa [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]))
  exact ⟨w.hom, by rw [schemeRingHomDef_27, CommRingCat.ofHom_hom, hw]; exact (IsOpenImmersion.lift_fac _ _ _).symm⟩

theorem eq_of_ring_hom_lem_293 {R S : Type} [CommRing R] [CommRing S] {a b : R →+* S} (h : schemeRingHomDef_27 a = schemeRingHomDef_27 b) :
    a = b := congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem of_ring_hom_complex_lem_26 {L : Type} [Field L] (i : L →+* ℂ) : Epi (schemeRingHomDef_27 i) := by
  have : Flat (schemeRingHomDef_27 i) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := i.toAlgebra
    exact (inferInstance : Module.Flat L ℂ)
  have : Surjective (schemeRingHomDef_27 i) := ⟨fun x => ⟨IsLocalRing.closedPoint ℂ, Subsingleton.elim _ _⟩⟩
  exact Flat.epi_of_flat_of_surjective _

theorem scheme_eq_of_ring_hom_complex_lem_3 {Z : Scheme.{0}} {L : Type} [Field L] (i : L →+* ℂ) (y : Spec (.of ℂ) ⟶ Z)
    (h : ∀ σ : RingAut ℂ, (∀ z, σ (i z) = i z) → schemeRingHomDef_27 (σ : ℂ →+* ℂ) ≫ y = y) :
    ∃ y₀ : Spec (.of L) ⟶ Z, schemeRingHomDef_27 i ≫ y₀ = y := by
  obtain ⟨R, θ, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := y (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨w, rfl⟩ := ring_hom_complex_eq_of_scheme_lem_2 y θ hy
  have m : ∀ r, w r ∈ i.fieldRange := fun r => by
    simpa using aux_mem_lem_2754 1 i.fieldRange (x := w r) fun σ hσ => by
      have := h σ fun z => hσ _ ⟨z, rfl⟩
      rw [← Category.assoc, cancel_mono, AuxNs335.aux_eq_lem_7905] at this
      exact RingHom.congr_fun (eq_of_ring_hom_lem_293 this) r
  refine ⟨schemeRingHomDef_27 ((i.rangeRestrictFieldEquiv.symm : _ →+* L).comp (w.codRestrict _ m)) ≫ θ, ?_⟩
  rw [← Category.assoc, AuxNs335.aux_eq_lem_7905]
  exact congrArg (schemeRingHomDef_27 · ≫ θ) (RingHom.ext fun r =>
    congrArg Subtype.val (i.rangeRestrictFieldEquiv.apply_symm_apply ⟨_, m r⟩))

theorem scheme_ring_hom_eq_lem_5 {W : Scheme.{0}} [IsIntegral W] (t : W ⟶ Spec (.of aux_sym_4014)) [LocallyOfFiniteType t]
    (e : aux_sym_4014 →+* ℂ) : ∃ i : W.functionField →+* ℂ,
      (schemeRingHomDef_27 i ≫ W.fromSpecStalk _) ≫ t = schemeRingHomDef_27 e ∧ IsDominant (schemeRingHomDef_27 i ≫ W.fromSpecStalk _) ∧
      ∀ ξ : Spec (.of ℂ) ⟶ W, IsDominant ξ →
        ∃ σ : RingAut ℂ, schemeRingHomDef_27 (σ : ℂ →+* ℂ) ≫ schemeRingHomDef_27 i ≫ W.fromSpecStalk _ = ξ := by
  have := aux_lem_20802
  have : Countable W.functionField := by
    obtain ⟨_, ⟨U, hU, rfl⟩, x, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (genericPoint W)) isOpen_univ
    have : Nonempty U := ⟨⟨_, x⟩⟩
    have := functionField_isFractionRing_of_isAffineOpen W U hU
    have k := t.finiteType_appLE (U := ⊤) (isAffineOpen_top _) hU le_top
    have : Countable Γ(Spec (.of aux_sym_4014), ⊤) :=
      (Scheme.ΓSpecIso (.of aux_sym_4014)).commRingCatIsoToRingEquiv.injective.countable
    let _ := (t.appLE ⊤ U le_top).hom.toAlgebra
    obtain ⟨n, p, hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 k
    have : Countable (MvPolynomial (Fin n) Γ(Spec (.of aux_sym_4014), ⊤)) := Cardinal.mk_le_aleph0_iff.1
      (MvPolynomial.cardinalMk_le_max.trans (by simp [Cardinal.natCast_lt_aleph0.le]))
    have := hp.countable
    exact Function.Surjective.countable (f := fun q : Γ(W, U) × Γ(W, U) =>
      algebraMap _ W.functionField q.1 / algebraMap _ _ q.2) fun z =>
        let ⟨a, b, _, c⟩ := IsFractionRing.div_surjective (A := Γ(W, U)) z; ⟨(a, b), c⟩
  obtain ⟨a, ha⟩ := Spec.map_surjective (W.fromSpecStalk (genericPoint W) ≫ t)
  obtain ⟨L, _, _, e', f, r, h1, h2, h3⟩ := aux_eq_lem_8598 e
    ((algebraMap W.functionField (AlgebraicClosure W.functionField)).comp a.hom)
    (Set.countable_range (algebraMap W.functionField (AlgebraicClosure W.functionField)))
  let i₀ : W.functionField →+* L := (f.rangeRestrictFieldEquiv.symm : f.fieldRange →+* L).comp
    ((algebraMap _ _).codRestrict _ fun z => h3 ⟨z, rfl⟩)
  have aux_sym_7635 : ∀ z, f (i₀ z) = algebraMap _ _ z := fun z =>
    congrArg Subtype.val (f.rangeRestrictFieldEquiv.apply_symm_apply _)
  clear_value i₀
  refine ⟨r.comp i₀, ?_, ⟨?_⟩, fun ξ hξ => ?_⟩
  · have : (r.comp i₀).comp a.hom = e := h2 ▸ RingHom.ext fun z =>
      congrArg r (f.injective ((aux_sym_7635 _).trans (RingHom.congr_fun h1 z).symm))
    rw [Category.assoc, ← ha, ← this]
    exact AuxNs335.aux_eq_lem_7905 (r.comp i₀) a.hom
  · refine Dense.mono (s₁ := {genericPoint W}) ?_ (dense_iff_closure_eq.2 (genericPoint_closure W))
    rintro _ rfl
    refine ⟨IsLocalRing.closedPoint ℂ, ?_⟩
    exact (Scheme.Hom.comp_apply _ _ _).trans ((congrArg _ (Subsingleton.elim
      (α := PrimeSpectrum W.functionField) _ _)).trans Scheme.fromSpecStalk_closedPoint)
  · have q : ξ (IsLocalRing.closedPoint ℂ) = genericPoint W := IsGenericPoint.eq
      ((hξ.denseRange.mono (by
        rintro _ ⟨x, rfl⟩
        rw [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]
        rfl)).closure_eq) (genericPoint_spec W)
    obtain ⟨b, hb⟩ : ∃ b : W.presheaf.stalk (genericPoint W) ⟶ .of ℂ,
        Spec.map b ≫ W.fromSpecStalk _ = ξ :=
      q ▸ ⟨_, Scheme.Spec_stalkClosedPointTo_fromSpecStalk ξ⟩
    obtain ⟨σ, hσ⟩ := aux_eq_lem_4319 (L := W.functionField) (r.comp i₀) b.hom
    refine ⟨σ, ?_⟩
    rw [← Category.assoc, AuxNs335.aux_eq_lem_7905, ← hb]
    exact congrArg (schemeRingHomDef_27 · ≫ _) (RingHom.ext (g := b.hom) hσ)

theorem eq_of_scheme_lem_468 {W Z S T : Scheme.{0}} [AlgebraicGeometry.IsReduced W] (C : W.OpenCover)
    (ρ : ∀ i, C.X i ⟶ Z) {p : Z ⟶ S} [AlgebraicGeometry.IsSeparated p] {q : W ⟶ S}
    (w : ∀ i, ρ i ≫ p = C.f i ≫ q) {ξ : T ⟶ W} [IsDominant ξ] {y : T ⟶ Z} (ζ : ∀ i, T ⟶ C.X i)
    (aux_sym_7014 : ∀ i, ζ i ≫ C.f i = ξ) (aux_sym_619 : ∀ i, ζ i ≫ ρ i = y) :
    ∃ G : W ⟶ Z, G ≫ p = q ∧ ∀ i, C.f i ≫ G = ρ i := by
  have aux_sym_8265 := C.ι_glueMorphisms ρ fun P P' => by
    have := isReduced_of_isOpenImmersion (pullback.fst (C.f P) (C.f P') ≫ C.f P)
    have e := (aux_sym_7014 P).trans (aux_sym_7014 P').symm
    have : IsDominant (pullback.lift _ _ e ≫ pullback.fst (C.f P) (C.f P') ≫ C.f P) := by
      rwa [pullback.lift_fst_assoc, aux_sym_7014]
    have := IsDominant.of_comp_of_isOpenImmersion (pullback.lift _ _ e)
      (pullback.fst (C.f P) (C.f P') ≫ C.f P)
    refine ext_of_isDominant_of_isSeparated p ?_ (pullback.lift _ _ e) ?_
    · rw [Category.assoc, Category.assoc, w, w, pullback.condition_assoc]
    · rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, aux_sym_619, aux_sym_619]
  exact ⟨_, C.hom_ext _ _ fun P => by rw [reassoc_of% aux_sym_8265 P, w], aux_sym_8265⟩

def aux_sym_2745 {T : Scheme.{0}} (t : T ⟶ Spec (.of aux_sym_4014)) (P : AuxNs372.AuxStruct92 A) :
    Over.mk (t ≫ schemeRingHomDef_27 (algebraMap K aux_sym_4014)) ⟶ A.X :=
  (Over.homMk t rfl : _ ⟶ spec (algebraMap K aux_sym_4014)) ≫ P.hom

theorem aux_eq_lem_1303 {T : Scheme.{0}} {t : T ⟶ Spec (.of aux_sym_4014)} {R : Type} [CommRing R] {c : aux_sym_4014 →+* R}
    {s : Spec (.of R) ⟶ T} (hs : s ≫ t = schemeRingHomDef_27 c) {a} (ha : c.comp (algebraMap K aux_sym_4014) = a)
    (x : Over.mk (t ≫ schemeRingHomDef_27 (algebraMap K aux_sym_4014)) ⟶ A.X) {Q : aux_sym_3628 A a} (h : s ≫ x.left = Q.aux_decl_92)
    (P : AuxNs372.AuxStruct92 A) : s ≫ (x * aux_sym_2745 t P).left = (Q + aux_sym_3628.map A c ha P).aux_decl_92 := by
  have := MonObj.comp_mul (aux_sym_7916 t ha s hs) x (aux_sym_2745 t P)
  rw [show aux_sym_7916 t ha s hs ≫ x = Q.hom from Over.OverMorphism.ext h,
    show aux_sym_7916 t ha s hs ≫ aux_sym_2745 t P = (aux_sym_3628.map A c ha P).hom from Over.OverMorphism.ext
      ((Category.assoc s t P.aux_decl_92).symm.trans (congrArg (· ≫ P.aux_decl_92) hs))] at this
  exact congrArg CommaMorphism.left this

theorem ring_hom_eq_lem_24 (P : AuxNs372.AuxStruct92 A) : aux_sym_3628.map A (RingHom.id aux_sym_4014) (aux_sym_5118 K) P = P :=
  aux_sym_3628.ext ((congrArg (· ≫ P.aux_decl_92) (aux_eq_lem_3547 aux_sym_4014)).trans (Category.id_comp _))

def aux_sym_509 (P : AuxNs372.AuxStruct92 A) : aux_sym_2528 A ⟶ aux_sym_2528 A :=
  pullback.lift ((Over.homMk (pullback.fst _ _) pullback.condition * aux_sym_2745 (pullback.snd _ _) P :
    Over.mk (_ ≫ _) ⟶ A.X).left) (pullback.snd _ _) (Over.w _)

@[reassoc] theorem aux_eq_lem_6362 (P : AuxNs372.AuxStruct92 A) : aux_sym_509 P ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

@[reassoc] theorem eq_of_ring_hom_alg_hom_lem_14 {R : Type} [CommRing R] {c : aux_sym_4014 →+* R} {a}
    (ha : c.comp (algebraMap K aux_sym_4014) = a) (Q : aux_sym_3628 A a) (P : AuxNs372.AuxStruct92 A) :
    aux_decl_349 c ha Q ≫ aux_sym_509 P = aux_decl_349 c ha (Q + aux_sym_3628.map A c ha P) := pullback.hom_ext
  (by rw [Category.assoc, aux_sym_509, pullback.lift_fst, eq_of_ring_hom_alg_hom_lem_6]
      exact aux_eq_lem_1303 (eq_of_ring_hom_alg_hom_lem_17 _ _ _) ha _ (eq_of_ring_hom_alg_hom_lem_6 _ _ _) P)
  (by rw [Category.assoc, aux_eq_lem_6362, eq_of_ring_hom_alg_hom_lem_17, eq_of_ring_hom_alg_hom_lem_17])

theorem aux_eq_lem_4953 {P Q : AuxNs372.AuxStruct92 A} (h : P + Q = 0) : aux_sym_509 P ≫ aux_sym_509 Q = 𝟙 _ := pullback.hom_ext
  (aux_lem_32278 (by simp only [Category.assoc, pullback.condition, aux_eq_lem_6362_assoc, Category.id_comp])
    fun R => by
      rw [Category.assoc, eq_of_ring_hom_alg_hom_lem_14_assoc, eq_of_ring_hom_alg_hom_lem_14_assoc, add_assoc, ← map_add, h, map_zero, add_zero,
        Category.id_comp])
  (by rw [Category.assoc, aux_eq_lem_6362, aux_eq_lem_6362, Category.id_comp])

instance (P : AuxNs372.AuxStruct92 A) : IsIso (aux_sym_509 P) :=
  ⟨aux_sym_509 (-P), aux_eq_lem_4953 (add_neg_cancel P), aux_eq_lem_4953 (neg_add_cancel P)⟩

theorem eq_of_scheme_ring_hom_lem {R : Type} [CommRing R] {c : aux_sym_4014 →+* R} {a} (ha : c.comp (algebraMap K aux_sym_4014) = a)
    {s : Spec (.of R) ⟶ aux_sym_2528 A} (hs : s ≫ pullback.snd _ _ = schemeRingHomDef_27 c) : ∃ Q, s = aux_decl_349 c ha Q :=
  ⟨schemeDef_182 (s ≫ pullback.fst _ _) (by
    rw [Category.assoc, pullback.condition, reassoc_of% hs, AuxNs335.aux_eq_lem_7905, ha]),
    pullback.hom_ext (by rw [eq_of_ring_hom_alg_hom_lem_6]; rfl) (by rw [eq_of_ring_hom_alg_hom_lem_17, hs])⟩

theorem aux_lem_11204 (f : AuxStruct232 A e →+ AuxStruct232 B e) (h : ∀ (σ : RingAut ℂ) (k : ∀ z, σ (e z) = e z) Q,
    f (aux_sym_4629 A (fun z _ => k z) Q) = aux_sym_4629 B (fun z _ => k z) (f Q)) :
    ∃ φ : AuxNs372.AuxStruct92 A →+ AuxNs372.AuxStruct92 B, AuxNs6412 φ ∧ ∀ P, aux_sym_3628.map B e rfl (φ P) = f (aux_sym_3628.map A e rfl P) := by
  have := of_ring_hom_complex_lem_26 e
  choose φ hφ using fun P : AuxNs372.AuxStruct92 A => show ∃ R, aux_sym_3628.map B e rfl R = f (aux_sym_3628.map A e rfl P) by
    obtain ⟨y, hy⟩ := scheme_eq_of_ring_hom_complex_lem_3 e (f (aux_sym_3628.map A e rfl P)).aux_decl_92 fun σ k => congrArg aux_sym_3628.aux_decl_92
      ((h σ k _).symm.trans (congrArg f (aux_sym_4831.eq_of_ring_hom_lem_227 (RingHom.ext k) _ _ rfl P)))
    exact ⟨schemeDef_182 y (by rw [← cancel_epi (schemeRingHomDef_27 e), reassoc_of% hy, AuxNs335.eq_of_ring_hom_lem_393, AuxNs335.aux_eq_lem_7905]),
      aux_sym_3628.ext hy⟩
  let φ' := AddMonoidHom.mk' φ fun P Q => injective_of_ring_hom_lem_3 B e rfl (by simp only [hφ, map_add])
  refine ⟨φ', ?_, hφ⟩
  obtain ⟨i, aux_sym_7635, aux_sym_4725, aux_sym_5959⟩ := scheme_ring_hom_eq_lem_5 (pullback.snd _ _ : aux_sym_2528 A ⟶ _) e
  obtain ⟨Q, hQ⟩ := eq_of_scheme_ring_hom_lem rfl aux_sym_7635
  have mv : ∀ (σ : RingAut ℂ) R, schemeRingHomDef_27 (σ : ℂ →+* ℂ) ≫ aux_decl_349 e rfl Q = aux_decl_349 e rfl R →
      schemeRingHomDef_27 (σ : ℂ →+* ℂ) ≫ (f Q).aux_decl_92 = (f R).aux_decl_92 := fun σ R c => by
    have k := congrArg (· ≫ pullback.snd _ _) c
    have k' := congrArg (· ≫ pullback.fst _ _) c
    simp only [Category.assoc, eq_of_ring_hom_alg_hom_lem_17, eq_of_ring_hom_alg_hom_lem_6, AuxNs335.aux_eq_lem_7905] at k k'
    exact congrArg aux_sym_3628.aux_decl_92 ((h σ (RingHom.congr_fun (eq_of_ring_hom_lem_293 k)) Q).symm.trans (congrArg f (aux_sym_3628.ext k')))
  obtain ⟨y, hy⟩ := scheme_eq_of_ring_hom_complex_lem_3 i (f Q).aux_decl_92 fun σ k => mv σ Q (by
    rw [← hQ, ← Category.assoc, AuxNs335.aux_eq_lem_7905, RingHom.ext (f := RingHom.comp _ i) k])
  have := of_ring_hom_complex_lem_26 i
  obtain ⟨U, hU, ρ, r1, r2⟩ := spread_out_of_isGermInjective'
    ((pullback.snd _ _ : aux_sym_2528 A ⟶ _) ≫ schemeRingHomDef_27 (algebraMap F aux_sym_4014)) B.X.hom (x := genericPoint _) y
    ((cancel_epi (schemeRingHomDef_27 i)).1 ((Category.assoc _ _ _).symm.trans (by
      rw [hy, AuxNs335.eq_of_ring_hom_lem_393, ← AuxNs335.aux_eq_lem_7905, ← aux_sym_7635, Category.assoc, Category.assoc])))
  obtain ⟨ξ, n1, aux_sym_6544⟩ : ∃ ξ : Spec (.of ℂ) ⟶ U, ξ ≫ U.ι = aux_decl_349 e rfl Q ∧ ξ ≫ ρ = (f Q).aux_decl_92 :=
    ⟨schemeRingHomDef_27 i ≫ U.fromSpecStalkOfMem _ hU, by
      rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]; exact hQ, by
      rw [Category.assoc, ← r1]; exact hy⟩
  rw [hQ] at aux_sym_4725 aux_sym_5959
  let t := U.ι ≫ (pullback.snd _ _ : aux_sym_2528 A ⟶ _)
  let r : Over.mk (t ≫ schemeRingHomDef_27 (algebraMap F aux_sym_4014)) ⟶ B.X :=
    Over.homMk ρ (r2.trans (Category.assoc _ _ _).symm)
  have : JacobsonSpace U := LocallyOfFiniteType.jacobsonSpace t
  have : JacobsonSpace (aux_sym_2528 A) := LocallyOfFiniteType.jacobsonSpace (pullback.snd _ _ : aux_sym_2528 A ⟶ _)
  obtain ⟨x₀, -, c₀⟩ := nonempty_inter_closedPoints (X := U) (Z := Set.univ) ⟨⟨_, hU⟩, trivial⟩
    isClosed_univ.isLocallyClosed
  obtain ⟨s, hs⟩ : ∃ s, s ≫ t = schemeRingHomDef_27 (RingHom.id aux_sym_4014) :=
    ⟨_, (pointOfClosedPoint_comp t x₀ c₀).trans (aux_eq_lem_3547 aux_sym_4014).symm⟩
  obtain ⟨P₀, h₀⟩ := eq_of_scheme_ring_hom_lem (aux_sym_5118 K) ((Category.assoc _ _ _).trans hs)
  have st : ∀ P, s ≫ U.ι ≫ aux_sym_509 (P - P₀) = aux_decl_349 _ (aux_sym_5118 K) P := fun P => by
    rw [reassoc_of% h₀, eq_of_ring_hom_alg_hom_lem_14, ring_hom_eq_lem_24, add_sub_cancel]
  let R₀ : AuxNs372.AuxStruct92 B := auxDef_44 (aux_sym_7916 t (aux_sym_5118 F) s hs ≫ r)
  let C : (aux_sym_2528 A).OpenCover := Scheme.Cover.mkOfCovers (AuxNs372.AuxStruct92 A) (fun _ => U)
    (fun P => U.ι ≫ aux_sym_509 (P - P₀)) (fun x => by
      by_contra c
      obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := nonempty_inter_closedPoints
        (Z := (⋃ P, Set.range (U.ι ≫ aux_sym_509 (P - P₀)))ᶜ) ⟨x, by simpa using c⟩
        (isOpen_iUnion fun P => IsOpenImmersion.isOpen_range _).isClosed_compl.isLocallyClosed
      obtain ⟨P, hP⟩ := eq_of_scheme_ring_hom_lem (aux_sym_5118 K)
        ((pointOfClosedPoint_comp (pullback.snd _ _ : aux_sym_2528 A ⟶ _) z aux_sym_619).trans (aux_eq_lem_3547 aux_sym_4014).symm)
      refine aux_sym_7014 (Set.mem_iUnion.2 ⟨P, s (IsLocalRing.closedPoint aux_sym_4014), ?_⟩)
      refine (Scheme.Hom.comp_apply _ _ _).symm.trans ?_
      rw [st, ← hP]
      exact pointOfClosedPoint_apply ..) fun _ => inferInstance
  choose ζ aux_sym_7014 aux_sym_619 using fun P : AuxNs372.AuxStruct92 A => show ∃ ζ : Spec (.of ℂ) ⟶ U,
      ζ ≫ U.ι ≫ aux_sym_509 (P - P₀) = aux_decl_349 e rfl Q ∧ ζ ≫ (r * aux_sym_2745 t (φ P - R₀)).left =
        (f Q + f (aux_sym_3628.map A e rfl P₀) - aux_sym_3628.map B e rfl R₀).aux_decl_92 by
    obtain ⟨σ, hσ⟩ := aux_sym_5959 (aux_decl_349 e rfl Q ≫ aux_sym_509 (P₀ - P)) inferInstance
    refine ⟨schemeRingHomDef_27 (σ : ℂ →+* ℂ) ≫ ξ, by
      rw [Category.assoc, reassoc_of% n1, reassoc_of% hσ, aux_eq_lem_4953 (by abel), Category.comp_id], ?_⟩
    rw [eq_of_ring_hom_alg_hom_lem_14] at hσ
    refine (aux_eq_lem_1303 (c := e) (by rw [Category.assoc, reassoc_of% n1, reassoc_of% hσ, eq_of_ring_hom_alg_hom_lem_17]) rfl r
      ((Category.assoc _ _ _).trans ((congrArg _ aux_sym_6544).trans (mv σ _ hσ))) _).trans (congrArg _ ?_)
    simp only [map_add, map_sub, hφ]
    abel
  obtain ⟨G, g1, g2⟩ := eq_of_scheme_lem_468 C (fun P => (r * aux_sym_2745 t (φ P - R₀)).left) (p := B.X.hom)
    (q := pullback.snd _ _ ≫ schemeRingHomDef_27 (algebraMap F aux_sym_4014)) (fun P => (Over.w _).trans (by
      change (U.ι ≫ _) ≫ _ = (U.ι ≫ aux_sym_509 _) ≫ _
      rw [Category.assoc, Category.assoc, aux_eq_lem_6362_assoc])) ζ aux_sym_7014 aux_sym_619
  refine ⟨G, g1, fun P q aux_sym_1323 aux_sym_1492 => ?_⟩
  obtain rfl : q = s ≫ U.ι ≫ aux_sym_509 (P - P₀) := (pullback.hom_ext (by rw [aux_sym_1323, eq_of_ring_hom_alg_hom_lem_6])
    (by rw [aux_sym_1492, eq_of_ring_hom_alg_hom_lem_17, aux_eq_lem_3547])).trans (st P).symm
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (s ≫ ·) (g2 P))).symm
  refine Eq.trans ?_ (aux_eq_lem_1303 hs (aux_sym_5118 F) r (Q := R₀) rfl _).symm
  rw [ring_hom_eq_lem_24, add_sub_cancel]
  rfl

end

end aux_sym_4240.aux_sym_7528

end
