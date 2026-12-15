import Proofs.CoreArithmetic.CoreArithmeticUnitPart3
import Proofs.SchemesCurves.SchemesCurvesNs36PointsSchemesCurvesNs918
import Proofs.PolynomialRings.SchemesCurvesNs536PolynomialRings1264
import Proofs.ArtinGalois.KArtinGaloisEqPart3
import Proofs.PolynomialRings.KConvexMeasureEq
import Proofs.SchemesCurves.SchemesCurvesNs36SchemesCurvesExists
import Proofs.SchemesCurves.SchemesCurvesNs36SchemesCurvesEq
import Proofs.SchemesCurves.ArtinGaloisNs1956AddSchemesCurvesEq
import Proofs.SchemesCurves.SchemesCurvesNs450SchemesCurvesEq
import Proofs.SchemesCurves.TPrimeSpectrumIdeal
import Proofs.ArtinGalois.SchemesCurvesNs36ArtinGaloisEq
import Proofs.SchemesCurves.CoreArithmeticNs2796CoreArithmeticNs2664
import Proofs.SchemesCurves.SchemesCurvesNs450SchemesCurvesMem
import Proofs.PolynomialRings.KPolynomialRingsEqPart2

open ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace CoreArithmeticNs1650.CoreArithmeticNs2796

variable {K F M M' : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {B : SchemesCurvesNs602 F} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ CoreArithmeticNs2664 A e}
  {j' : V (Fin g') →+ CoreArithmeticNs2664 B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : PolynomialRingsStruct384 (Fin g) →+ SchemesCurvesNs36.CoreArithmeticNs1034 A} {π' : PolynomialRingsStruct384 (Fin g') →+ SchemesCurvesNs36.CoreArithmeticNs1034 B}
section
open Limits ArtinGaloisNs1956 MonObj

theorem schemes_curves_eq_of_scheme_lem_1058 {Z : Scheme.{0}} (y : Spec (.of ℂ) ⟶ Z) {R : CommRingCat.{0}} (θ : Spec R ⟶ Z)
    [IsOpenImmersion θ] (h : y (IsLocalRing.closedPoint ℂ) ∈ Set.range θ) :
    ∃ w : R →+* ℂ, y = specMap w ≫ θ := by
  obtain ⟨w, hw⟩ := Spec.map_surjective (IsOpenImmersion.lift θ y (by
    rintro _ ⟨x, rfl⟩
    rwa [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]))
  exact ⟨w.hom, by rw [specMap, CommRingCat.ofHom_hom, hw]; exact (IsOpenImmersion.lift_fac _ _ _).symm⟩

theorem schemes_curves_eq_lem_2652 {R S : Type} [CommRing R] [CommRing S] {a b : R →+* S} (h : specMap a = specMap b) :
    a = b := congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem schemes_curves_eq_lem_1242 {L : Type} [Field L] (i : L →+* ℂ) : Epi (specMap i) := by
  have : Flat (specMap i) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := i.toAlgebra
    exact (inferInstance : Module.Flat L ℂ)
  have : Surjective (specMap i) := ⟨fun x => ⟨IsLocalRing.closedPoint ℂ, Subsingleton.elim _ _⟩⟩
  exact Flat.epi_of_flat_of_surjective _

theorem schemes_curves_eq_of_scheme_lem_746 {Z : Scheme.{0}} {L : Type} [Field L] (i : L →+* ℂ) (y : Spec (.of ℂ) ⟶ Z)
    (h : ∀ σ : RingAut ℂ, (∀ z, σ (i z) = i z) → specMap (σ : ℂ →+* ℂ) ≫ y = y) :
    ∃ y₀ : Spec (.of L) ⟶ Z, specMap i ≫ y₀ = y := by
  obtain ⟨R, θ, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := y (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨w, rfl⟩ := schemes_curves_eq_of_scheme_lem_1058 y θ hy
  have m : ∀ r, w r ∈ i.fieldRange := fun r => by
    simpa using artin_galois_mem_lem_1382 1 i.fieldRange (x := w r) fun σ hσ => by
      have := h σ fun z => hσ _ ⟨z, rfl⟩
      rw [← Category.assoc, cancel_mono, SchemesCurvesNs34.schemes_curves_eq_lem_1962] at this
      exact RingHom.congr_fun (schemes_curves_eq_lem_2652 this) r
  refine ⟨specMap ((i.rangeRestrictFieldEquiv.symm : _ →+* L).comp (w.codRestrict _ m)) ≫ θ, ?_⟩
  rw [← Category.assoc, SchemesCurvesNs34.schemes_curves_eq_lem_1962]
  exact congrArg (specMap · ≫ θ) (RingHom.ext fun r =>
    congrArg Subtype.val (i.rangeRestrictFieldEquiv.apply_symm_apply ⟨_, m r⟩))

theorem schemes_curves_eq_of_scheme_lem_1124 {W : Scheme.{0}} [IsIntegral W] (t : W ⟶ Spec (.of AlgebraicNumbers)) [LocallyOfFiniteType t]
    (e : AlgebraicNumbers →+* ℂ) : ∃ i : W.functionField →+* ℂ,
      (specMap i ≫ W.fromSpecStalk _) ≫ t = specMap e ∧ IsDominant (specMap i ≫ W.fromSpecStalk _) ∧
      ∀ ξ : Spec (.of ℂ) ⟶ W, IsDominant ξ →
        ∃ σ : RingAut ℂ, specMap (σ : ℂ →+* ℂ) ≫ specMap i ≫ W.fromSpecStalk _ = ξ := by
  have := schemes_curves_exists_lem_198
  have : Countable W.functionField := by
    obtain ⟨_, ⟨U, hU, rfl⟩, x, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (genericPoint W)) isOpen_univ
    have : Nonempty U := ⟨⟨_, x⟩⟩
    have := functionField_isFractionRing_of_isAffineOpen W U hU
    have k := t.finiteType_appLE (U := ⊤) (isAffineOpen_top _) hU le_top
    have : Countable Γ(Spec (.of AlgebraicNumbers), ⊤) :=
      (Scheme.ΓSpecIso (.of AlgebraicNumbers)).commRingCatIsoToRingEquiv.injective.countable
    let _ := (t.appLE ⊤ U le_top).hom.toAlgebra
    obtain ⟨n, p, hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 k
    have : Countable (MvPolynomial (Fin n) Γ(Spec (.of AlgebraicNumbers), ⊤)) := Cardinal.mk_le_aleph0_iff.1
      (MvPolynomial.cardinalMk_le_max.trans (by simp [Cardinal.natCast_lt_aleph0.le]))
    have := hp.countable
    exact Function.Surjective.countable (f := fun q : Γ(W, U) × Γ(W, U) =>
      algebraMap _ W.functionField q.1 / algebraMap _ _ q.2) fun z =>
        let ⟨a, b, _, c⟩ := IsFractionRing.div_surjective (A := Γ(W, U)) z; ⟨(a, b), c⟩
  obtain ⟨a, ha⟩ := Spec.map_surjective (W.fromSpecStalk (genericPoint W) ≫ t)
  obtain ⟨L, _, _, e', f, r, h1, h2, h3⟩ := convex_measure_eq_lem_3862 e
    ((algebraMap W.functionField (AlgebraicClosure W.functionField)).comp a.hom)
    (Set.countable_range (algebraMap W.functionField (AlgebraicClosure W.functionField)))
  let i₀ : W.functionField →+* L := (f.rangeRestrictFieldEquiv.symm : f.fieldRange →+* L).comp
    ((algebraMap _ _).codRestrict _ fun z => h3 ⟨z, rfl⟩)
  have core_arithmetic_le_lem_4728 : ∀ z, f (i₀ z) = algebraMap _ _ z := fun z =>
    congrArg Subtype.val (f.rangeRestrictFieldEquiv.apply_symm_apply _)
  clear_value i₀
  refine ⟨r.comp i₀, ?_, ⟨?_⟩, fun ξ hξ => ?_⟩
  · have : (r.comp i₀).comp a.hom = e := h2 ▸ RingHom.ext fun z =>
      congrArg r (f.injective ((core_arithmetic_le_lem_4728 _).trans (RingHom.congr_fun h1 z).symm))
    rw [Category.assoc, ← ha, ← this]
    exact SchemesCurvesNs34.schemes_curves_eq_lem_1962 (r.comp i₀) a.hom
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
    obtain ⟨σ, hσ⟩ := polynomial_rings_eq_lem_1838 (L := W.functionField) (r.comp i₀) b.hom
    refine ⟨σ, ?_⟩
    rw [← Category.assoc, SchemesCurvesNs34.schemes_curves_eq_lem_1962, ← hb]
    exact congrArg (specMap · ≫ _) (RingHom.ext (g := b.hom) hσ)

theorem schemes_curves_eq_of_scheme_lem_1046 {W Z S T : Scheme.{0}} [AlgebraicGeometry.IsReduced W] (C : W.OpenCover)
    (ρ : ∀ i, C.X i ⟶ Z) {p : Z ⟶ S} [AlgebraicGeometry.IsSeparated p] {q : W ⟶ S}
    (w : ∀ i, ρ i ≫ p = C.f i ≫ q) {ξ : T ⟶ W} [IsDominant ξ] {y : T ⟶ Z} (ζ : ∀ i, T ⟶ C.X i)
    (matrix_linear_mem_lem_1776 : ∀ i, ζ i ≫ C.f i = ξ) (matrix_linear_ne_zero_lem_38 : ∀ i, ζ i ≫ ρ i = y) :
    ∃ G : W ⟶ Z, G ≫ p = q ∧ ∀ i, C.f i ≫ G = ρ i := by
  have convexMeasureDef_662 := C.ι_glueMorphisms ρ fun P P' => by
    have := isReduced_of_isOpenImmersion (pullback.fst (C.f P) (C.f P') ≫ C.f P)
    have e := (matrix_linear_mem_lem_1776 P).trans (matrix_linear_mem_lem_1776 P').symm
    have : IsDominant (pullback.lift _ _ e ≫ pullback.fst (C.f P) (C.f P') ≫ C.f P) := by
      rwa [pullback.lift_fst_assoc, matrix_linear_mem_lem_1776]
    have := IsDominant.of_comp_of_isOpenImmersion (pullback.lift _ _ e)
      (pullback.fst (C.f P) (C.f P') ≫ C.f P)
    refine ext_of_isDominant_of_isSeparated p ?_ (pullback.lift _ _ e) ?_
    · rw [Category.assoc, Category.assoc, w, w, pullback.condition_assoc]
    · rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, matrix_linear_ne_zero_lem_38, matrix_linear_ne_zero_lem_38]
  exact ⟨_, C.hom_ext _ _ fun P => by rw [reassoc_of% convexMeasureDef_662 P, w], convexMeasureDef_662⟩

def IsAbelianHeightsLePred24 {T : Scheme.{0}} (t : T ⟶ Spec (.of AlgebraicNumbers)) (P : SchemesCurvesNs36.CoreArithmeticNs1034 A) :
    Over.mk (t ≫ specMap (algebraMap K AlgebraicNumbers)) ⟶ A.X :=
  (Over.homMk t rfl : _ ⟶ spec (algebraMap K AlgebraicNumbers)) ≫ P.hom

theorem schemes_curves_eq_of_scheme_lem_80 {T : Scheme.{0}} {t : T ⟶ Spec (.of AlgebraicNumbers)} {R : Type} [CommRing R] {c : AlgebraicNumbers →+* R}
    {s : Spec (.of R) ⟶ T} (hs : s ≫ t = specMap c) {a} (ha : c.comp (algebraMap K AlgebraicNumbers) = a)
    (x : Over.mk (t ≫ specMap (algebraMap K AlgebraicNumbers)) ⟶ A.X) {Q : ArtinGaloisNs1088 A a} (h : s ≫ x.left = Q.artinGaloisDef_16)
    (P : SchemesCurvesNs36.CoreArithmeticNs1034 A) : s ≫ (x * IsAbelianHeightsLePred24 t P).left = (Q + ArtinGaloisNs1088.map A c ha P).artinGaloisDef_16 := by
  have := MonObj.comp_mul (matrix_linear_mem_lem_1994 t ha s hs) x (IsAbelianHeightsLePred24 t P)
  rw [show matrix_linear_mem_lem_1994 t ha s hs ≫ x = Q.hom from Over.OverMorphism.ext h,
    show matrix_linear_mem_lem_1994 t ha s hs ≫ IsAbelianHeightsLePred24 t P = (ArtinGaloisNs1088.map A c ha P).hom from Over.OverMorphism.ext
      ((Category.assoc s t P.artinGaloisDef_16).symm.trans (congrArg (· ≫ P.artinGaloisDef_16) hs))] at this
  exact congrArg CommaMorphism.left this

theorem schemes_curves_eq_lem_584 (P : SchemesCurvesNs36.CoreArithmeticNs1034 A) : ArtinGaloisNs1088.map A (RingHom.id AlgebraicNumbers) (schemes_curves_eq_lem_1826 K) P = P :=
  ArtinGaloisNs1088.ext ((congrArg (· ≫ P.artinGaloisDef_16) (scheme_eq_lem_82 AlgebraicNumbers)).trans (Category.id_comp _))

def schemesCurvesDef_50 (P : SchemesCurvesNs36.CoreArithmeticNs1034 A) : IsPolynomialRingsExistsPred102 A ⟶ IsPolynomialRingsExistsPred102 A :=
  pullback.lift ((Over.homMk (pullback.fst _ _) pullback.condition * IsAbelianHeightsLePred24 (pullback.snd _ _) P :
    Over.mk (_ ≫ _) ⟶ A.X).left) (pullback.snd _ _) (Over.w _)

@[reassoc] theorem schemes_curves_eq_lem_1562 (P : SchemesCurvesNs36.CoreArithmeticNs1034 A) : schemesCurvesDef_50 P ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

@[reassoc] theorem schemes_curves_eq_lem_1034 {R : Type} [CommRing R] {c : AlgebraicNumbers →+* R} {a}
    (ha : c.comp (algebraMap K AlgebraicNumbers) = a) (Q : ArtinGaloisNs1088 A a) (P : SchemesCurvesNs36.CoreArithmeticNs1034 A) :
    coeffSumDef_2 c ha Q ≫ schemesCurvesDef_50 P = coeffSumDef_2 c ha (Q + ArtinGaloisNs1088.map A c ha P) := pullback.hom_ext
  (by rw [Category.assoc, schemesCurvesDef_50, pullback.lift_fst, schemes_curves_eq_lem_216]
      exact schemes_curves_eq_of_scheme_lem_80 (schemes_curves_eq_lem_1148 _ _ _) ha _ (schemes_curves_eq_lem_216 _ _ _) P)
  (by rw [Category.assoc, schemes_curves_eq_lem_1562, schemes_curves_eq_lem_1148, schemes_curves_eq_lem_1148])

theorem schemes_curves_eq_lem_1208 {P Q : SchemesCurvesNs36.CoreArithmeticNs1034 A} (h : P + Q = 0) : schemesCurvesDef_50 P ≫ schemesCurvesDef_50 Q = 𝟙 _ := pullback.hom_ext
  (schemes_curves_eq_lem_3946 (by simp only [Category.assoc, pullback.condition, schemes_curves_eq_lem_1562_assoc, Category.id_comp])
    fun R => by
      rw [Category.assoc, schemes_curves_eq_lem_1034_assoc, schemes_curves_eq_lem_1034_assoc, add_assoc, ← map_add, h, map_zero, add_zero,
        Category.id_comp])
  (by rw [Category.assoc, schemes_curves_eq_lem_1562, schemes_curves_eq_lem_1562, Category.id_comp])

instance (P : SchemesCurvesNs36.CoreArithmeticNs1034 A) : IsIso (schemesCurvesDef_50 P) :=
  ⟨schemesCurvesDef_50 (-P), schemes_curves_eq_lem_1208 (add_neg_cancel P), schemes_curves_eq_lem_1208 (neg_add_cancel P)⟩

theorem schemes_curves_exists_lem_12 {R : Type} [CommRing R] {c : AlgebraicNumbers →+* R} {a} (ha : c.comp (algebraMap K AlgebraicNumbers) = a)
    {s : Spec (.of R) ⟶ IsPolynomialRingsExistsPred102 A} (hs : s ≫ pullback.snd _ _ = specMap c) : ∃ Q, s = coeffSumDef_2 c ha Q :=
  ⟨IsSchemesCurvesEqPred272 (s ≫ pullback.fst _ _) (by
    rw [Category.assoc, pullback.condition, reassoc_of% hs, SchemesCurvesNs34.schemes_curves_eq_lem_1962, ha]),
    pullback.hom_ext (by rw [schemes_curves_eq_lem_216]; rfl) (by rw [schemes_curves_eq_lem_1148, hs])⟩

theorem artin_galois_mem_lem_454 (f : CoreArithmeticNs2664 A e →+ CoreArithmeticNs2664 B e) (h : ∀ (σ : RingAut ℂ) (k : ∀ z, σ (e z) = e z) Q,
    f (val_lt_lem_128 A (fun z _ => k z) Q) = val_lt_lem_128 B (fun z _ => k z) (f Q)) :
    ∃ φ : SchemesCurvesNs36.CoreArithmeticNs1034 A →+ SchemesCurvesNs36.CoreArithmeticNs1034 B, SchemesCurvesNs918 φ ∧ ∀ P, ArtinGaloisNs1088.map B e rfl (φ P) = f (ArtinGaloisNs1088.map A e rfl P) := by
  have := schemes_curves_eq_lem_1242 e
  choose φ hφ using fun P : SchemesCurvesNs36.CoreArithmeticNs1034 A => show ∃ R, ArtinGaloisNs1088.map B e rfl R = f (ArtinGaloisNs1088.map A e rfl P) by
    obtain ⟨y, hy⟩ := schemes_curves_eq_of_scheme_lem_746 e (f (ArtinGaloisNs1088.map A e rfl P)).artinGaloisDef_16 fun σ k => congrArg ArtinGaloisNs1088.artinGaloisDef_16
      ((h σ k _).symm.trans (congrArg f (SchemesCurvesNs450.schemes_curves_eq_lem_1958 (RingHom.ext k) _ _ rfl P)))
    exact ⟨IsSchemesCurvesEqPred272 y (by rw [← cancel_epi (specMap e), reassoc_of% hy, SchemesCurvesNs34.schemes_curves_eq_lem_3556, SchemesCurvesNs34.schemes_curves_eq_lem_1962]),
      ArtinGaloisNs1088.ext hy⟩
  let φ' := AddMonoidHom.mk' φ fun P Q => inj_prop_lem_106 B e rfl (by simp only [hφ, map_add])
  refine ⟨φ', ?_, hφ⟩
  obtain ⟨i, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670⟩ := schemes_curves_eq_of_scheme_lem_1124 (pullback.snd _ _ : IsPolynomialRingsExistsPred102 A ⟶ _) e
  obtain ⟨Q, hQ⟩ := schemes_curves_exists_lem_12 rfl core_arithmetic_le_lem_4728
  have mv : ∀ (σ : RingAut ℂ) R, specMap (σ : ℂ →+* ℂ) ≫ coeffSumDef_2 e rfl Q = coeffSumDef_2 e rfl R →
      specMap (σ : ℂ →+* ℂ) ≫ (f Q).artinGaloisDef_16 = (f R).artinGaloisDef_16 := fun σ R c => by
    have k := congrArg (· ≫ pullback.snd _ _) c
    have k' := congrArg (· ≫ pullback.fst _ _) c
    simp only [Category.assoc, schemes_curves_eq_lem_1148, schemes_curves_eq_lem_216, SchemesCurvesNs34.schemes_curves_eq_lem_1962] at k k'
    exact congrArg ArtinGaloisNs1088.artinGaloisDef_16 ((h σ (RingHom.congr_fun (schemes_curves_eq_lem_2652 k)) Q).symm.trans (congrArg f (ArtinGaloisNs1088.ext k')))
  obtain ⟨y, hy⟩ := schemes_curves_eq_of_scheme_lem_746 i (f Q).artinGaloisDef_16 fun σ k => mv σ Q (by
    rw [← hQ, ← Category.assoc, SchemesCurvesNs34.schemes_curves_eq_lem_1962, RingHom.ext (f := RingHom.comp _ i) k])
  have := schemes_curves_eq_lem_1242 i
  obtain ⟨U, hU, ρ, r1, r2⟩ := spread_out_of_isGermInjective'
    ((pullback.snd _ _ : IsPolynomialRingsExistsPred102 A ⟶ _) ≫ specMap (algebraMap F AlgebraicNumbers)) B.X.hom (x := genericPoint _) y
    ((cancel_epi (specMap i)).1 ((Category.assoc _ _ _).symm.trans (by
      rw [hy, SchemesCurvesNs34.schemes_curves_eq_lem_3556, ← SchemesCurvesNs34.schemes_curves_eq_lem_1962, ← core_arithmetic_le_lem_4728, Category.assoc, Category.assoc])))
  obtain ⟨ξ, n1, polynomial_rings_not_lem_24⟩ : ∃ ξ : Spec (.of ℂ) ⟶ U, ξ ≫ U.ι = coeffSumDef_2 e rfl Q ∧ ξ ≫ ρ = (f Q).artinGaloisDef_16 :=
    ⟨specMap i ≫ U.fromSpecStalkOfMem _ hU, by
      rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]; exact hQ, by
      rw [Category.assoc, ← r1]; exact hy⟩
  rw [hQ] at core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670
  let t := U.ι ≫ (pullback.snd _ _ : IsPolynomialRingsExistsPred102 A ⟶ _)
  let r : Over.mk (t ≫ specMap (algebraMap F AlgebraicNumbers)) ⟶ B.X :=
    Over.homMk ρ (r2.trans (Category.assoc _ _ _).symm)
  have : JacobsonSpace U := LocallyOfFiniteType.jacobsonSpace t
  have : JacobsonSpace (IsPolynomialRingsExistsPred102 A) := LocallyOfFiniteType.jacobsonSpace (pullback.snd _ _ : IsPolynomialRingsExistsPred102 A ⟶ _)
  obtain ⟨x₀, -, c₀⟩ := nonempty_inter_closedPoints (X := U) (Z := Set.univ) ⟨⟨_, hU⟩, trivial⟩
    isClosed_univ.isLocallyClosed
  obtain ⟨s, hs⟩ : ∃ s, s ≫ t = specMap (RingHom.id AlgebraicNumbers) :=
    ⟨_, (pointOfClosedPoint_comp t x₀ c₀).trans (scheme_eq_lem_82 AlgebraicNumbers).symm⟩
  obtain ⟨P₀, h₀⟩ := schemes_curves_exists_lem_12 (schemes_curves_eq_lem_1826 K) ((Category.assoc _ _ _).trans hs)
  have st : ∀ P, s ≫ U.ι ≫ schemesCurvesDef_50 (P - P₀) = coeffSumDef_2 _ (schemes_curves_eq_lem_1826 K) P := fun P => by
    rw [reassoc_of% h₀, schemes_curves_eq_lem_1034, schemes_curves_eq_lem_584, add_sub_cancel]
  let R₀ : SchemesCurvesNs36.CoreArithmeticNs1034 B := schemesCurvesDef_6 (matrix_linear_mem_lem_1994 t (schemes_curves_eq_lem_1826 F) s hs ≫ r)
  let C : (IsPolynomialRingsExistsPred102 A).OpenCover := Scheme.Cover.mkOfCovers (SchemesCurvesNs36.CoreArithmeticNs1034 A) (fun _ => U)
    (fun P => U.ι ≫ schemesCurvesDef_50 (P - P₀)) (fun x => by
      by_contra c
      obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := nonempty_inter_closedPoints
        (Z := (⋃ P, Set.range (U.ι ≫ schemesCurvesDef_50 (P - P₀)))ᶜ) ⟨x, by simpa using c⟩
        (isOpen_iUnion fun P => IsOpenImmersion.isOpen_range _).isClosed_compl.isLocallyClosed
      obtain ⟨P, hP⟩ := schemes_curves_exists_lem_12 (schemes_curves_eq_lem_1826 K)
        ((pointOfClosedPoint_comp (pullback.snd _ _ : IsPolynomialRingsExistsPred102 A ⟶ _) z matrix_linear_ne_zero_lem_38).trans (scheme_eq_lem_82 AlgebraicNumbers).symm)
      refine matrix_linear_mem_lem_1776 (Set.mem_iUnion.2 ⟨P, s (IsLocalRing.closedPoint AlgebraicNumbers), ?_⟩)
      refine (Scheme.Hom.comp_apply _ _ _).symm.trans ?_
      rw [st, ← hP]
      exact pointOfClosedPoint_apply ..) fun _ => inferInstance
  choose ζ matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 using fun P : SchemesCurvesNs36.CoreArithmeticNs1034 A => show ∃ ζ : Spec (.of ℂ) ⟶ U,
      ζ ≫ U.ι ≫ schemesCurvesDef_50 (P - P₀) = coeffSumDef_2 e rfl Q ∧ ζ ≫ (r * IsAbelianHeightsLePred24 t (φ P - R₀)).left =
        (f Q + f (ArtinGaloisNs1088.map A e rfl P₀) - ArtinGaloisNs1088.map B e rfl R₀).artinGaloisDef_16 by
    obtain ⟨σ, hσ⟩ := core_arithmetic_le_lem_3670 (coeffSumDef_2 e rfl Q ≫ schemesCurvesDef_50 (P₀ - P)) inferInstance
    refine ⟨specMap (σ : ℂ →+* ℂ) ≫ ξ, by
      rw [Category.assoc, reassoc_of% n1, reassoc_of% hσ, schemes_curves_eq_lem_1208 (by abel), Category.comp_id], ?_⟩
    rw [schemes_curves_eq_lem_1034] at hσ
    refine (schemes_curves_eq_of_scheme_lem_80 (c := e) (by rw [Category.assoc, reassoc_of% n1, reassoc_of% hσ, schemes_curves_eq_lem_1148]) rfl r
      ((Category.assoc _ _ _).trans ((congrArg _ polynomial_rings_not_lem_24).trans (mv σ _ hσ))) _).trans (congrArg _ ?_)
    simp only [map_add, map_sub, hφ]
    abel
  obtain ⟨G, g1, g2⟩ := schemes_curves_eq_of_scheme_lem_1046 C (fun P => (r * IsAbelianHeightsLePred24 t (φ P - R₀)).left) (p := B.X.hom)
    (q := pullback.snd _ _ ≫ specMap (algebraMap F AlgebraicNumbers)) (fun P => (Over.w _).trans (by
      change (U.ι ≫ _) ≫ _ = (U.ι ≫ schemesCurvesDef_50 _) ≫ _
      rw [Category.assoc, Category.assoc, schemes_curves_eq_lem_1562_assoc])) ζ matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38
  refine ⟨G, g1, fun P q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 => ?_⟩
  obtain rfl : q = s ≫ U.ι ≫ schemesCurvesDef_50 (P - P₀) := (pullback.hom_ext (by rw [witt_subspace_eq_lem_336, schemes_curves_eq_lem_216])
    (by rw [core_arithmetic_exists_lem_182, schemes_curves_eq_lem_1148, scheme_eq_lem_82])).trans (st P).symm
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (s ≫ ·) (g2 P))).symm
  refine Eq.trans ?_ (schemes_curves_eq_of_scheme_lem_80 hs (schemes_curves_eq_lem_1826 F) r (Q := R₀) rfl _).symm
  rw [schemes_curves_eq_lem_584, add_sub_cancel]
  rfl

end

end CoreArithmeticNs1650.CoreArithmeticNs2796

end
