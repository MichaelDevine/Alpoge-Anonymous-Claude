import Mathlib.AlgebraicGeometry.SpreadingOut
import Proofs.SchemesCurves.AbelianHeightsNs338SchemesCurvesEqPart2
import Proofs.MatrixLinear.TorusFourierNs22MatrixLinearNe

section

section
open ExplicitBounds.WittSubspaceNs492 ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
open Matrix CategoryTheory AlgebraicGeometry
noncomputable section
namespace ExplicitBounds.AbelianVariety.AbelianHeightsNs338

variable {K M : artinGaloisDef_1604} {e : artinGaloisDef_782 →+* ℂ} {ε : ℚ → artinGaloisDef_782} {g : ℕ}

abbrev schemesCurvesDef_846 (A : SchemesCurvesPointsNs K) (e : artinGaloisDef_782 →+* ℂ) :=
  SchemesCurvesPointsNs2 A (e.comp (algebraMap K artinGaloisDef_782))

abbrev schemesCurvesDef_560 (A : SchemesCurvesPointsNs K) {σ : RingAut ℂ} (h : ∀ z ∈ K, σ (e z) = e z) :
    schemesCurvesDef_846 A e →+ schemesCurvesDef_846 A e :=
  SchemesCurvesPointsNs2.schemesCurvesDef_528 A (σ : ℂ →+* ℂ) (artin_galois_eq_lem_9052 h)

structure SchemesCurvesNs586 (A : SchemesCurvesPointsNs K) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (j : MatrixStruct42 (Fin g) →+ schemesCurvesDef_846 A e) : Prop where
  dim : schemesCurvesDef_874 A = g
  sg : ComplexAnalyticNs12 Ω
  ker : j.ker ≤ wittSubspaceDef_940 g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ wittSubspaceDef_940 g, j (m • l) = 0
  exp : ∃ (U : A.X.left.Opens) (t : Fin g → Γ(A.X.left, U)) (u : _) (N : Matrix (Fin g) (Fin g) ℂ),
    SchemesCurvesStruct122 t u ∧ N.det ≠ 0 ∧ ∀ a, j a = u (N *ᵥ matrixDef_640 Ω a)

structure ArtinGaloisNs292 (A : SchemesCurvesPointsNs K) (X : MatrixLinearStruct148 M e ε (Fin g))
    (π : WittSubspaceStruct296 (Fin g) →+ SchemesCurvesStruct92 A) : Prop where
  le : K ≤ M
  ker : π.ker ≤ submoduleMatrixPrimeDef _ ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ submoduleMatrixPrimeDef _, π (m • l) = 0
  combinatorics_graph_eq_lem_462 : ∀ P, IsOfFinAddOrder P → P ∈ π.range
  galois_mem_lem_4 : ∀ (γ : primeDef_158 M) (σ : primeDef_158 K), σ.1 = γ.1 → ∀ a a' : WittSubspaceStruct296 (Fin g),
    σ • π a = π a' → X.Φ γ a = a'
  matrix_linear_eq_lem_6810 : ∃ j, SchemesCurvesNs586 A X.Ω j ∧ ∀ a, SchemesCurvesPointsNs2.schemesCurvesDef_528 A e rfl (π a) = j (wittSubspaceDef_998 a)

end ExplicitBounds.AbelianVariety.AbelianHeightsNs338

end

end

section
open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.PolynomialRingsNs24
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ExplicitBounds.AbelianVariety.AbelianHeightsNs338

variable {K F M M' : artinGaloisDef_1604} {A : SchemesCurvesPointsNs K} {B : SchemesCurvesPointsNs F} {e : artinGaloisDef_782 →+* ℂ} {ε : ℚ →
    artinGaloisDef_782} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}

abbrev matrixDef_248 (A : SchemesCurvesStruct128 K) : SchemesCurvesPointsNs K := ⟨A.X, A.grp, A.proper, A.integral⟩

end ExplicitBounds.AbelianVariety.AbelianHeightsNs338

end

end

section
open ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ExplicitBounds.AbelianVariety.AbelianHeightsNs338

variable {K F M M' : artinGaloisDef_1604} {A : SchemesCurvesPointsNs K} {B : SchemesCurvesPointsNs F} {e : artinGaloisDef_782 →+* ℂ} {ε : ℚ →
    artinGaloisDef_782} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : MatrixStruct42 (Fin g) →+ schemesCurvesDef_846 A e}
  {j' : MatrixStruct42 (Fin g') →+ schemesCurvesDef_846 B e} {X : MatrixLinearStruct148 M e ε (Fin g)}
    {Y : MatrixLinearStruct148 M' e ε (Fin g')}
  {π : WittSubspaceStruct296 (Fin g) →+ SchemesCurvesStruct92 A} {π' : WittSubspaceStruct296 (Fin g') →+ SchemesCurvesStruct92 B}

theorem schemes_curves_ne_zero_lem_98 (h : ArtinGaloisNs292 A X π) (a) :
    ∃ n : ℕ, n ≠ 0 ∧ n • π a = 0 := by
  obtain ⟨m, m0, k⟩ := h.ker.2
  obtain ⟨n, n0, l⟩ := complex_analytic_ne_zero_lem_14 a
  exact ⟨m * n, mul_ne_zero m0 n0, by rw [← map_nsmul, mul_smul, k _ l]⟩

end ExplicitBounds.AbelianVariety.AbelianHeightsNs338

end

end

end

section

section
open ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ExplicitBounds.AbelianVariety.AbelianHeightsNs338

variable {K F M M' : artinGaloisDef_1604} {A : SchemesCurvesPointsNs K} {B : SchemesCurvesPointsNs F} {e : artinGaloisDef_782 →+* ℂ} {ε : ℚ →
    artinGaloisDef_782} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : MatrixStruct42 (Fin g) →+ schemesCurvesDef_846 A e}
  {j' : MatrixStruct42 (Fin g') →+ schemesCurvesDef_846 B e} {X : MatrixLinearStruct148 M e ε (Fin g)}
    {Y : MatrixLinearStruct148 M' e ε (Fin g')}
  {π : WittSubspaceStruct296 (Fin g) →+ SchemesCurvesStruct92 A} {π' : WittSubspaceStruct296 (Fin g') →+ SchemesCurvesStruct92 B}
section
open Limits MonObj

private theorem schemes_curves_eq_of_scheme_lem_1072 {Z : Scheme.{0}} (y : Spec (.of ℂ) ⟶ Z)
    {R : CommRingCat.{0}} (θ : Spec R ⟶ Z)
    [IsOpenImmersion θ] (h : y (IsLocalRing.closedPoint ℂ) ∈ Set.range θ) :
    ∃ w : R →+* ℂ, y = schemesCurvesDef_794 w ≫ θ := by
  obtain ⟨w, hw⟩ := Spec.map_surjective (IsOpenImmersion.lift θ y (by
    rintro _ ⟨x, rfl⟩
    rwa [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]))
  exact ⟨w.hom, by
    rw [schemesCurvesDef_794, CommRingCat.ofHom_hom, hw]; exact (IsOpenImmersion.lift_fac _ _ _).symm⟩

private theorem schemes_curves_eq_lem_2106 {R S : Type} [CommRing R] [CommRing S] {a b : R →+* S}
    (h : schemesCurvesDef_794 a = schemesCurvesDef_794 b) :
    a = b := congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private theorem schemes_curves_eq_lem_1578 {L : Type} [Field L] (i : L →+* ℂ) : Epi (schemesCurvesDef_794 i) := by
  have : Flat (schemesCurvesDef_794 i) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := i.toAlgebra
    exact (inferInstance : Module.Flat L ℂ)
  have : Surjective (schemesCurvesDef_794 i) :=
    ⟨fun x => ⟨IsLocalRing.closedPoint ℂ, Subsingleton.elim _ _⟩⟩
  exact Flat.epi_of_flat_of_surjective _

private theorem schemes_curves_eq_of_scheme_lem_412 {Z : Scheme.{0}} {L : Type} [Field L]
    (i : L →+* ℂ)
    (y : Spec (.of ℂ) ⟶ Z)
    (h : ∀ σ : RingAut ℂ, (∀ z, σ (i z) = i z) → schemesCurvesDef_794 (σ : ℂ →+* ℂ) ≫ y = y) :
    ∃ y₀ : Spec (.of L) ⟶ Z, schemesCurvesDef_794 i ≫ y₀ = y := by
  obtain ⟨R, θ, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := y (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨w, rfl⟩ := schemes_curves_eq_of_scheme_lem_1072 y θ hy
  have m : ∀ r, w r ∈ i.fieldRange := fun r => by
    simpa using polynomial_rings_exists_lem_532 1 i.fieldRange (x := w r) fun σ hσ => by
      have := h σ fun z => hσ _ ⟨z, rfl⟩
      rw [← Category.assoc, cancel_mono, schemes_curves_eq_lem_1108] at this
      exact RingHom.congr_fun (schemes_curves_eq_lem_2106 this) r
  refine ⟨schemesCurvesDef_794 ((i.rangeRestrictFieldEquiv.symm : _ →+* L).comp (w.codRestrict _ m)) ≫ θ,
    ?_⟩
  rw [← Category.assoc, schemes_curves_eq_lem_1108]
  exact congrArg (schemesCurvesDef_794 · ≫ θ) (RingHom.ext fun r =>
    congrArg Subtype.val (i.rangeRestrictFieldEquiv.apply_symm_apply ⟨_, m r⟩))

private theorem schemes_curves_eq_of_scheme_lem_1022 {W : Scheme.{0}} [IsIntegral W]
    (t : W ⟶ Spec (.of artinGaloisDef_782))
    [LocallyOfFiniteType t]
    (e : artinGaloisDef_782 →+* ℂ) : ∃ i : W.functionField →+* ℂ,
      (schemesCurvesDef_794 i ≫ W.fromSpecStalk _) ≫ t = schemesCurvesDef_794 e ∧
        IsDominant (schemesCurvesDef_794 i ≫ W.fromSpecStalk _) ∧
      ∀ ξ : Spec (.of ℂ) ⟶ W, IsDominant ξ →
        ∃ σ : RingAut ℂ, schemesCurvesDef_794 (σ : ℂ →+* ℂ) ≫ schemesCurvesDef_794 i ≫ W.fromSpecStalk _ = ξ := by
  have := artin_galois_exists_lem_248
  have : Countable W.functionField := by
    obtain ⟨_, ⟨U, hU, rfl⟩, x, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (genericPoint W)) isOpen_univ
    have : Nonempty U := ⟨⟨_, x⟩⟩
    have := functionField_isFractionRing_of_isAffineOpen W U hU
    have k := t.finiteType_appLE (U := ⊤) (isAffineOpen_top _) hU le_top
    have : Countable Γ(Spec (.of artinGaloisDef_782), ⊤) :=
      (Scheme.ΓSpecIso (.of artinGaloisDef_782)).commRingCatIsoToRingEquiv.injective.countable
    let _ := (t.appLE ⊤ U le_top).hom.toAlgebra
    obtain ⟨n, p, hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 k
    have : Countable (MvPolynomial (Fin n) Γ(Spec (.of artinGaloisDef_782), ⊤)) :=
      Cardinal.mk_le_aleph0_iff.1
      (MvPolynomial.cardinalMk_le_max.trans (by simp [Cardinal.natCast_lt_aleph0.le]))
    have := hp.countable
    exact Function.Surjective.countable (f := fun q : Γ(W, U) × Γ(W, U) =>
      algebraMap _ W.functionField q.1 / algebraMap _ _ q.2) fun z =>
        let ⟨a, b, _, c⟩ := IsFractionRing.div_surjective (A := Γ(W, U)) z; ⟨(a, b), c⟩
  obtain ⟨a, ha⟩ := Spec.map_surjective (W.fromSpecStalk (genericPoint W) ≫ t)
  obtain ⟨L, _, _, e', f, r, h1, h2, h3⟩ := PolynomialRingsStruct18 e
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
    exact schemes_curves_eq_lem_1108 (r.comp i₀) a.hom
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
    obtain ⟨σ, hσ⟩ := polynomial_rings_eq_lem_1550 (L := W.functionField) (r.comp i₀) b.hom
    refine ⟨σ, ?_⟩
    rw [← Category.assoc, schemes_curves_eq_lem_1108, ← hb]
    exact congrArg (schemesCurvesDef_794 · ≫ _) (RingHom.ext (g := b.hom) hσ)

private theorem schemes_curves_eq_of_scheme_lem_60 {W Z S T : Scheme.{0}} [AlgebraicGeometry.IsReduced W]
    (C : W.OpenCover)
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

def schemeDef_20 {T : Scheme.{0}} (t : T ⟶ Spec (.of artinGaloisDef_782)) (P : SchemesCurvesStruct92 A) :
    Over.mk (t ≫ schemesCurvesDef_794 (algebraMap K artinGaloisDef_782)) ⟶ A.X :=
  (Over.homMk t rfl : _ ⟶ schemesCurvesDef_462 (algebraMap K artinGaloisDef_782)) ≫ P.schemesCurvesDef_356

private theorem schemes_curves_eq_of_scheme_lem_754 {T : Scheme.{0}} {t : T ⟶ Spec (.of artinGaloisDef_782)} {R : Type}
    [CommRing R] {c : artinGaloisDef_782 →+* R}
    {s : Spec (.of R) ⟶ T} (hs : s ≫ t = schemesCurvesDef_794 c) {a}
      (ha : c.comp (algebraMap K artinGaloisDef_782) = a)
    (x : Over.mk (t ≫ schemesCurvesDef_794 (algebraMap K artinGaloisDef_782)) ⟶ A.X) {Q : SchemesCurvesPointsNs2 A a}
      (h : s ≫ x.left = Q.schemesCurvesDef)
    (P : SchemesCurvesStruct92 A) :
      s ≫ (x * schemeDef_20 t P).left = (Q + SchemesCurvesPointsNs2.schemesCurvesDef_528 A c ha P).schemesCurvesDef := by
  have := MonObj.comp_mul (schemesCurvesDef_300 t ha s hs) x (schemeDef_20 t P)
  rw [show schemesCurvesDef_300 t ha s hs ≫ x = Q.schemesCurvesDef_356 from Over.OverMorphism.ext h,
    show schemesCurvesDef_300 t ha s hs ≫ schemeDef_20 t P = (SchemesCurvesPointsNs2.schemesCurvesDef_528 A c ha P).schemesCurvesDef_356
      from Over.OverMorphism.ext
      ((Category.assoc s t P.schemesCurvesDef).symm.trans (congrArg (· ≫ P.schemesCurvesDef) hs))] at this
  exact congrArg CommaMorphism.left this

private theorem schemes_curves_eq_lem_774 (P : SchemesCurvesStruct92 A) :
    SchemesCurvesPointsNs2.schemesCurvesDef_528 A (RingHom.id artinGaloisDef_782) (schemes_curves_eq_lem_238 K) P = P :=
  SchemesCurvesPointsNs2.ext ((congrArg (· ≫ P.schemesCurvesDef) (scheme_eq_lem_302 artinGaloisDef_782)).trans
    (Category.id_comp _))

def matrixMatrixDef (P : SchemesCurvesStruct92 A) : schemeDef_138 A ⟶ schemeDef_138 A :=
  pullback.lift ((Over.homMk (pullback.fst _ _) pullback.condition * schemeDef_20
    (pullback.snd _ _) P :
    Over.mk (_ ≫ _) ⟶ A.X).left) (pullback.snd _ _) (Over.w _)

@[reassoc] theorem schemes_curves_eq_lem_1096 (P : SchemesCurvesStruct92 A) :
    matrixMatrixDef P ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

@[reassoc] theorem schemes_curves_eq_lem_1690 {R : Type} [CommRing R] {c : artinGaloisDef_782 →+* R} {a}
    (ha : c.comp (algebraMap K artinGaloisDef_782) = a) (Q : SchemesCurvesPointsNs2 A a) (P : SchemesCurvesStruct92 A) :
    core_arithmetic_eq_lem_20738 c ha Q ≫ matrixMatrixDef P = core_arithmetic_eq_lem_20738 c ha (Q + SchemesCurvesPointsNs2.schemesCurvesDef_528 A c ha P) :=
      pullback.hom_ext
  (by rw [Category.assoc, matrixMatrixDef, pullback.lift_fst, schemes_curves_eq_lem_300]
      exact schemes_curves_eq_of_scheme_lem_754 (schemes_curves_eq_lem_1268 _ _ _) ha _ (schemes_curves_eq_lem_300 _ _ _) P)
  (by rw [Category.assoc, schemes_curves_eq_lem_1096, schemes_curves_eq_lem_1268, schemes_curves_eq_lem_1268])

private theorem schemes_curves_eq_lem_704 {P Q : SchemesCurvesStruct92 A} (h : P + Q = 0) :
    matrixMatrixDef P ≫ matrixMatrixDef Q = 𝟙 _ := pullback.hom_ext
  (schemes_curves_eq_lem_1330 (by
    simp only [Category.assoc, pullback.condition, schemes_curves_eq_lem_1096_assoc, Category.id_comp])
    fun R => by
      rw [Category.assoc, schemes_curves_eq_lem_1690_assoc, schemes_curves_eq_lem_1690_assoc, add_assoc,
        ← map_add, h, map_zero, add_zero,
        Category.id_comp])
  (by rw [Category.assoc, schemes_curves_eq_lem_1096, schemes_curves_eq_lem_1096, Category.id_comp])

instance (P : SchemesCurvesStruct92 A) : IsIso (matrixMatrixDef P) :=
  ⟨matrixMatrixDef (-P), schemes_curves_eq_lem_704 (add_neg_cancel P),
    schemes_curves_eq_lem_704 (neg_add_cancel P)⟩

private theorem schemes_curves_exists_lem_240 {R : Type} [CommRing R] {c : artinGaloisDef_782 →+* R} {a}
    (ha : c.comp (algebraMap K artinGaloisDef_782) = a)
    {s : Spec (.of R) ⟶ schemeDef_138 A} (hs : s ≫ pullback.snd _ _ = schemesCurvesDef_794 c) :
      ∃ Q, s = core_arithmetic_eq_lem_20738 c ha Q :=
  ⟨schemesCurvesDef_630 (s ≫ pullback.fst _ _) (by
    rw [Category.assoc, pullback.condition, reassoc_of% hs, schemes_curves_eq_lem_1108, ha]),
    pullback.hom_ext (by rw [schemes_curves_eq_lem_300]; rfl) (by rw [schemes_curves_eq_lem_1268, hs])⟩

theorem schemes_curves_eq_lem_780 (f : schemesCurvesDef_846 A e →+ schemesCurvesDef_846 B e)
    (h : ∀ (σ : RingAut ℂ) (k : ∀ z, σ (e z) = e z) Q,
    f (schemesCurvesDef_560 A (fun z _ => k z) Q) = schemesCurvesDef_560 B (fun z _ => k z) (f Q)) :
    ∃ φ : SchemesCurvesStruct92 A →+ SchemesCurvesStruct92 B, SchemesCurvesNs526 φ ∧ ∀ P,
      SchemesCurvesPointsNs2.schemesCurvesDef_528 B e rfl (φ P) = f (SchemesCurvesPointsNs2.schemesCurvesDef_528 A e rfl P) := by
  have := schemes_curves_eq_lem_1578 e
  choose φ hφ using fun P : SchemesCurvesStruct92 A => show ∃ R,
    SchemesCurvesPointsNs2.schemesCurvesDef_528 B e rfl R = f (SchemesCurvesPointsNs2.schemesCurvesDef_528 A e rfl P) by
    obtain ⟨y, hy⟩ :=
      schemes_curves_eq_of_scheme_lem_412 e (f (SchemesCurvesPointsNs2.schemesCurvesDef_528 A e rfl P)).schemesCurvesDef fun σ
      k => congrArg SchemesCurvesPointsNs2.schemesCurvesDef
      ((h σ k _).symm.trans (congrArg f (schemes_curves_eq_lem_1816 (RingHom.ext k) _ _ rfl P)))
    exact ⟨schemesCurvesDef_630 y (by
      rw [← cancel_epi (schemesCurvesDef_794 e), reassoc_of% hy, schemes_curves_eq_lem_78,
        schemes_curves_eq_lem_1108]),
      SchemesCurvesPointsNs2.ext hy⟩
  let φ' := AddMonoidHom.mk' φ fun P Q => inj_prop_lem_244 B e rfl (by
    simp only [hφ, map_add])
  refine ⟨φ', ?_, hφ⟩
  obtain ⟨i, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670⟩ := schemes_curves_eq_of_scheme_lem_1022 (pullback.snd _ _ : schemeDef_138 A ⟶ _) e
  obtain ⟨Q, hQ⟩ := schemes_curves_exists_lem_240 rfl core_arithmetic_le_lem_4728
  have mv : ∀ (σ : RingAut ℂ) R,
    schemesCurvesDef_794 (σ : ℂ →+* ℂ) ≫ core_arithmetic_eq_lem_20738 e rfl Q = core_arithmetic_eq_lem_20738 e rfl R →
      schemesCurvesDef_794 (σ : ℂ →+* ℂ) ≫ (f Q).schemesCurvesDef = (f R).schemesCurvesDef := fun σ R c => by
    have k := congrArg (· ≫ pullback.snd _ _) c
    have k' := congrArg (· ≫ pullback.fst _ _) c
    simp only [Category.assoc, schemes_curves_eq_lem_1268, schemes_curves_eq_lem_300, schemes_curves_eq_lem_1108] at k k'
    exact congrArg SchemesCurvesPointsNs2.schemesCurvesDef
      ((h σ (RingHom.congr_fun (schemes_curves_eq_lem_2106 k)) Q).symm.trans
      (congrArg f (SchemesCurvesPointsNs2.ext k')))
  obtain ⟨y, hy⟩ := schemes_curves_eq_of_scheme_lem_412 i (f Q).schemesCurvesDef fun σ k => mv σ Q (by
    rw [← hQ, ← Category.assoc, schemes_curves_eq_lem_1108, RingHom.ext (f := RingHom.comp _ i) k])
  have := schemes_curves_eq_lem_1578 i
  obtain ⟨U, hU, ρ, r1, r2⟩ := spread_out_of_isGermInjective'
    ((pullback.snd _ _ : schemeDef_138 A ⟶ _) ≫ schemesCurvesDef_794 (algebraMap F artinGaloisDef_782)) B.X.hom
      (x := genericPoint _) y
    ((cancel_epi (schemesCurvesDef_794 i)).1 ((Category.assoc _ _ _).symm.trans (by
      rw [hy, schemes_curves_eq_lem_78, ← schemes_curves_eq_lem_1108, ← core_arithmetic_le_lem_4728, Category.assoc,
        Category.assoc])))
  obtain ⟨ξ, n1, polynomial_rings_not_lem_24⟩ : ∃ ξ : Spec (.of ℂ) ⟶ U, ξ ≫ U.ι = core_arithmetic_eq_lem_20738 e rfl Q ∧
    ξ ≫ ρ = (f Q).schemesCurvesDef :=
    ⟨schemesCurvesDef_794 i ≫ U.fromSpecStalkOfMem _ hU, by
      rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]; exact hQ, by
      rw [Category.assoc, ← r1]; exact hy⟩
  rw [hQ] at core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670
  let t := U.ι ≫ (pullback.snd _ _ : schemeDef_138 A ⟶ _)
  let r : Over.mk (t ≫ schemesCurvesDef_794 (algebraMap F artinGaloisDef_782)) ⟶ B.X :=
    Over.homMk ρ (r2.trans (Category.assoc _ _ _).symm)
  have : JacobsonSpace U := LocallyOfFiniteType.jacobsonSpace t
  have : JacobsonSpace (schemeDef_138 A) :=
    LocallyOfFiniteType.jacobsonSpace (pullback.snd _ _ : schemeDef_138 A ⟶ _)
  obtain ⟨x₀, -, c₀⟩ := nonempty_inter_closedPoints (X := U) (Z := Set.univ) ⟨⟨_, hU⟩, trivial⟩
    isClosed_univ.isLocallyClosed
  obtain ⟨s, hs⟩ : ∃ s, s ≫ t = schemesCurvesDef_794 (RingHom.id artinGaloisDef_782) :=
    ⟨_, (pointOfClosedPoint_comp t x₀ c₀).trans (scheme_eq_lem_302 artinGaloisDef_782).symm⟩
  obtain ⟨P₀, h₀⟩ :=
    schemes_curves_exists_lem_240 (schemes_curves_eq_lem_238 K) ((Category.assoc _ _ _).trans hs)
  have st : ∀ P, s ≫ U.ι ≫ matrixMatrixDef (P - P₀) = core_arithmetic_eq_lem_20738 _ (schemes_curves_eq_lem_238 K) P :=
    fun P => by
    rw [reassoc_of% h₀, schemes_curves_eq_lem_1690, schemes_curves_eq_lem_774, add_sub_cancel]
  let R₀ : SchemesCurvesStruct92 B := schemesCurvesDef_162 (schemesCurvesDef_300 t (schemes_curves_eq_lem_238 F) s hs ≫ r)
  let C : (schemeDef_138 A).OpenCover := Scheme.Cover.mkOfCovers (SchemesCurvesStruct92 A) (fun _ => U)
    (fun P => U.ι ≫ matrixMatrixDef (P - P₀)) (fun x => by
      by_contra c
      obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := nonempty_inter_closedPoints
        (Z := (⋃ P, Set.range (U.ι ≫ matrixMatrixDef (P - P₀)))ᶜ) ⟨x, by simpa using c⟩
        (isOpen_iUnion fun P => IsOpenImmersion.isOpen_range _).isClosed_compl.isLocallyClosed
      obtain ⟨P, hP⟩ := schemes_curves_exists_lem_240 (schemes_curves_eq_lem_238 K)
        ((pointOfClosedPoint_comp (pullback.snd _ _ : schemeDef_138 A ⟶ _) z matrix_linear_ne_zero_lem_38).trans
          (scheme_eq_lem_302 artinGaloisDef_782).symm)
      refine matrix_linear_mem_lem_1776 (Set.mem_iUnion.2 ⟨P, s (IsLocalRing.closedPoint artinGaloisDef_782), ?_⟩)
      refine (Scheme.Hom.comp_apply _ _ _).symm.trans ?_
      rw [st, ← hP]
      exact pointOfClosedPoint_apply ..) fun _ => inferInstance
  choose ζ matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 using fun P : SchemesCurvesStruct92 A => show ∃ ζ : Spec (.of ℂ) ⟶ U,
      ζ ≫ U.ι ≫ matrixMatrixDef (P - P₀) = core_arithmetic_eq_lem_20738 e rfl Q ∧ ζ ≫ (r * schemeDef_20 t (φ P - R₀)).left =
        (f Q + f (SchemesCurvesPointsNs2.schemesCurvesDef_528 A e rfl P₀) - SchemesCurvesPointsNs2.schemesCurvesDef_528 B e rfl R₀).schemesCurvesDef by
    obtain ⟨σ, hσ⟩ := core_arithmetic_le_lem_3670 (core_arithmetic_eq_lem_20738 e rfl Q ≫ matrixMatrixDef (P₀ - P)) inferInstance
    refine ⟨schemesCurvesDef_794 (σ : ℂ →+* ℂ) ≫ ξ, by
      rw [Category.assoc, reassoc_of% n1, reassoc_of% hσ, schemes_curves_eq_lem_704 (by
        abel), Category.comp_id], ?_⟩
    rw [schemes_curves_eq_lem_1690] at hσ
    refine (schemes_curves_eq_of_scheme_lem_754 (c := e) (by
      rw [Category.assoc, reassoc_of% n1, reassoc_of% hσ, schemes_curves_eq_lem_1268]) rfl r
      ((Category.assoc _ _ _).trans ((congrArg _ polynomial_rings_not_lem_24).trans (mv σ _ hσ))) _).trans (congrArg _ ?_)
    simp only [map_add, map_sub, hφ]
    abel
  obtain ⟨G, g1, g2⟩ :=
    schemes_curves_eq_of_scheme_lem_60 C (fun P => (r * schemeDef_20 t (φ P - R₀)).left) (p := B.X.hom)
    (q := pullback.snd _ _ ≫ schemesCurvesDef_794 (algebraMap F artinGaloisDef_782)) (fun P => (Over.w _).trans (by
      change (U.ι ≫ _) ≫ _ = (U.ι ≫ matrixMatrixDef _) ≫ _
      rw [Category.assoc, Category.assoc, schemes_curves_eq_lem_1096_assoc])) ζ matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38
  refine ⟨G, g1, fun P q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 => ?_⟩
  obtain rfl : q = s ≫ U.ι ≫ matrixMatrixDef (P - P₀) := (pullback.hom_ext (by rw [witt_subspace_eq_lem_336, schemes_curves_eq_lem_300])
    (by rw [core_arithmetic_exists_lem_182, schemes_curves_eq_lem_1268, scheme_eq_lem_302])).trans (st P).symm
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (s ≫ ·) (g2 P))).symm
  refine Eq.trans ?_ (schemes_curves_eq_of_scheme_lem_754 hs (schemes_curves_eq_lem_238 F) r
    (Q := R₀) rfl _).symm
  rw [schemes_curves_eq_lem_774, add_sub_cancel]
  rfl

end

end ExplicitBounds.AbelianVariety.AbelianHeightsNs338

end

end

section
open ExplicitBounds.WittSubspaceNs492 ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ExplicitBounds.AbelianVariety.AbelianHeightsNs338

variable {K F M M' : artinGaloisDef_1604} {A : SchemesCurvesPointsNs K} {B : SchemesCurvesPointsNs F} {e : artinGaloisDef_782 →+* ℂ} {ε : ℚ →
    artinGaloisDef_782} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : MatrixStruct42 (Fin g) →+ schemesCurvesDef_846 A e}
  {j' : MatrixStruct42 (Fin g') →+ schemesCurvesDef_846 B e} {X : MatrixLinearStruct148 M e ε (Fin g)}
    {Y : MatrixLinearStruct148 M' e ε (Fin g')}
  {π : WittSubspaceStruct296 (Fin g) →+ SchemesCurvesStruct92 A} {π' : WittSubspaceStruct296 (Fin g') →+ SchemesCurvesStruct92 B}

theorem schemes_curves_eq_zero_lem_6 {φ : SchemesCurvesStruct92 A →+ SchemesCurvesStruct92 B}
    (k : SchemesCurvesNs526 φ)
    (z : ∀ P, IsOfFinAddOrder P → φ P = 0) : φ = 0 := by
  have : Algebra.IsAlgebraic ℚ artinGaloisDef_782 := AlgebraicClosure.isAlgebraic ℚ
  let e : artinGaloisDef_782 →+* ℂ := (IsAlgClosed.lift : artinGaloisDef_782 →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨a⟩ := schemes_curves_eq_lem_2508 K A
  obtain ⟨b⟩ := schemes_curves_eq_lem_2508 F B
  obtain ⟨u, hu⟩ := a.exp (e.comp (algebraMap K artinGaloisDef_782))
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := b.exp (e.comp (algebraMap F artinGaloisDef_782))
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := matrix_eq_lem_1340 k a b
  replace matrix_eq_zero_lem_168 := matrix_eq_zero_lem_168 e _ _ rfl rfl u v hu core_arithmetic_eq_lem_15176
  have d := (schemes_curves_eq_lem_3990 _ _ _ _ _ _ core_arithmetic_eq_lem_15176).1
  have l := schemes_curves_eq_zero_of_submodule_lem_2 (schemes_curves_eq_lem_3990 _ _ _ _ _ _ hu).2 (u' := v)
    (inf_principal_eq_bot.1 (discreteTopology_subtype_iff.1 d 0 v.ker.zero_mem))
    (L := (J.map e).mulVecLin) fun x q => by
      obtain ⟨m, m₀, q⟩ := q.exists_nsmul_eq_zero
      obtain ⟨P, hP⟩ :=
        schemes_curves_eq_lem_2704
        (schemes_curves_eq_lem_1518 matrix_eq_lem_1900) rfl m₀.ne' q
      rw [mulVecLin_apply, ← matrix_eq_zero_lem_168, ← hP, schemes_curves_eq_lem_3122, z P, map_zero]
      refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, m₀, inj_prop_lem_244 A e rfl ?_⟩
      rw [map_nsmul, hP, q, map_zero]
  refine AddMonoidHom.ext fun P => inj_prop_lem_244 B e rfl ?_
  obtain ⟨x, hx⟩ := hu.surj (SchemesCurvesPointsNs2.schemesCurvesDef_528 A e rfl P)
  rw [← schemes_curves_eq_lem_3122 k rfl rfl, ← hx, matrix_eq_zero_lem_168, ← mulVecLin_apply, l]
  simp

end ExplicitBounds.AbelianVariety.AbelianHeightsNs338

end

end

end
