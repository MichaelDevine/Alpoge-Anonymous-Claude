import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.CompletePartialOrder

namespace ExplicitBounds.AbelianVariety.Affine

open CategoryTheory AlgebraicGeometry
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {X : Scheme.{0}}

noncomputable abbrev schemesCurvesDef_170 (f : R →+* S) : Spec (.of S) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom f)

theorem schemes_curves_eq_lem_3210 (f : R →+* S) (g : S →+* T) :
    schemesCurvesDef_170 (g.comp f) = schemesCurvesDef_170 g ≫ schemesCurvesDef_170 f := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem schemes_curves_exists_lem_180 {f g : R →+* S} (h : schemesCurvesDef_170 f = schemesCurvesDef_170 g) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem schemes_curves_eq_lem_3038 (h : Spec (.of S) ⟶ Spec (.of R)) : ∃ f : R →+* S, h = schemesCurvesDef_170 f := by
  obtain ⟨f, rfl⟩ := Spec.map_surjective h
  exact ⟨f.hom, rfl⟩

variable (ι : Spec (.of R) ⟶ X) [IsOpenImmersion ι]

theorem schemes_curves_eq_lem_3716 {w w' : R →+* S}
    (h : schemesCurvesDef_170 w ≫ ι = schemesCurvesDef_170 w' ≫ ι) : w = w' :=
  schemes_curves_exists_lem_180 ((cancel_mono ι).1 h)

theorem schemes_curves_eq_lem_3568 (h : Spec (.of S) ⟶ X) (H : Set.range h ⊆ Set.range ι) :
    ∃ w : R →+* S, h = schemesCurvesDef_170 w ≫ ι := by
  obtain ⟨w, hw⟩ := schemes_curves_eq_lem_3038 (IsOpenImmersion.lift ι h H)
  exact ⟨w, by rw [← hw, IsOpenImmersion.lift_fac]⟩

theorem schemes_curves_eq_lem_2188 [IsLocalRing S] (h : Spec (.of S) ⟶ X)
    (H : h (IsLocalRing.closedPoint S) ∈ Set.range ι) : ∃ w : R →+* S, h = schemesCurvesDef_170 w ≫ ι := by
  refine schemes_curves_eq_lem_3568 ι h ?_
  rintro _ ⟨q, rfl⟩
  exact ((IsLocalRing.specializes_closedPoint q).map h.continuous).mem_open
    ι.isOpenEmbedding.isOpen_range H

theorem schemes_curves_eq_of_ideal_prime_lem_8 (h : Spec (.of S) ⟶ X) (f : S)
    (H : ∀ q : PrimeSpectrum S, f ∉ q.asIdeal → h q ∈ Set.range ι) :
    ∃ (g : R → S) (k : R → ℕ), ∀ (Ω : Type) [Field Ω] (z : S →+* Ω), z f ≠ 0 →
      ∃ w : R →+* Ω, schemesCurvesDef_170 z ≫ h = schemesCurvesDef_170 w ≫ ι ∧ ∀ a, w a * z f ^ k a = z (g a) := by
  obtain ⟨ρ, hρ⟩ :=
    schemes_curves_eq_lem_3568 ι (schemesCurvesDef_170 (algebraMap S (Localization.Away f)) ≫ h) (by
    rintro _ ⟨q, rfl⟩
    exact H _ ((PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).le ⟨q, rfl⟩))
  choose k g hg using fun a => IsLocalization.Away.surj f (ρ a)
  refine ⟨g, k, fun Ω _ z hz => ⟨(IsLocalization.Away.lift f hz.isUnit).comp ρ, ?_, fun a => ?_⟩⟩
  · rw [schemes_curves_eq_lem_3210, Category.assoc, ← hρ, ← Category.assoc, ← schemes_curves_eq_lem_3210,
      IsLocalization.Away.lift_comp]
  · simpa using congrArg (IsLocalization.Away.lift f hz.isUnit) (hg a)

theorem ideal_prime_mem_of_surj_lem {μ : S →+* T} (hμ : Function.Surjective μ)
    {V : Set (PrimeSpectrum S)}
    (hV : IsOpen V) (h : ∀ q, PrimeSpectrum.comap μ q ∈ V) :
    ∃ f, μ f = 1 ∧ ∀ q : PrimeSpectrum S, f ∉ q.asIdeal → q ∈ V := by
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 hV.isClosed_compl
  have h1 : I.map μ = ⊤ := by
    by_contra h1
    obtain ⟨q, h2, h3⟩ := Ideal.exists_le_maximal _ h1
    exact (hI.ge (Ideal.map_le_iff_le_comap.1 h3) : PrimeSpectrum.comap μ ⟨q, h2.isPrime⟩ ∈ Vᶜ)
      (h _)
  obtain ⟨f, h2, h3⟩ := (Ideal.mem_map_iff_of_surjective μ hμ).1 ((Ideal.eq_top_iff_one _).1 h1)
  exact ⟨f, h3, fun q hq => by_contra fun h4 => hq (hI.le h4 h2)⟩

theorem ideal_prime_mem_lem_14 {V : Set (PrimeSpectrum S)} (hV : IsOpen V) {q : PrimeSpectrum S}
    (h : q ∈ V) : ∃ f, f ∉ q.asIdeal ∧ ∀ q : PrimeSpectrum S, f ∉ q.asIdeal → q ∈ V := by
  obtain ⟨_, ⟨f, rfl⟩, h1, h2⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open h hV
  exact ⟨f, h1, fun q hq => h2 hq⟩

structure SchemesCurvesStruct256 {M : Type} [CommRing M] (s : X ⟶ Spec (.of M)) where
  R : Type
  [ring : CommRing R]
  [alg : Algebra M R]
  ι : Spec (.of R) ⟶ X
  [core_arithmetic_eq_lem_19028 : IsOpenImmersion ι]
  comp : ι ≫ s = schemesCurvesDef_170 (algebraMap M R)
  n : ℕ
  x : Fin n → R
  gen : Algebra.adjoin M (Set.range x) = ⊤

attribute [instance] SchemesCurvesStruct256.ring SchemesCurvesStruct256.alg SchemesCurvesStruct256.core_arithmetic_eq_lem_19028

theorem SchemesCurvesStruct286 {M : Type} [CommRing M] (s : X ⟶ Spec (.of M)) [IsProper s] :
    ∃ (J : Type) (_ : Finite J) (C : J → SchemesCurvesStruct256 s), ∀ y, ∃ j, y ∈ Set.range (C j).ι := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  have h : ∀ y : X, ∃ C : SchemesCurvesStruct256 s, y ∈ Set.range C.ι := fun y => by
    obtain ⟨R, ι, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
      (U := ⊤) (x := y) trivial
    obtain ⟨a, ha⟩ := schemes_curves_eq_lem_3038 (R := M) (S := R) (ι ≫ s)
    have h1 : LocallyOfFiniteType (schemesCurvesDef_170 a) := ha ▸ inferInstance
    let _ := a.toAlgebra
    have h2 : Algebra.FiniteType M R :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 h1
    obtain ⟨t, ht⟩ := h2.out
    refine ⟨⟨R, ι, ha, t.card, fun i => t.equivFin.symm i, ?_⟩, hy⟩
    rw [← ht]
    congr 1
    ext z
    exact ⟨fun ⟨i, e⟩ => e ▸ (t.equivFin.symm i).2, fun hz => ⟨t.equivFin ⟨z, hz⟩, by simp⟩⟩
  choose C hC using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y => Set.range (C y).ι)
    (fun y => (C y).ι.isOpenEmbedding.isOpen_range) fun y _ => Set.mem_iUnion.2 ⟨y, hC y⟩
  refine ⟨t, inferInstance, fun j => C j, fun y => ?_⟩
  obtain ⟨j, hj, h⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
  exact ⟨⟨j, hj⟩, h⟩

theorem schemes_curves_eq_lem_3236 {M Ω : Type} [CommRing M] [Field Ω] (s : X ⟶ Spec (.of M))
    [IsProper s]
    (O : ValuationSubring Ω) (a : M →+* O) (P : Spec (.of Ω) ⟶ X)
    (h : P ≫ s = schemesCurvesDef_170 (O.subtype.comp a)) :
      ∃ Q : Spec (.of O) ⟶ X, P = schemesCurvesDef_170 O.subtype ≫ Q := by
  have h1 : ValuativeCriterion.Existence s :=
    (UniversallyClosed.eq_valuativeCriterion.le _ _ s (inferInstanceAs (UniversallyClosed s))).1
  obtain ⟨l, h2, -⟩ := (h1 ⟨O, Ω, P, schemesCurvesDef_170 a, ⟨h.trans (schemes_curves_eq_lem_3210 _ _)⟩⟩).exists_lift
  exact ⟨l, h2.symm⟩

end ExplicitBounds.AbelianVariety.Affine

namespace ExplicitBounds.SchemesCurvesGaloisNs

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter
open scoped Polynomial nonZeroDivisors ComplexConjugate

section Galois
variable {Ω : Type} [Field Ω]

def schemesCurvesDef_498 (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

abbrev ArtinGaloisStruct462 := AlgebraicClosure ℚ

abbrev schemesCurvesDef_174 := IntermediateField ℚ ArtinGaloisStruct462

noncomputable abbrev primeDef_36 (k : schemesCurvesDef_174) := schemesCurvesDef_498 (k : Set ArtinGaloisStruct462)

def IsPrimePropPred28 {p : ℕ} [Fact p.Prime] (e : ArtinGaloisStruct462 →+* PadicAlgCl p) (q : ℕ) (g : RingAut ArtinGaloisStruct462) :
    Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

end Galois

structure SchemesCurvesStruct128 (F : Type) [Field F] where
  X : Over (Spec (.of F))
  grp : GrpObj X
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

attribute [instance] SchemesCurvesStruct128.grp SchemesCurvesStruct128.proper SchemesCurvesStruct128.integral

section SchemesCurvesNs112
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

noncomputable abbrev schemesCurvesDef_142 (i : F →+* R) : Spec (.of R) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom i)

noncomputable abbrev schemesCurvesDef_806 (i : F →+* R) : Over (Spec (.of F)) := Over.mk (schemesCurvesDef_142 i)

noncomputable def schemesCurvesDef_374 {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    schemesCurvesDef_806 i' ⟶ schemesCurvesDef_806 i :=
  Over.homMk (schemesCurvesDef_142 ψ) (by
    simp only [Over.mk_hom, schemesCurvesDef_142, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])

end SchemesCurvesNs112

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

instance (A : SchemesCurvesStruct128 F) : IsCommMonObj A.X :=
  isCommMonObj_of_isProper_of_geometricallyIntegral A.X

def SchemesCurvesGaloisNs2 (A : SchemesCurvesStruct128 F) (i : F →+* R) : Type := Additive (schemesCurvesDef_806 i ⟶ A.X)

open MonObj in
noncomputable instance (A : SchemesCurvesStruct128 F) (i : F →+* R) : AddCommGroup (SchemesCurvesGaloisNs2 A i) :=
  inferInstanceAs (AddCommGroup (Additive (schemesCurvesDef_806 i ⟶ A.X)))

def SchemesCurvesGaloisNs2.schemesCurvesDef_356 {A : SchemesCurvesStruct128 F} {i : F →+* R} (P : SchemesCurvesGaloisNs2 A i) :
    schemesCurvesDef_806 i ⟶ A.X := Additive.toMul P

noncomputable def SchemesCurvesGaloisNs2.schemesCurvesDef {A : SchemesCurvesStruct128 F} {i : F →+* R}
    (P : SchemesCurvesGaloisNs2 A i) : Spec (.of R) ⟶ A.X.left :=
  P.schemesCurvesDef_356.left

theorem SchemesCurvesGaloisNs2.ext {A : SchemesCurvesStruct128 F} {i : F →+* R} {P Q : SchemesCurvesGaloisNs2 A i}
    (h : P.schemesCurvesDef = Q.schemesCurvesDef) : P = Q :=
  Over.OverMorphism.ext (f := P.schemesCurvesDef_356) (g := Q.schemesCurvesDef_356) h

noncomputable def SchemesCurvesGaloisNs2.schemesCurvesDef_528 (A : SchemesCurvesStruct128 F) {i : F →+* R} {i' : F →+* R'}
    (ψ : R →+* R')
    (h : ψ.comp i = i') : SchemesCurvesGaloisNs2 A i →+ SchemesCurvesGaloisNs2 A i' where
  toFun P := Additive.ofMul (schemesCurvesDef_374 ψ h ≫ P.schemesCurvesDef_356)
  map_zero' := MonObj.comp_one (schemesCurvesDef_374 ψ h)
  map_add' P Q := MonObj.comp_mul (schemesCurvesDef_374 ψ h) P.schemesCurvesDef_356 Q.schemesCurvesDef_356

noncomputable def schemesCurvesDef_674 (A : SchemesCurvesStruct128 F) : ℕ :=
  ((topologicalKrullDim A.X.left).unbotD 0).toNat

end Points

variable {K : schemesCurvesDef_174}

abbrev SchemesCurvesStruct194 (A : SchemesCurvesStruct128 K) : Type := SchemesCurvesGaloisNs2 A (algebraMap K ArtinGaloisStruct462)

theorem schemes_curves_eq_lem_46 (g : primeDef_36 K) :
    (g.1 : ArtinGaloisStruct462 →+* ArtinGaloisStruct462).comp (algebraMap K ArtinGaloisStruct462) = algebraMap K ArtinGaloisStruct462 :=
  RingHom.ext fun z => g.2 z z.2

noncomputable instance (A : SchemesCurvesStruct128 K) :
    DistribMulAction (primeDef_36 K) (SchemesCurvesStruct194 A) where
  smul g P := SchemesCurvesGaloisNs2.schemesCurvesDef_528 A (g.1 : ArtinGaloisStruct462 →+* ArtinGaloisStruct462) (schemes_curves_eq_lem_46 g) P
  one_smul P := by
    apply SchemesCurvesGaloisNs2.ext
    show schemesCurvesDef_142 (RingHom.id ArtinGaloisStruct462) ≫ P.schemesCurvesDef = _
    simp [schemesCurvesDef_142]
  mul_smul g h P := by
    apply SchemesCurvesGaloisNs2.ext
    show schemesCurvesDef_142 ((g.1 : ArtinGaloisStruct462 →+* ArtinGaloisStruct462).comp (h.1 : ArtinGaloisStruct462 →+* ArtinGaloisStruct462)) ≫ P.schemesCurvesDef =
      schemesCurvesDef_142 (g.1 : ArtinGaloisStruct462 →+* ArtinGaloisStruct462) ≫ schemesCurvesDef_142 (h.1 : ArtinGaloisStruct462 →+* ArtinGaloisStruct462) ≫ P.schemesCurvesDef
    simp [schemesCurvesDef_142]
  smul_zero g := map_zero (SchemesCurvesGaloisNs2.schemesCurvesDef_528 A _ (schemes_curves_eq_lem_46 g))
  smul_add g := map_add (SchemesCurvesGaloisNs2.schemesCurvesDef_528 A _ (schemes_curves_eq_lem_46 g))

abbrev primeSpectrumDef_50 (K : schemesCurvesDef_174) := HeightOneSpectrum (𝓞 K)

structure IsWittSubspaceExistsPred246 (w : primeSpectrumDef_50 K) where
  p : ℕ
  [prime : Fact p.Prime]
  e : ArtinGaloisStruct462 →+* PadicAlgCl p
  above : ∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e ((z : K) : ArtinGaloisStruct462)‖ < 1

attribute [instance] IsWittSubspaceExistsPred246.prime

def IsIdealMemPred10 (w : primeSpectrumDef_50 K) (n : ℤ) : Prop := (n : 𝓞 K) ∈ w.asIdeal

def IsSchemesCurvesExistsPred16 (w : primeSpectrumDef_50 K) (g : primeDef_36 K) : Prop :=
  ∃ E : IsWittSubspaceExistsPred246 w, IsPrimePropPred28 E.e 1 g.1

def IsSchemesCurvesEqZeroPred2 (A : SchemesCurvesStruct128 K) (w : primeSpectrumDef_50 K) (g : primeDef_36 K) : Prop :=
  ∀ (n : ℕ) (P : SchemesCurvesStruct194 A), ¬ IsIdealMemPred10 w n → n • P = 0 → g • P = P

def IsSchemesCurvesPropPred20 (A : SchemesCurvesStruct128 K) (w : primeSpectrumDef_50 K) : Prop :=
  ∀ g, IsSchemesCurvesExistsPred16 w g → IsSchemesCurvesEqZeroPred2 A w g

open Classical in
noncomputable def mvpolyPolyDef_778 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure SchemesCurvesStruct172 {F : schemesCurvesDef_174} {X : SchemesCurvesStruct128 F} {σ : F →+* ℂ} {I : Type}
    [Fintype I] {U : X.X.left.Opens}
    (t : I → Γ(X.X.left, U)) (u : (I → ℂ) →+ SchemesCurvesGaloisNs2 X σ) : Prop where
  surj : Function.Surjective u
  artin_galois_prop_lem_1672 : ∀ (V : X.X.left.Opens) (s : Γ(X.X.left, V)), IsOpen {z | ⊤ ≤ (u z).schemesCurvesDef ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => mvpolyPolyDef_778 (u z).schemesCurvesDef V s) {z | ⊤ ≤ (u z).schemesCurvesDef ⁻¹ᵁ V}
  mem : ⊤ ≤ (u 0).schemesCurvesDef ⁻¹ᵁ U
  deriv : HasFDerivAt (fun z i => mvpolyPolyDef_778 (u z).schemesCurvesDef U (t i)) (ContinuousLinearMap.id ℂ (I →
    ℂ)) 0

end ExplicitBounds.SchemesCurvesGaloisNs
