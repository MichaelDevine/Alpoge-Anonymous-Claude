import Mathlib

namespace ArtinGaloisNs790.SchemesCurvesNs456

open CategoryTheory AlgebraicGeometry
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {X : Scheme.{0}}

noncomputable abbrev coreArithmeticDef_62 (f : R →+* S) : Spec (.of S) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom f)

theorem schemes_curves_eq_lem_3266 (f : R →+* S) (g : S →+* T) : coreArithmeticDef_62 (g.comp f) = coreArithmeticDef_62 g ≫ coreArithmeticDef_62 f := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem schemes_curves_exists_lem_100 {f g : R →+* S} (h : coreArithmeticDef_62 f = coreArithmeticDef_62 g) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem core_arithmetic_eq_lem_21352 (h : Spec (.of S) ⟶ Spec (.of R)) : ∃ f : R →+* S, h = coreArithmeticDef_62 f := by
  obtain ⟨f, rfl⟩ := Spec.map_surjective h
  exact ⟨f.hom, rfl⟩

variable (ι : Spec (.of R) ⟶ X) [IsOpenImmersion ι]

theorem schemes_curves_exists_lem_272 {w w' : R →+* S} (h : coreArithmeticDef_62 w ≫ ι = coreArithmeticDef_62 w' ≫ ι) : w = w' :=
  schemes_curves_exists_lem_100 ((cancel_mono ι).1 h)

theorem core_arithmetic_exists_of_abs_lem (h : Spec (.of S) ⟶ X) (H : Set.range h ⊆ Set.range ι) :
    ∃ w : R →+* S, h = coreArithmeticDef_62 w ≫ ι := by
  obtain ⟨w, hw⟩ := core_arithmetic_eq_lem_21352 (IsOpenImmersion.lift ι h H)
  exact ⟨w, by rw [← hw, IsOpenImmersion.lift_fac]⟩

theorem schemes_curves_eq_lem_3196 [IsLocalRing S] (h : Spec (.of S) ⟶ X)
    (H : h (IsLocalRing.closedPoint S) ∈ Set.range ι) : ∃ w : R →+* S, h = coreArithmeticDef_62 w ≫ ι := by
  refine core_arithmetic_exists_of_abs_lem ι h ?_
  rintro _ ⟨q, rfl⟩
  exact ((IsLocalRing.specializes_closedPoint q).map h.continuous).mem_open
    ι.isOpenEmbedding.isOpen_range H

theorem matrixLinearDef_4 (h : Spec (.of S) ⟶ X) (f : S)
    (H : ∀ q : PrimeSpectrum S, f ∉ q.asIdeal → h q ∈ Set.range ι) :
    ∃ (g : R → S) (k : R → ℕ), ∀ (Ω : Type) [Field Ω] (z : S →+* Ω), z f ≠ 0 →
      ∃ w : R →+* Ω, coreArithmeticDef_62 z ≫ h = coreArithmeticDef_62 w ≫ ι ∧ ∀ a, w a * z f ^ k a = z (g a) := by
  obtain ⟨ρ, hρ⟩ := core_arithmetic_exists_of_abs_lem ι (coreArithmeticDef_62 (algebraMap S (Localization.Away f)) ≫ h) (by
    rintro _ ⟨q, rfl⟩
    exact H _ ((PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).le ⟨q, rfl⟩))
  choose k g hg using fun a => IsLocalization.Away.surj f (ρ a)
  refine ⟨g, k, fun Ω _ z hz => ⟨(IsLocalization.Away.lift f hz.isUnit).comp ρ, ?_, fun a => ?_⟩⟩
  · rw [schemes_curves_eq_lem_3266, Category.assoc, ← hρ, ← Category.assoc, ← schemes_curves_eq_lem_3266, IsLocalization.Away.lift_comp]
  · simpa using congrArg (IsLocalization.Away.lift f hz.isUnit) (hg a)

theorem polynomial_rings_ne_zero_lem_522 {μ : S →+* T} (hμ : Function.Surjective μ) {V : Set (PrimeSpectrum S)}
    (hV : IsOpen V) (h : ∀ q, PrimeSpectrum.comap μ q ∈ V) :
    ∃ f, μ f = 1 ∧ ∀ q : PrimeSpectrum S, f ∉ q.asIdeal → q ∈ V := by
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 hV.isClosed_compl
  have h1 : I.map μ = ⊤ := by
    by_contra h1
    obtain ⟨q, h2, h3⟩ := Ideal.exists_le_maximal _ h1
    exact (hI.ge (Ideal.map_le_iff_le_comap.1 h3) : PrimeSpectrum.comap μ ⟨q, h2.isPrime⟩ ∈ Vᶜ) (h _)
  obtain ⟨f, h2, h3⟩ := (Ideal.mem_map_iff_of_surjective μ hμ).1 ((Ideal.eq_top_iff_one _).1 h1)
  exact ⟨f, h3, fun q hq => by_contra fun h4 => hq (hI.le h4 h2)⟩

theorem ideal_prime_mem_lem_22 {V : Set (PrimeSpectrum S)} (hV : IsOpen V) {q : PrimeSpectrum S}
    (h : q ∈ V) : ∃ f, f ∉ q.asIdeal ∧ ∀ q : PrimeSpectrum S, f ∉ q.asIdeal → q ∈ V := by
  obtain ⟨_, ⟨f, rfl⟩, h1, h2⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open h hV
  exact ⟨f, h1, fun q hq => h2 hq⟩

structure ComplexAnalyticNs64 {M : Type} [CommRing M] (s : X ⟶ Spec (.of M)) where
  R : Type
  [ring : CommRing R]
  [alg : Algebra M R]
  ι : Spec (.of R) ⟶ X
  [core_arithmetic_eq_lem_19028 : IsOpenImmersion ι]
  comp : ι ≫ s = coreArithmeticDef_62 (algebraMap M R)
  n : ℕ
  x : Fin n → R
  gen : Algebra.adjoin M (Set.range x) = ⊤

attribute [instance] ComplexAnalyticNs64.ring ComplexAnalyticNs64.alg ComplexAnalyticNs64.core_arithmetic_eq_lem_19028

theorem schemes_curves_eq_lem_1968 {M : Type} [CommRing M] (s : X ⟶ Spec (.of M)) [IsProper s] :
    ∃ (J : Type) (_ : Finite J) (C : J → ComplexAnalyticNs64 s), ∀ y, ∃ j, y ∈ Set.range (C j).ι := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  have h : ∀ y : X, ∃ C : ComplexAnalyticNs64 s, y ∈ Set.range C.ι := fun y => by
    obtain ⟨R, ι, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
      (U := ⊤) (x := y) trivial
    obtain ⟨a, ha⟩ := core_arithmetic_eq_lem_21352 (R := M) (S := R) (ι ≫ s)
    have h1 : LocallyOfFiniteType (coreArithmeticDef_62 a) := ha ▸ inferInstance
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

theorem convex_measure_prop_lem_20 {M Ω : Type} [CommRing M] [Field Ω] (s : X ⟶ Spec (.of M)) [IsProper s]
    (O : ValuationSubring Ω) (a : M →+* O) (P : Spec (.of Ω) ⟶ X)
    (h : P ≫ s = coreArithmeticDef_62 (O.subtype.comp a)) : ∃ Q : Spec (.of O) ⟶ X, P = coreArithmeticDef_62 O.subtype ≫ Q := by
  have h1 : ValuativeCriterion.Existence s :=
    (UniversallyClosed.eq_valuativeCriterion.le _ _ s (inferInstanceAs (UniversallyClosed s))).1
  obtain ⟨l, h2, -⟩ := (h1 ⟨O, Ω, P, coreArithmeticDef_62 a, ⟨h.trans (schemes_curves_eq_lem_3266 _ _)⟩⟩).exists_lift
  exact ⟨l, h2.symm⟩

end ArtinGaloisNs790.SchemesCurvesNs456
