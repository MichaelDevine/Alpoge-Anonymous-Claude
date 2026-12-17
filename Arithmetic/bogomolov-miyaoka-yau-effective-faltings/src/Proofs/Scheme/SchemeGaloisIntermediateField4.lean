import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.CompletePartialOrder

namespace aux_sym_4781.AuxNs6036.Affine

open CategoryTheory AlgebraicGeometry
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {X : Scheme.{0}}

noncomputable abbrev schemeRingHomDef_7 (f : R →+* S) : Spec (.of S) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom f)

theorem eq_of_ring_hom_lem_353 (f : R →+* S) (g : S →+* T) :
    schemeRingHomDef_7 (g.comp f) = schemeRingHomDef_7 g ≫ schemeRingHomDef_7 f := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem eq_of_ring_hom_lem_250 {f g : R →+* S} (h : schemeRingHomDef_7 f = schemeRingHomDef_7 g) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem ring_hom_eq_of_scheme_lem_8 (h : Spec (.of S) ⟶ Spec (.of R)) : ∃ f : R →+* S, h = schemeRingHomDef_7 f := by
  obtain ⟨f, rfl⟩ := Spec.map_surjective h
  exact ⟨f.hom, rfl⟩

variable (ι : Spec (.of R) ⟶ X) [IsOpenImmersion ι]

theorem eq_of_ring_hom_lem_413 {w w' : R →+* S}
    (h : schemeRingHomDef_7 w ≫ ι = schemeRingHomDef_7 w' ≫ ι) : w = w' :=
  eq_of_ring_hom_lem_250 ((cancel_mono ι).1 h)

theorem ring_hom_eq_of_scheme_lem_10 (h : Spec (.of S) ⟶ X) (H : Set.range h ⊆ Set.range ι) :
    ∃ w : R →+* S, h = schemeRingHomDef_7 w ≫ ι := by
  obtain ⟨w, hw⟩ := ring_hom_eq_of_scheme_lem_8 (IsOpenImmersion.lift ι h H)
  exact ⟨w, by rw [← hw, IsOpenImmersion.lift_fac]⟩

theorem ring_hom_eq_of_scheme_local_ring_lem [IsLocalRing S] (h : Spec (.of S) ⟶ X)
    (H : h (IsLocalRing.closedPoint S) ∈ Set.range ι) : ∃ w : R →+* S, h = schemeRingHomDef_7 w ≫ ι := by
  refine ring_hom_eq_of_scheme_lem_10 ι h ?_
  rintro _ ⟨q, rfl⟩
  exact ((IsLocalRing.specializes_closedPoint q).map h.continuous).mem_open
    ι.isOpenEmbedding.isOpen_range H

theorem ring_hom_ne_zero_of_scheme_lem (h : Spec (.of S) ⟶ X) (f : S)
    (H : ∀ q : PrimeSpectrum S, f ∉ q.asIdeal → h q ∈ Set.range ι) :
    ∃ (g : R → S) (k : R → ℕ), ∀ (Ω : Type) [Field Ω] (z : S →+* Ω), z f ≠ 0 →
      ∃ w : R →+* Ω, schemeRingHomDef_7 z ≫ h = schemeRingHomDef_7 w ≫ ι ∧ ∀ a, w a * z f ^ k a = z (g a) := by
  obtain ⟨ρ, hρ⟩ :=
    ring_hom_eq_of_scheme_lem_10 ι (schemeRingHomDef_7 (algebraMap S (Localization.Away f)) ≫ h) (by
    rintro _ ⟨q, rfl⟩
    exact H _ ((PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).le ⟨q, rfl⟩))
  choose k g hg using fun a => IsLocalization.Away.surj f (ρ a)
  refine ⟨g, k, fun Ω _ z hz => ⟨(IsLocalization.Away.lift f hz.isUnit).comp ρ, ?_, fun a => ?_⟩⟩
  · rw [eq_of_ring_hom_lem_353, Category.assoc, ← hρ, ← Category.assoc, ← eq_of_ring_hom_lem_353,
      IsLocalization.Away.lift_comp]
  · simpa using congrArg (IsLocalization.Away.lift f hz.isUnit) (hg a)

theorem eq_of_ring_hom_comap_lem_5 {μ : S →+* T} (hμ : Function.Surjective μ)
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

theorem aux_mem_lem_1336 {V : Set (PrimeSpectrum S)} (hV : IsOpen V) {q : PrimeSpectrum S}
    (h : q ∈ V) : ∃ f, f ∉ q.asIdeal ∧ ∀ q : PrimeSpectrum S, f ∉ q.asIdeal → q ∈ V := by
  obtain ⟨_, ⟨f, rfl⟩, h1, h2⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open h hV
  exact ⟨f, h1, fun q hq => h2 hq⟩

structure SchemeAlgHomStruct {M : Type} [CommRing M] (s : X ⟶ Spec (.of M)) where
  R : Type
  [ring : CommRing R]
  [alg : Algebra M R]
  ι : Spec (.of R) ⟶ X
  [aux_sym_8220 : IsOpenImmersion ι]
  comp : ι ≫ s = schemeRingHomDef_7 (algebraMap M R)
  n : ℕ
  x : Fin n → R
  gen : Algebra.adjoin M (Set.range x) = ⊤

attribute [instance] SchemeAlgHomStruct.ring SchemeAlgHomStruct.alg SchemeAlgHomStruct.aux_sym_8220

theorem mem_of_scheme_lem_35 {M : Type} [CommRing M] (s : X ⟶ Spec (.of M)) [IsProper s] :
    ∃ (J : Type) (_ : Finite J) (C : J → SchemeAlgHomStruct s), ∀ y, ∃ j, y ∈ Set.range (C j).ι := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  have h : ∀ y : X, ∃ C : SchemeAlgHomStruct s, y ∈ Set.range C.ι := fun y => by
    obtain ⟨R, ι, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
      (U := ⊤) (x := y) trivial
    obtain ⟨a, ha⟩ := ring_hom_eq_of_scheme_lem_8 (R := M) (S := R) (ι ≫ s)
    have h1 : LocallyOfFiniteType (schemeRingHomDef_7 a) := ha ▸ inferInstance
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

theorem scheme_eq_of_ring_hom_lem_11 {M Ω : Type} [CommRing M] [Field Ω] (s : X ⟶ Spec (.of M))
    [IsProper s]
    (O : ValuationSubring Ω) (a : M →+* O) (P : Spec (.of Ω) ⟶ X)
    (h : P ≫ s = schemeRingHomDef_7 (O.subtype.comp a)) :
      ∃ Q : Spec (.of O) ⟶ X, P = schemeRingHomDef_7 O.subtype ≫ Q := by
  have h1 : ValuativeCriterion.Existence s :=
    (UniversallyClosed.eq_valuativeCriterion.le _ _ s (inferInstanceAs (UniversallyClosed s))).1
  obtain ⟨l, h2, -⟩ := (h1 ⟨O, Ω, P, schemeRingHomDef_7 a, ⟨h.trans (eq_of_ring_hom_lem_353 _ _)⟩⟩).exists_lift
  exact ⟨l, h2.symm⟩

end aux_sym_4781.AuxNs6036.Affine

namespace aux_sym_4781.AuxNs326

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter
open scoped Polynomial nonZeroDivisors ComplexConjugate

section Galois
variable {Ω : Type} [Field Ω]

def ringHomSubgroupDef (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

abbrev aux_sym_7787 := AlgebraicClosure ℚ

abbrev intermediateFieldDef_13 := IntermediateField ℚ aux_sym_7787

noncomputable abbrev auxDef_1946 (k : intermediateFieldDef_13) := ringHomSubgroupDef (k : Set aux_sym_7787)

def ringHomPrimeNormDef_6 {p : ℕ} [Fact p.Prime] (e : aux_sym_7787 →+* PadicAlgCl p) (q : ℕ) (g : RingAut aux_sym_7787) :
    Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

end Galois

structure SchemeStruct7 (F : Type) [Field F] where
  X : Over (Spec (.of F))
  grp : GrpObj X
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

attribute [instance] SchemeStruct7.grp SchemeStruct7.proper SchemeStruct7.integral

section AuxNs934
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

noncomputable abbrev schemeRingHomDef_6 (i : F →+* R) : Spec (.of R) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom i)

noncomputable abbrev schemeRingHomDef_29 (i : F →+* R) : Over (Spec (.of F)) := Over.mk (schemeRingHomDef_6 i)

noncomputable def schemeRingHomDef_12 {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    schemeRingHomDef_29 i' ⟶ schemeRingHomDef_29 i :=
  Over.homMk (schemeRingHomDef_6 ψ) (by
    simp only [Over.mk_hom, schemeRingHomDef_6, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])

end AuxNs934

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

instance (A : SchemeStruct7 F) : IsCommMonObj A.X :=
  isCommMonObj_of_isProper_of_geometricallyIntegral A.X

def AuxNs3789 (A : SchemeStruct7 F) (i : F →+* R) : Type := Additive (schemeRingHomDef_29 i ⟶ A.X)

open MonObj in
noncomputable instance (A : SchemeStruct7 F) (i : F →+* R) : AddCommGroup (AuxNs3789 A i) :=
  inferInstanceAs (AddCommGroup (Additive (schemeRingHomDef_29 i ⟶ A.X)))

def AuxNs3789.aux_sym_4280 {A : SchemeStruct7 F} {i : F →+* R} (P : AuxNs3789 A i) :
    schemeRingHomDef_29 i ⟶ A.X := Additive.toMul P

noncomputable def AuxNs3789.schemeRingHomDef {A : SchemeStruct7 F} {i : F →+* R}
    (P : AuxNs3789 A i) : Spec (.of R) ⟶ A.X.left :=
  P.aux_sym_4280.left

theorem AuxNs3789.ext {A : SchemeStruct7 F} {i : F →+* R} {P Q : AuxNs3789 A i}
    (h : P.schemeRingHomDef = Q.schemeRingHomDef) : P = Q :=
  Over.OverMorphism.ext (f := P.aux_sym_4280) (g := Q.aux_sym_4280) h

noncomputable def AuxNs3789.ringHomDef_94 (A : SchemeStruct7 F) {i : F →+* R} {i' : F →+* R'}
    (ψ : R →+* R')
    (h : ψ.comp i = i') : AuxNs3789 A i →+ AuxNs3789 A i' where
  toFun P := Additive.ofMul (schemeRingHomDef_12 ψ h ≫ P.aux_sym_4280)
  map_zero' := MonObj.comp_one (schemeRingHomDef_12 ψ h)
  map_add' P Q := MonObj.comp_mul (schemeRingHomDef_12 ψ h) P.aux_sym_4280 Q.aux_sym_4280

noncomputable def auxDef_10826 (A : SchemeStruct7 F) : ℕ :=
  ((topologicalKrullDim A.X.left).unbotD 0).toNat

end Points

variable {K : intermediateFieldDef_13}

abbrev algHomDef_172 (A : SchemeStruct7 K) : Type := AuxNs3789 A (algebraMap K aux_sym_7787)

theorem ring_hom_alg_hom_eq_lem (g : auxDef_1946 K) :
    (g.1 : aux_sym_7787 →+* aux_sym_7787).comp (algebraMap K aux_sym_7787) = algebraMap K aux_sym_7787 :=
  RingHom.ext fun z => g.2 z z.2

noncomputable instance (A : SchemeStruct7 K) :
    DistribMulAction (auxDef_1946 K) (algHomDef_172 A) where
  smul g P := AuxNs3789.ringHomDef_94 A (g.1 : aux_sym_7787 →+* aux_sym_7787) (ring_hom_alg_hom_eq_lem g) P
  one_smul P := by
    apply AuxNs3789.ext
    show schemeRingHomDef_6 (RingHom.id aux_sym_7787) ≫ P.schemeRingHomDef = _
    simp [schemeRingHomDef_6]
  mul_smul g h P := by
    apply AuxNs3789.ext
    show schemeRingHomDef_6 ((g.1 : aux_sym_7787 →+* aux_sym_7787).comp (h.1 : aux_sym_7787 →+* aux_sym_7787)) ≫ P.schemeRingHomDef =
      schemeRingHomDef_6 (g.1 : aux_sym_7787 →+* aux_sym_7787) ≫ schemeRingHomDef_6 (h.1 : aux_sym_7787 →+* aux_sym_7787) ≫ P.schemeRingHomDef
    simp [schemeRingHomDef_6]
  smul_zero g := map_zero (AuxNs3789.ringHomDef_94 A _ (ring_hom_alg_hom_eq_lem g))
  smul_add g := map_add (AuxNs3789.ringHomDef_94 A _ (ring_hom_alg_hom_eq_lem g))

abbrev auxDef_10727 (K : intermediateFieldDef_13) := HeightOneSpectrum (𝓞 K)

structure aux_decl_879 (w : auxDef_10727 K) where
  p : ℕ
  [prime : Fact p.Prime]
  e : aux_sym_7787 →+* PadicAlgCl p
  above : ∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e ((z : K) : aux_sym_7787)‖ < 1

attribute [instance] aux_decl_879.prime

def auxDef_4115 (w : auxDef_10727 K) (n : ℤ) : Prop := (n : 𝓞 K) ∈ w.asIdeal

def auxDef_1375 (w : auxDef_10727 K) (g : auxDef_1946 K) : Prop :=
  ∃ E : aux_decl_879 w, ringHomPrimeNormDef_6 E.e 1 g.1

def auxDef_8894 (A : SchemeStruct7 K) (w : auxDef_10727 K) (g : auxDef_1946 K) : Prop :=
  ∀ (n : ℕ) (P : algHomDef_172 A), ¬ auxDef_4115 w n → n • P = 0 → g • P = P

def auxDef_2373 (A : SchemeStruct7 K) (w : auxDef_10727 K) : Prop :=
  ∀ g, auxDef_1375 w g → auxDef_8894 A w g

open Classical in
noncomputable def auxDef_7241 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure RingHomComplexDerivStruct2 {F : intermediateFieldDef_13} {X : SchemeStruct7 F} {σ : F →+* ℂ} {I : Type}
    [Fintype I] {U : X.X.left.Opens}
    (t : I → Γ(X.X.left, U)) (u : (I → ℂ) →+ AuxNs3789 X σ) : Prop where
  surj : Function.Surjective u
  aux_sym_5811 : ∀ (V : X.X.left.Opens) (s : Γ(X.X.left, V)), IsOpen {z | ⊤ ≤ (u z).schemeRingHomDef ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => auxDef_7241 (u z).schemeRingHomDef V s) {z | ⊤ ≤ (u z).schemeRingHomDef ⁻¹ᵁ V}
  mem : ⊤ ≤ (u 0).schemeRingHomDef ⁻¹ᵁ U
  deriv : HasFDerivAt (fun z i => auxDef_7241 (u z).schemeRingHomDef U (t i)) (ContinuousLinearMap.id ℂ (I →
    ℂ)) 0

end aux_sym_4781.AuxNs326
