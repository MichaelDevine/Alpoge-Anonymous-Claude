import Proofs.SchemesCurves.ParshinSchemeExistsPred4

noncomputable section
namespace Arithmetic2.Parshin.SchemeSetting.SchemesCurvesNs762
open CategoryTheory SmoothCurve AlgebraicGeometry Limits
variable {R F K : Type} [CommRing R] [IsDomain R] [Field F] [Field K] [Algebra R F] [IsFractionRing R F] [Algebra F K]
  [Algebra R K] [IsScalarTower R F K]

def SchemesCurvesNs30 (S : Subalgebra R K) (S' : Subalgebra F K) : Prop :=
  S ≤ S'.restrictScalars R ∧ ∀ z ∈ S', ∃ r : R, r ≠ 0 ∧ algebraMap R K r * z ∈ S

def SchemesCurvesNs30.convexMeasureDef_4 {S : Subalgebra R K} {S' : Subalgebra F K} (h : SchemesCurvesNs30 S S') : S →+* S' :=
  S.val.toRingHom.codRestrict S' fun z => h.1 z.2

theorem SchemesCurvesNs30.core_arithmetic_eq_lem_236 {S : Subalgebra R K} {S' : Subalgebra F K} (h : SchemesCurvesNs30 S S') : letI := h.convexMeasureDef_4.toAlgebra
    IsLocalization ((nonZeroDivisors R).map (algebraMap R S)) S' := by
  let := h.convexMeasureDef_4.toAlgebra
  refine (isLocalization_iff _ _).2 ⟨?_, fun z => ?_, fun {a b} e => ⟨1, ?_⟩⟩
  · rintro ⟨_, r, hr, rfl⟩
    have : algebraMap S S' (algebraMap R S r) = algebraMap F S' (algebraMap R F r) :=
      Subtype.ext (IsScalarTower.algebraMap_apply R F K r)
    rw [this]
    exact (IsLocalization.map_units F ⟨r, hr⟩).map _
  · obtain ⟨r, abelianHeightsDef_526, hr⟩ := h.2 z z.2
    exact ⟨(⟨_, hr⟩, ⟨_, r, mem_nonZeroDivisors_of_ne_zero abelianHeightsDef_526, rfl⟩), Subtype.ext (mul_comm _ _)⟩
  · have e' : (a : K) = b := congrArg (fun z : S' => (z : K)) e
    rw [Subtype.ext e']

theorem SchemesCurvesNs30.polynomialRingsDef_2 {S : Subalgebra R K} {S' : Subalgebra F K} (h : SchemesCurvesNs30 S S') :
    IsPullback (spec h.convexMeasureDef_4) (spec (algebraMap F S')) (spec (algebraMap R S)) (spec (algebraMap R F)) := by
  let := h.convexMeasureDef_4.toAlgebra
  have := h.core_arithmetic_eq_lem_236
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isLocalization (algebraMap R S)
    (algebraMap F S') (RingHom.ext fun r => Subtype.ext (IsScalarTower.algebraMap_apply R F K r).symm)
    (nonZeroDivisors R))

theorem schemes_curves_eq_lem_2422 (φ : K) : SchemesCurvesNs30 (Algebra.adjoin R {φ}) (Algebra.adjoin F {φ}) := by
  refine ⟨Algebra.adjoin_le (Algebra.subset_adjoin (R := F)), fun z hz => ?_⟩
  induction hz using Algebra.adjoin_induction with
  | mem y hy => exact ⟨1, one_ne_zero, by simpa using Algebra.subset_adjoin hy⟩
  | algebraMap a =>
    obtain ⟨⟨p, q⟩, h⟩ := IsLocalization.surj (nonZeroDivisors R) a
    refine ⟨q, nonZeroDivisors.ne_zero q.2, ?_⟩
    rw [IsScalarTower.algebraMap_apply R F K, ← map_mul, mul_comm, h, ← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem _ _
  | add y w _ _ hy hw =>
    obtain ⟨r, abelianHeightsDef_526, hr⟩ := hy
    obtain ⟨s, s0, hs⟩ := hw
    refine ⟨r * s, mul_ne_zero abelianHeightsDef_526 s0, ?_⟩
    convert add_mem (mul_mem (Subalgebra.algebraMap_mem _ s) hr) (mul_mem (Subalgebra.algebraMap_mem _ r) hs) using 1
    rw [map_mul]; ring
  | mul y w _ _ hy hw =>
    obtain ⟨r, abelianHeightsDef_526, hr⟩ := hy
    obtain ⟨s, s0, hs⟩ := hw
    refine ⟨r * s, mul_ne_zero abelianHeightsDef_526 s0, ?_⟩
    convert mul_mem hr hs using 1
    rw [map_mul]; ring

theorem SchemesCurvesNs30.int {S : Subalgebra R K} {S' : Subalgebra F K} (h : SchemesCurvesNs30 S S') (z : K) :
    (_root_.IsIntegral S z → _root_.IsIntegral S' z) ∧
      (_root_.IsIntegral S' z → ∃ r : R, r ≠ 0 ∧ _root_.IsIntegral S (algebraMap R K r * z)) := by
  let := h.convexMeasureDef_4.toAlgebra
  have := h.core_arithmetic_eq_lem_236
  have : IsScalarTower S S' K := .of_algebraMap_eq fun _ => rfl
  refine ⟨fun hz => hz.tower_top, fun hz => ?_⟩
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    ((nonZeroDivisors R).map (algebraMap R S)) (Rₘ := S') z hz
  obtain ⟨r, hr, e⟩ := m.2
  refine ⟨r, nonZeroDivisors.ne_zero hr, ?_⟩
  rwa [Submonoid.smul_def, ← e, algebraMap_smul, Algebra.smul_def] at hm

omit [IsDomain R] in
theorem abs_mem_lem (φ z : K) : z ∈ convex_measure_eq_lem_122 R φ ↔ _root_.IsIntegral (Algebra.adjoin R {φ}) z := Iff.rfl

theorem schemes_curves_ne_zero_lem_66 (φ : K) : SchemesCurvesNs30 (convex_measure_eq_lem_122 R φ) (convex_measure_eq_lem_122 F φ) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · rw [Subalgebra.mem_restrictScalars, abs_mem_lem]
    exact ((schemes_curves_eq_lem_2422 φ).int z).1 ((abs_mem_lem φ z).1 hz)
  · simp only [abs_mem_lem] at hz ⊢
    exact ((schemes_curves_eq_lem_2422 φ).int z).2 hz

theorem schemes_curves_prop_lem_1326 (hA : MvpolyPolyIdealStruct) {φ : K} (h0 : φ ≠ 0) :
    SchemesCurvesNs30 (convex_measure_eq_lem_122 R φ ⊔ convex_measure_eq_lem_122 R φ⁻¹) (convex_measure_eq_lem_122 F φ ⊔ convex_measure_eq_lem_122 F φ⁻¹) := by
  refine ⟨sup_le (fun z hz => le_sup_left (a := convex_measure_eq_lem_122 F φ) ((schemes_curves_ne_zero_lem_66 (R := R) φ).1 hz))
    fun z hz => le_sup_right (b := convex_measure_eq_lem_122 F φ⁻¹) ((schemes_curves_ne_zero_lem_66 (R := R) φ⁻¹).1 hz), fun z hz => ?_⟩
  obtain ⟨n, hn⟩ := ((hA F K φ h0).1 z).1 hz
  obtain ⟨r, abelianHeightsDef_526, hr⟩ := (schemes_curves_ne_zero_lem_66 (R := R) φ).2 _ hn
  exact ⟨r, abelianHeightsDef_526, ((hA R K φ h0).1 _).2 ⟨n, by rwa [mul_left_comm]⟩⟩

theorem artin_galois_eq_lem_7100 {X : Scheme.{0}} (t : X ⟶ Spec (.of R)) {φ : K} (a : Spec (.of (convex_measure_eq_lem_122 R φ)) ⟶ X)
    (ha : a ≫ t = spec (algebraMap R _)) : ∃ a' : Spec (.of (convex_measure_eq_lem_122 F φ)) ⟶ pullback t (spec (algebraMap R F)),
      IsPullback a' (spec (schemes_curves_ne_zero_lem_66 φ).convexMeasureDef_4) (pullback.fst _ _) a ∧ a' ≫ pullback.snd _ _ = spec (algebraMap F _) := by
  have h := (schemes_curves_ne_zero_lem_66 (R := R) (F := F) φ).polynomialRingsDef_2
  refine ⟨pullback.lift (spec (schemes_curves_ne_zero_lem_66 φ).convexMeasureDef_4 ≫ a) (spec (algebraMap F _)) (by rw [Category.assoc, ha, h.w]),
    IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback t _).flip, pullback.lift_snd _ _ _⟩
  rw [pullback.lift_snd, ha]
  exact h.flip

omit [IsDomain R] [IsFractionRing R F] in
theorem SchemesCurvesNs30.matrix_linear_mem_lem_14 {S T : Subalgebra R K} {S' T' : Subalgebra F K} (h : SchemesCurvesNs30 S S') (h' : SchemesCurvesNs30 T T') (l : S ≤ T)
    (l' : S' ≤ T') : spec (Subalgebra.inclusion l').toRingHom ≫ spec h.convexMeasureDef_4 =
      spec h'.convexMeasureDef_4 ≫ spec (Subalgebra.inclusion l).toRingHom := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => Subtype.ext rfl))

omit [IsDomain R] in
theorem ArtinGaloisStruct12 {S T : Subalgebra R K} (l : S ≤ T) :
    spec (Subalgebra.inclusion l).toRingHom ≫ spec (algebraMap R S) = spec (algebraMap R T) := by
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => Subtype.ext rfl))

theorem abs_le_lem_6 (hA : MvpolyPolyIdealStruct) {φ : K} (G : CoreArithmeticNs3992 R φ) (h0 : φ ≠ 0) :
    ∃ (G' : CoreArithmeticNs3992 F φ) (i : G'.X ⟶ G.X), IsPullback i G'.t G.t (spec (algebraMap R F)) := by
  obtain ⟨a, ha, ha'⟩ := artin_galois_eq_lem_7100 (F := F) G.t G.a G.abs_le_lem_908
  obtain ⟨b, hb, hb'⟩ := artin_galois_eq_lem_7100 (F := F) G.t G.b G.prop_fld_1838
  have hs := schemes_curves_prop_lem_1326 (R := R) (F := F) hA h0
  have e1 := (schemes_curves_ne_zero_lem_66 φ).matrix_linear_mem_lem_14 hs le_sup_left le_sup_left
  have e2 := (schemes_curves_ne_zero_lem_66 φ⁻¹).matrix_linear_mem_lem_14 hs le_sup_right le_sup_right
  have p1 := IsPullback.of_right (by
    rw [ArtinGaloisStruct12, ArtinGaloisStruct12]; exact hs.polynomialRingsDef_2.flip) e1 (schemes_curves_ne_zero_lem_66 (R := R) (F := F) φ).polynomialRingsDef_2.flip
  have p2 := p1.paste_vert G.meet.flip.flip
  refine ⟨⟨_, pullback.snd G.t (spec (algebraMap R F)), a, b,
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) ha.flip G.val_fld_5124,
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hb.flip G.val_fld_4572, ?_, ha', hb', ?_⟩, _,
    IsPullback.of_hasPullback _ _⟩
  · refine Set.eq_univ_of_forall fun z => ?_
    rcases G.cover.ge (Set.mem_univ (pullback.fst G.t (spec (algebraMap R F)) z)) with ⟨y, hy⟩ | ⟨y, hy⟩
    · obtain ⟨w, hw, -⟩ := Scheme.exists_preimage_of_isPullback ha z y hy.symm
      exact .inl ⟨w, hw⟩
    · obtain ⟨w, hw, -⟩ := Scheme.exists_preimage_of_isPullback hb z y hy.symm
      exact .inr ⟨w, hw⟩
  · rw [← e2, ← ha.w] at p2
    refine IsPullback.of_bot p2 (pullback.hom_ext ?_ ?_) hb
    · rw [Category.assoc, p2.w, Category.assoc, Category.assoc, hb.w]
    · rw [Category.assoc, Category.assoc, ha', hb', ArtinGaloisStruct12, ArtinGaloisStruct12]

end Arithmetic2.Parshin.SchemeSetting.SchemesCurvesNs762
