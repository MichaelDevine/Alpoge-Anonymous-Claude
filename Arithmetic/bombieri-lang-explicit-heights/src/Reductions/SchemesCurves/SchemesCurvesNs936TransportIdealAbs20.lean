import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart21
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart8
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SuppSubsetIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart18
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs542
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs656
import Reductions.SchemesCurves.SchemesCurvesNs936CombinationAbsExistsIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936ProdEqAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SplittingIdealIdeal52
import Reductions.SchemesCurves.SchemesCurvesNs936InvariantsSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart14
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme92
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransportPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransport
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPoly18
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart27
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart85
import Reductions.SchemesCurves.SchemesCurvesNs936DisjointSchemeStruct
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

section IsMatrixLinearExistsPred78

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {N : X.IdealSheafData} {μ : ℕ} {E : List X.IdealSheafData}

def SchemesCurvesNs590.idealAbsDef_20 (s : SchemesCurvesNs590 p N μ E) (M : X.IdealSheafData) (m : ℕ) :
    ∀ i : ℕ, (s.IsAbsEqPred4 i).IdealSheafData
  | 0 => M.comap s.isoZero.hom
  | i + 1 =>
      (SchemesCurvesNs590.idealAbsDef_20 s M m i).comap (s.schemesCurvesDef_78 i) * s.mvpoly_poly_tot_deg_ne_zero_lem_28 i ^ (μ - m)

@[simp]
theorem SchemesCurvesNs590.schemes_curves_eq_of_ideal_lem_346 (s : SchemesCurvesNs590 p N μ E) (M : X.IdealSheafData)
    (m : ℕ) : SchemesCurvesNs590.idealAbsDef_20 s M m 0 = M.comap s.isoZero.hom :=
  rfl

@[simp]
theorem SchemesCurvesNs590.schemes_curves_eq_of_ideal_lem_482 (s : SchemesCurvesNs590 p N μ E) (M : X.IdealSheafData)
    (m i : ℕ) :
    SchemesCurvesNs590.idealAbsDef_20 s M m (i + 1) =
      (SchemesCurvesNs590.idealAbsDef_20 s M m i).comap (s.schemesCurvesDef_78 i) * s.mvpoly_poly_tot_deg_ne_zero_lem_28 i ^ (μ - m) :=
  rfl

def SchemesCurvesNs590.idealAbsDef_22 (s : SchemesCurvesNs590 p N μ E) (I : X.IdealSheafData) (m : ℕ) :
    ∀ i : ℕ, (s.IsAbsEqPred4 i).IdealSheafData
  | 0 => I.comap s.isoZero.hom
  | i + 1 =>
      mvpolyPolyDef_18 ((SchemesCurvesNs590.idealAbsDef_22 s I m i).comap (s.schemesCurvesDef_78 i)) (s.mvpoly_poly_tot_deg_ne_zero_lem_28 i) m

@[simp]
theorem SchemesCurvesNs590.schemes_curves_eq_of_ideal_lem_310 (s : SchemesCurvesNs590 p N μ E) (I : X.IdealSheafData)
    (m : ℕ) : SchemesCurvesNs590.idealAbsDef_22 s I m 0 = I.comap s.isoZero.hom :=
  rfl

@[simp]
theorem SchemesCurvesNs590.schemes_curves_eq_of_ideal_lem_324 (s : SchemesCurvesNs590 p N μ E) (I : X.IdealSheafData)
    (m i : ℕ) :
    SchemesCurvesNs590.idealAbsDef_22 s I m (i + 1) =
      mvpolyPolyDef_18 ((SchemesCurvesNs590.idealAbsDef_22 s I m i).comap (s.schemesCurvesDef_78 i)) (s.mvpoly_poly_tot_deg_ne_zero_lem_28 i) m :=
  rfl

end IsMatrixLinearExistsPred78

section Transport

variable {A B : Scheme.{u}}

private theorem supp_eq_of_ideal_scheme_lem_26 {A' B' : Scheme.{u}} (f : A' ⟶ B') (I : B'.IdealSheafData) :
    (↑(I.comap f).support : Set ↥A') = ⇑f.base ⁻¹' (↑I.support : Set ↥B') := by
  rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
  rfl

private theorem ideal_eq_of_scheme_lem_26 {A' B' : Scheme.{u}} (f : A' ⟶ B') :
    (1 : B'.IdealSheafData).comap f = 1 := by
  simp

private theorem supp_subset_of_ideal_scheme_lem {Y : Scheme.{u}} (P Q : Y.IdealSheafData) :
    (↑(P * Q).support : Set ↥Y) ⊆ (↑P.support : Set ↥Y) ∪ (↑Q.support : Set ↥Y) := by
  rw [Scheme.IdealSheafData.support_mul]
  exact Set.Subset.rfl

private theorem supp_subset_of_ideal_scheme_lem_6 {Y : Scheme.{u}} (P : Y.IdealSheafData) (n : ℕ) :
    (↑(P ^ n).support : Set ↥Y) ⊆ (↑P.support : Set ↥Y) := by
  rcases eq_or_ne n 0 with rfl | hn
  · intro x hx
    have h1 : IsIdealPrimeAbsExistsPred4 (P ^ 0) x = ⊤ := by
      rw [schemes_curves_eq_of_ideal_lem_284, pow_zero, ← Ideal.one_eq_top]
    exact absurd h1 ((supp_iff_of_ideal_lem_14 (P ^ 0) x).1 hx)
  · rw [Scheme.IdealSheafData.support_pow]
    exact hn

private theorem supp_subset_of_ideal_scheme_lem_8 {Y : Scheme.{u}} (P Q : Y.IdealSheafData) :
    (↑Q.support : Set ↥Y) ⊆ (↑(P * Q).support : Set ↥Y) := by
  rw [Scheme.IdealSheafData.support_mul]
  exact Set.subset_union_right

private theorem schemes_curves_prop_of_irred_scheme_lem {Y : Scheme.{u}} {C S : Set ↥Y} (h1 : IsIrreducible C)
    (h2 : C ⊆ S) (h3 : ∀ C', IsIrreducible C' → C' ⊆ S → C ⊆ C' → C' ⊆ C) :
    SchemesCurvesNs172 C S := by
  unfold SchemesCurvesNs172
  exact ⟨h1, h2, fun C' hC' h_le_hyp_6648 h_step_hyp_28376 => Set.Subset.antisymm (h3 C' hC' h_step_hyp_28376 h_le_hyp_6648) h_le_hyp_6648⟩

private theorem irred_subset_of_scheme_lem {Y : Scheme.{u}} {C S : Set ↥Y} (h : SchemesCurvesNs172 C S) :
    IsIrreducible C ∧ C ⊆ S ∧ ∀ C', IsIrreducible C' → C' ⊆ S → C ⊆ C' → C' ⊆ C := by
  unfold SchemesCurvesNs172 at h
  exact ⟨h.1, h.2.1, fun C' hC' h_step_hyp_28376 h_le_hyp_6648 => (h.2.2 C' hC' h_le_hyp_6648 h_step_hyp_28376).subset⟩

private theorem schemes_curves_eq_of_ideal_scheme_lem_306 {Y : Scheme.{u}} {U V : Y.Opens} (h : U ≤ V)
    (D : Y.IdealSheafData) : (D.comap V.ι).comap (Y.homOfLE h) = D.comap U.ι := by
  rw [← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]

private theorem ideal_abs_mem_of_scheme_lem_2 {Y : Scheme.{u}} {E : List Y.IdealSheafData}
    {U V : Y.Opens} (h : U ≤ V) :
    ∀ y ∈ Submonoid.closure ((fun D : Y.IdealSheafData => D.comap V.ι) '' {D | D ∈ E}),
      y.comap (Y.homOfLE h) ∈
        Submonoid.closure ((fun D : Y.IdealSheafData => D.comap U.ι) '' {D | D ∈ E}) := by
  intro y hy
  induction hy using Submonoid.closure_induction with
  | mem D hD =>
      obtain ⟨D₀, h_eq_hyp_3386, rfl⟩ := hD
      rw [schemes_curves_eq_of_ideal_scheme_lem_306]
      exact Submonoid.subset_closure ⟨D₀, h_eq_hyp_3386, rfl⟩
  | one =>
      rw [ideal_eq_of_scheme_lem_26]
      exact one_mem _
  | mul a b _ _ iha ihb =>
      rw [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502]
      exact mul_mem iha ihb

private theorem schemes_curves_prop_of_ideal_scheme_lem_526 {Y : Scheme.{u}} {E : List Y.IdealSheafData}
    {D : Y.IdealSheafData} (hD : D ∈ E) : SchemesCurvesTransportNs2 E D := by
  rw [ideal_abs_mem_lem_10]
  intro x
  refine ⟨⊤, trivial, ?_⟩
  exact Submonoid.subset_closure ⟨D, hD, rfl⟩

private theorem schemes_curves_prop_of_ideal_scheme_lem_98 {Y : Scheme.{u}} (E : List Y.IdealSheafData)
    {P Q : Y.IdealSheafData} (hP : SchemesCurvesTransportNs2 E P) (hQ : SchemesCurvesTransportNs2 E Q) :
    SchemesCurvesTransportNs2 E (P * Q) := by
  rw [ideal_abs_mem_lem_10] at hP hQ ⊢
  intro x
  obtain ⟨PolynomialRingsNs994, hx1, h1⟩ := hP x
  obtain ⟨PolynomialRingsNs2000, hx2, h2⟩ := hQ x
  refine ⟨PolynomialRingsNs994 ⊓ PolynomialRingsNs2000, ⟨hx1, hx2⟩, ?_⟩
  have linear_recurrence_eq_lem_486 := ideal_abs_mem_of_scheme_lem_2 (E := E) (inf_le_left : PolynomialRingsNs994 ⊓ PolynomialRingsNs2000 ≤ PolynomialRingsNs994) _ h1
  have linear_recurrence_eq_lem_500 := ideal_abs_mem_of_scheme_lem_2 (E := E) (inf_le_right : PolynomialRingsNs994 ⊓ PolynomialRingsNs2000 ≤ PolynomialRingsNs2000) _ h2
  rw [schemes_curves_eq_of_ideal_scheme_lem_306] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  rw [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502]
  exact mul_mem linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500

private theorem schemes_curves_prop_of_ideal_scheme_lem_478 {Y : Scheme.{u}} (E : List Y.IdealSheafData)
    {P : Y.IdealSheafData} (hP : SchemesCurvesTransportNs2 E P) (n : ℕ) : SchemesCurvesTransportNs2 E (P ^ n) := by
  rw [ideal_abs_mem_lem_10] at hP ⊢
  intro x
  obtain ⟨U, hxU, h⟩ := hP x
  refine ⟨U, hxU, ?_⟩
  rw [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36]
  exact pow_mem h n

private theorem ideal_abs_mem_of_scheme_lem {Y : Scheme.{u}} (L2 : List Y.IdealSheafData) :
    ∀ (L : List Y.IdealSheafData), (∀ D ∈ L, SchemesCurvesTransportNs2 L2 D) → ∀ x : ↥Y,
      ∃ V : Y.Opens, x ∈ V ∧ ∀ D ∈ L, D.comap V.ι ∈
        Submonoid.closure ((fun D' : Y.IdealSheafData => D'.comap V.ι) '' {D' | D' ∈ L2}) := by
  intro L
  induction L with
  | nil =>
      intro _ x
      refine ⟨⊤, trivial, ?_⟩
      intro D hD
      exact absurd hD (by simp)
  | cons CoreArithmeticNs646 L ih =>
      intro core_arithmetic_eq_lem_7230 x
      obtain ⟨PolynomialRingsNs1990, h_step_hyp_11074, hV1⟩ := ih (fun D hD => core_arithmetic_eq_lem_7230 D (by simp [hD])) x
      obtain ⟨MatrixLinearNs1474, h_step_hyp_51504, hV2⟩ :=
        (ideal_abs_mem_lem_10 L2 CoreArithmeticNs646).1 (core_arithmetic_eq_lem_7230 CoreArithmeticNs646 (by simp)) x
      refine ⟨PolynomialRingsNs1990 ⊓ MatrixLinearNs1474, ⟨h_step_hyp_11074, h_step_hyp_51504⟩, ?_⟩
      intro D hD
      rcases List.mem_cons.1 hD with rfl | hD'
      · have hk := ideal_abs_mem_of_scheme_lem_2 (E := L2) (inf_le_right : PolynomialRingsNs1990 ⊓ MatrixLinearNs1474 ≤ MatrixLinearNs1474) _ hV2
        rwa [schemes_curves_eq_of_ideal_scheme_lem_306] at hk
      · have hk := ideal_abs_mem_of_scheme_lem_2 (E := L2) (inf_le_left : PolynomialRingsNs1990 ⊓ MatrixLinearNs1474 ≤ PolynomialRingsNs1990) _ (hV1 D hD')
        rwa [schemes_curves_eq_of_ideal_scheme_lem_306] at hk

private theorem schemes_curves_prop_of_ideal_scheme_lem_208 {Y : Scheme.{u}} {L1 L2 : List Y.IdealSheafData}
    (h : ∀ D ∈ L1, SchemesCurvesTransportNs2 L2 D) {P : Y.IdealSheafData} (hP : SchemesCurvesTransportNs2 L1 P) :
    SchemesCurvesTransportNs2 L2 P := by
  rw [ideal_abs_mem_lem_10] at hP ⊢
  intro x
  obtain ⟨U, hxU, hU⟩ := hP x
  obtain ⟨matrix_linear_eq_zero_lem_172, h_step_hyp_34168, hV0⟩ := ideal_abs_mem_of_scheme_lem L2 L1 h x
  refine ⟨U ⊓ matrix_linear_eq_zero_lem_172, ⟨hxU, h_step_hyp_34168⟩, ?_⟩
  have h1 := ideal_abs_mem_of_scheme_lem_2 (E := L1) (inf_le_left : U ⊓ matrix_linear_eq_zero_lem_172 ≤ U) _ hU
  rw [schemes_curves_eq_of_ideal_scheme_lem_306] at h1
  refine Submonoid.closure_le.2 ?_ h1
  rintro y ⟨D, hD, rfl⟩
  have h2 := ideal_abs_mem_of_scheme_lem_2 (E := L2) (inf_le_right : U ⊓ matrix_linear_eq_zero_lem_172 ≤ matrix_linear_eq_zero_lem_172) _ (hV0 D hD)
  rwa [schemes_curves_eq_of_ideal_scheme_lem_306] at h2

private theorem supp_subset_of_ideal_scheme_lem_44 {Y : Scheme.{u}} (D' A' B' : Y.IdealSheafData)
    (h : ∀ x : ↥Y, ∃ (U : Y.Opens) (ε : ℕ), x ∈ U ∧
      D'.comap U.ι = A'.comap U.ι * B'.comap U.ι ^ ε) :
    (↑D'.support : Set ↥Y) ⊆ (↑A'.support : Set ↥Y) ∪ (↑B'.support : Set ↥Y) := by
  intro x hx
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  obtain ⟨hA, hB⟩ := hcon
  obtain ⟨U, ε, hxU, heq⟩ := h x
  have h_ne_zero_hyp_1368 : idealIdealDef_62 A' x = 0 := (supp_iff_of_ideal_lem_4 A' x).2 hA
  have hB0 : idealIdealDef_62 B' x = 0 := (supp_iff_of_ideal_lem_4 B' x).2 hB
  have h_step_hyp_49166 : idealIdealDef_62 (A'.comap U.ι) (⟨x, hxU⟩ : ↥U) = 0 := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_672 U.ι A' (⟨x, hxU⟩ : ↥U)]
    exact h_ne_zero_hyp_1368
  have h_step_hyp_22250 : idealIdealDef_62 (B'.comap U.ι) (⟨x, hxU⟩ : ↥U) = 0 := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_672 U.ι B' (⟨x, hxU⟩ : ↥U)]
    exact hB0
  have hnA := (supp_iff_of_ideal_lem_4 (A'.comap U.ι) (⟨x, hxU⟩ : ↥U)).1 h_step_hyp_49166
  have hnB := (supp_iff_of_ideal_lem_4 (B'.comap U.ι) (⟨x, hxU⟩ : ↥U)).1 h_step_hyp_22250
  have h_step_hyp_13630 : idealIdealDef_62 (D'.comap U.ι) (⟨x, hxU⟩ : ↥U) = 0 := by
    refine (supp_iff_of_ideal_lem_4 (D'.comap U.ι) (⟨x, hxU⟩ : ↥U)).2 ?_
    rw [heq]
    intro hmem
    rcases supp_subset_of_ideal_scheme_lem (A'.comap U.ι) (B'.comap U.ι ^ ε) hmem with h1 | h2
    · exact hnA h1
    · exact hnB (supp_subset_of_ideal_scheme_lem_6 (B'.comap U.ι) ε h2)
  rw [schemes_curves_eq_of_ideal_scheme_lem_672 U.ι D' (⟨x, hxU⟩ : ↥U)] at h_step_hyp_13630
  exact (supp_iff_of_ideal_lem_4 D' x).1 h_step_hyp_13630 hx

private theorem schemes_curves_prop_of_ideal_scheme_lem_584 {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (D' A' B' : Y.IdealSheafData) (hA : A' ∈ L) (hB : B' ∈ L)
    (h : ∀ x : ↥Y, ∃ (U : Y.Opens) (ε : ℕ), x ∈ U ∧
      D'.comap U.ι = A'.comap U.ι * B'.comap U.ι ^ ε) :
    SchemesCurvesTransportNs2 L D' := by
  rw [ideal_abs_mem_lem_10]
  intro x
  obtain ⟨U, ε, hxU, heq⟩ := h x
  refine ⟨U, hxU, ?_⟩
  have hA2 : A'.comap U.ι ∈
      Submonoid.closure ((fun CoreArithmeticNs646 : Y.IdealSheafData => CoreArithmeticNs646.comap U.ι) '' {CoreArithmeticNs646 | CoreArithmeticNs646 ∈ L}) :=
    Submonoid.subset_closure ⟨A', hA, rfl⟩
  have val_fld_2436 : B'.comap U.ι ∈
      Submonoid.closure ((fun CoreArithmeticNs646 : Y.IdealSheafData => CoreArithmeticNs646.comap U.ι) '' {CoreArithmeticNs646 | CoreArithmeticNs646 ∈ L}) :=
    Submonoid.subset_closure ⟨B', hB, rfl⟩
  rw [heq]
  exact mul_mem hA2 (pow_mem val_fld_2436 ε)

theorem SchemesCurvesTransportNs2.schemeDef_44 (f : A ⟶ B) {E : List B.IdealSheafData} {M : B.IdealSheafData}
    (h : SchemesCurvesTransportNs2 E M) :
    SchemesCurvesTransportNs2 (List.map (fun D : B.IdealSheafData => D.comap f) E) (M.comap f) := by
  rw [ideal_abs_mem_lem_10] at h ⊢
  intro x
  obtain ⟨U, hxU, hmem⟩ := h (f.base x)
  refine ⟨f ⁻¹ᵁ U, hxU, ?_⟩
  have hcomp : f.resLE U (f ⁻¹ᵁ U) le_rfl ≫ U.ι = (f ⁻¹ᵁ U).ι ≫ f :=
    Scheme.Hom.resLE_comp_ι f le_rfl
  have key : ∀ J : B.IdealSheafData,
      (J.comap f).comap (f ⁻¹ᵁ U).ι = (J.comap U.ι).comap (f.resLE U (f ⁻¹ᵁ U) le_rfl) := by
    intro J
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hcomp]
  have main : ∀ y ∈ Submonoid.closure ((fun D : B.IdealSheafData => D.comap U.ι) '' {D | D ∈ E}),
      y.comap (f.resLE U (f ⁻¹ᵁ U) le_rfl) ∈
        Submonoid.closure ((fun D : A.IdealSheafData => D.comap (f ⁻¹ᵁ U).ι) ''
          {D | D ∈ List.map (fun D : B.IdealSheafData => D.comap f) E}) := by
    intro y hy
    induction hy using Submonoid.closure_induction with
    | mem D hD =>
        obtain ⟨D₀, h_eq_hyp_3386, rfl⟩ := hD
        rw [← key D₀]
        exact Submonoid.subset_closure ⟨D₀.comap f, List.mem_map.2 ⟨D₀, h_eq_hyp_3386, rfl⟩, rfl⟩
    | one =>
        rw [ideal_eq_of_scheme_lem_26]
        exact one_mem _
    | mul a b _ _ iha ihb =>
        rw [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502]
        exact mul_mem iha ihb
  rw [key M]
  exact main _ hmem

theorem SchemesCurvesNs874.ideal_eq_lem_4 (e : A ≅ B) {E : List B.IdealSheafData}
    {I M N : B.IdealSheafData} (h : SchemesCurvesNs874 E I M N) :
    SchemesCurvesNs874 (List.map (fun D : B.IdealSheafData => D.comap e.hom) E) (I.comap e.hom)
      (M.comap e.hom) (N.comap e.hom) := by
  have hAB : ∀ x : ↥A, (e.inv).base ((e.hom).base x) = x := by
    intro x
    simp
  have hBA : ∀ y : ↥B, (e.hom).base ((e.inv).base y) = y := by
    intro y
    simp
  have hcont : Continuous (⇑e.hom.base) := (Scheme.homeoOfIso e).continuous
  have hcont' : Continuous (⇑e.inv.base) := (Scheme.homeoOfIso e).symm.continuous
  refine ⟨?_, ?_, h.monomial.schemeDef_44 e.hom, ?_⟩
  · rw [h.eq_mul, Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502]
  · intro x hx
    rw [supp_eq_of_ideal_scheme_lem_26] at hx
    obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.1 (h.val_fld_3816 hx)
    refine Set.mem_iUnion₂.2 ⟨D.comap e.hom, List.mem_map.2 ⟨D, hD, rfl⟩, ?_⟩
    rw [supp_eq_of_ideal_scheme_lem_26]
    exact hxD
  · rintro D hD C h_step_hyp_45642 hCD h_step_hyp_22746 h_det_le_hyp
    obtain ⟨D₀, h_eq_hyp_3386, rfl⟩ := List.mem_map.1 hD
    rw [supp_eq_of_ideal_scheme_lem_26] at hCD
    rw [supp_eq_of_ideal_scheme_lem_26] at h_det_le_hyp
    refine h.val_fld_4900 D₀ h_eq_hyp_3386 (⇑e.hom.base '' C) (h_step_hyp_45642.image _ hcont.continuousOn)
      (Set.image_subset_iff.2 hCD) ?_ (Set.image_subset_iff.2 h_det_le_hyp)
    intro C' h_irred_hyp_46 h_step_hyp_20428 h_le_hyp_6648
    have hsub : ⇑e.inv.base '' C' ⊆ (↑((D₀.comap e.hom)).support : Set ↥A) := by
      rw [supp_eq_of_ideal_scheme_lem_26]
      rintro x ⟨y, hy, rfl⟩
      simp only [Set.mem_preimage, hBA]
      exact h_step_hyp_20428 hy
    have h_subset_hyp_152 : C ⊆ ⇑e.inv.base '' C' := by
      intro x hx
      exact ⟨(e.hom).base x, h_le_hyp_6648 ⟨x, hx, rfl⟩, hAB x⟩
    have hfin := h_step_hyp_22746 (⇑e.inv.base '' C') (h_irred_hyp_46.image _ hcont'.continuousOn) hsub h_subset_hyp_152
    intro y hy
    exact ⟨(e.inv).base y, hfin ⟨y, hy, rfl⟩, hBA y⟩

end Transport

section h_step_hyp_60690

def SchemesCurvesNs932.idealDef_284 (T : SchemesCurvesNs932.{u}) (N : T.scheme.IdealSheafData) (μ : ℕ) :
    SchemesCurvesNs932.{u} :=
  { base := T.base
    instField := T.instField
    scheme := T.scheme
    schemesCurvesDef_52 := T.schemesCurvesDef_52
    ideal := N
    mult := μ
    boundary := T.boundary }

@[simp]
theorem SchemesCurvesNs932.schemes_curves_eq_of_ideal_lem_34 (T : SchemesCurvesNs932.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.idealDef_284 N μ).base = T.base :=
  rfl

@[simp]
theorem SchemesCurvesNs932.schemes_curves_eq_of_ideal_lem_348 (T : SchemesCurvesNs932.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.idealDef_284 N μ).scheme = T.scheme :=
  rfl

@[simp]
theorem SchemesCurvesNs932.schemes_curves_eq_of_ideal_lem_182 (T : SchemesCurvesNs932.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.idealDef_284 N μ).schemesCurvesDef_52 = T.schemesCurvesDef_52 :=
  rfl

@[simp]
theorem SchemesCurvesNs932.schemes_curves_eq_of_ideal_lem_470 (T : SchemesCurvesNs932.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.idealDef_284 N μ).ideal = N :=
  rfl

@[simp]
theorem SchemesCurvesNs932.schemes_curves_eq_of_ideal_lem_130 (T : SchemesCurvesNs932.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.idealDef_284 N μ).mult = μ :=
  rfl

@[simp]
theorem SchemesCurvesNs932.schemes_curves_eq_of_ideal_lem_244 (T : SchemesCurvesNs932.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.idealDef_284 N μ).boundary = T.boundary :=
  rfl

theorem SchemesCurvesNs932.CoreArithmeticModelNs.idealDef_284 {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs)
    {M N : T.scheme.IdealSheafData} (hsplit : SchemesCurvesNs874 T.boundary T.ideal M N)
    {μ : ℕ} (hμ : T.mult ≤ μ) :
    (T.idealDef_284 N μ).CoreArithmeticModelNs :=
  { charZero := hT.charZero
    val_fld_6262 := hT.val_fld_6262
    val_fld_2740 := hsplit.schemes_curves_prop_lem_614 hT.val_fld_2740
    one_le_mult := le_trans hT.one_le_mult hμ
    quasiCompact := hT.quasiCompact
    smooth := hT.smooth
    val_fld_1686 := hT.val_fld_1686 }

end h_step_hyp_60690

section Helpers

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {N : X.IdealSheafData} {μ : ℕ} {E : List X.IdealSheafData}

private theorem schemes_curves_eq_lem_1404 (s : SchemesCurvesNs590 p N μ E) (i : ℕ) :
    s.mvpoly_poly_tot_deg_ne_zero_lem_28 i = idealIdealSchemeDef_24 (s.schemesCurvesDef_78 i) (s.center i) := by
  rw [SchemesCurvesNs590.ideal_eq_lem_180, schemes_curves_eq_of_ideal_scheme_lem_404]

private theorem schemes_curves_prop_lem_574 (s : SchemesCurvesNs590 p N μ E) (i : ℕ)
    (hi : i < s.length) : SchemesCurvesNs714 (s.mvpoly_poly_tot_deg_ne_zero_lem_28 i) := by
  rw [schemes_curves_eq_lem_1404]
  exact schemes_curves_prop_of_ideal_scheme_lem_522 (s.schemes_curves_prop_lem_1402 i hi)

private theorem schemes_curves_subset_of_ideal_scheme_lem_18 {Y : Scheme.{u}} (Mi IsCoreArithmeticExistsPred300 MatrixLinearNs356 : Y.IdealSheafData)
    (h : MatrixLinearNs356 = Mi * IsCoreArithmeticExistsPred300) (m : ℕ) (S : Set ↥Y) (hS : S ⊆ IsIdealAbsIdealIffPred2 IsCoreArithmeticExistsPred300 m) :
    S ⊆ IsIdealAbsIdealIffPred2 MatrixLinearNs356 m := by
  intro x hx
  have h1 : (m : ℕ∞) ≤ idealIdealDef_62 IsCoreArithmeticExistsPred300 x := (schemes_curves_iff_of_ideal_lem_38 _ _ _).1 (hS hx)
  have h2 := schemes_curves_le_of_ideal_lem_152 Mi IsCoreArithmeticExistsPred300 x
  rw [← h] at h2
  exact (schemes_curves_iff_of_ideal_lem_38 _ _ _).2 (le_trans h1 (le_trans le_add_self h2))

private theorem schemes_curves_eq_of_ideal_lem_12 (s : SchemesCurvesNs590 p N μ E) (m : ℕ) (hm : m ≤ μ)
    (i : ℕ) (hi : i < s.length) (MatrixLinearNs356 Mi : (s.IsAbsEqPred4 i).IdealSheafData)
    (h : MatrixLinearNs356 = Mi * s.ideal i) :
    s.mvpoly_poly_tot_deg_ne_zero_lem_28 i ^ m *
        (Mi.comap (s.schemesCurvesDef_78 i) * s.mvpoly_poly_tot_deg_ne_zero_lem_28 i ^ (μ - m) * s.ideal (i + 1))
      = MatrixLinearNs356.comap (s.schemesCurvesDef_78 i) := by
  have coreArithmeticDef_2274 : s.mvpoly_poly_tot_deg_ne_zero_lem_28 i ^ μ * s.ideal (i + 1) = (s.ideal i).comap (s.schemesCurvesDef_78 i) := by
    rw [schemes_curves_eq_lem_1404]
    exact s.prop_fld_1732 i hi
  have hF : s.mvpoly_poly_tot_deg_ne_zero_lem_28 i ^ m * s.mvpoly_poly_tot_deg_ne_zero_lem_28 i ^ (μ - m) = s.mvpoly_poly_tot_deg_ne_zero_lem_28 i ^ μ := by
    rw [← pow_add, Nat.add_sub_cancel' hm]
  calc s.mvpoly_poly_tot_deg_ne_zero_lem_28 i ^ m *
          (Mi.comap (s.schemesCurvesDef_78 i) * s.mvpoly_poly_tot_deg_ne_zero_lem_28 i ^ (μ - m) * s.ideal (i + 1))
      = Mi.comap (s.schemesCurvesDef_78 i) *
          ((s.mvpoly_poly_tot_deg_ne_zero_lem_28 i ^ m * s.mvpoly_poly_tot_deg_ne_zero_lem_28 i ^ (μ - m)) * s.ideal (i + 1)) := by
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = Mi.comap (s.schemesCurvesDef_78 i) * ((s.ideal i).comap (s.schemesCurvesDef_78 i)) := by rw [hF, coreArithmeticDef_2274]
    _ = MatrixLinearNs356.comap (s.schemesCurvesDef_78 i) := by rw [h, Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502]

private theorem schemes_curves_eq_of_ideal_lem_538 (s : SchemesCurvesNs590 p N μ E)
    (I : X.IdealSheafData) (m i : ℕ) :
    SchemesCurvesNs590.idealAbsDef_22 s I m i
      = ((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430).idealAbsDef_8 I m i := by
  induction i with
  | zero =>
      exact (SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_1130 ((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430) I m).symm
  | succ n ih =>
      have h2 := SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_1014 ((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430) I m n
      refine Eq.trans ?_ h2.symm
      exact congrArg
        (fun J : (s.IsAbsEqPred4 n).IdealSheafData =>
          mvpolyPolyDef_18 (J.comap (s.schemesCurvesDef_78 n)) (s.mvpoly_poly_tot_deg_ne_zero_lem_28 n) m) ih

private theorem schemes_curves_eq_of_ideal_scheme_lem_1144 (s : SchemesCurvesNs590 p N μ E)
    (I : X.IdealSheafData) (m i : ℕ) :
    (SchemesCurvesNs590.idealAbsDef_22 s I m i).comap (s.schemesCurvesDef_78 i)
      = (((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430).idealAbsDef_8 I m i).comap
          (((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430).map i) :=
  congrArg (fun J : (s.IsAbsEqPred4 i).IdealSheafData => J.comap (s.schemesCurvesDef_78 i))
    (schemes_curves_eq_of_ideal_lem_538 s I m i)

private theorem schemes_curves_eq_of_ideal_lem_78 (s : SchemesCurvesNs590 p N μ E)
    (I : X.IdealSheafData) (m i : ℕ)
    (h : ∃ AbelianHeightsNs314, s.mvpoly_poly_tot_deg_ne_zero_lem_28 i ^ m * AbelianHeightsNs314
        = (SchemesCurvesNs590.idealAbsDef_22 s I m i).comap (s.schemesCurvesDef_78 i)) :
    s.mvpoly_poly_tot_deg_ne_zero_lem_28 i ^ m * SchemesCurvesNs590.idealAbsDef_22 s I m (i + 1)
      = (SchemesCurvesNs590.idealAbsDef_22 s I m i).comap (s.schemesCurvesDef_78 i) := by
  obtain ⟨AbelianHeightsNs314, h_step_hyp_16512⟩ := h
  have hd := SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_278 ((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430)
    I m i ⟨AbelianHeightsNs314, h_step_hyp_16512.trans (schemes_curves_eq_of_ideal_scheme_lem_1144 s I m i)⟩
  exact (congrArg (fun J : (s.IsAbsEqPred4 (i + 1)).IdealSheafData => s.mvpoly_poly_tot_deg_ne_zero_lem_28 i ^ m * J)
      (schemes_curves_eq_of_ideal_lem_538 s I m (i + 1))).trans
    (hd.trans (schemes_curves_eq_of_ideal_scheme_lem_1144 s I m i).symm)

private theorem schemes_curves_eq_lem_1170 (s : SchemesCurvesNs590 p N μ E) (i : ℕ) (hi : i ≤ s.length) :
    ((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430).idealAbsDef_24 E i = s.boundary i :=
  (SchemesCurvesDataNs.schemes_curves_eq_of_ideal_scheme_lem_738 (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s) i hi).trans
    (SchemesCurvesDataNs.schemes_curves_eq_lem_1526 s i)

private theorem schemes_curves_eq_of_supp_lem_6 (s : SchemesCurvesNs590 p N μ E)
    (h_step_hyp_30152 : ∀ i ≤ s.length, ∀ x : ↥(s.IsAbsEqPred4 i), idealIdealDef_62 (s.ideal i) x ≤ (μ : ℕ∞))
    (i : ℕ) (hi : i < s.length) (x : ↥(s.IsAbsEqPred4 i)) (hx : x ∈ (s.center i).support) :
    idealIdealDef_62 (s.ideal i) x = (μ : ℕ∞) :=
  le_antisymm (h_step_hyp_30152 i (le_of_lt hi) x) ((schemes_curves_iff_of_ideal_lem_38 _ _ _).1 (s.prop_fld_1038 i hi hx))

end Helpers

section h_step_hyp_43970

theorem schemes_curves_lt_of_ideal_lem_16 (hG : SchemesCurvesNs656.{u}) {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs)
    {M N : T.scheme.IdealSheafData} (hsplit : SchemesCurvesNs874 T.boundary T.ideal M N)
    {μ : ℕ} (hμ : T.mult ≤ μ) (s : SchemesCurvesNs590 T.schemesCurvesDef_52 N μ T.boundary)
    (h_step_hyp_30152 : ∀ i ≤ s.length, ∀ x : ↥(s.IsAbsEqPred4 i), idealIdealDef_62 (s.ideal i) x ≤ (μ : ℕ∞))
    (i : ℕ) (hi : i ≤ s.length) :
    SchemesCurvesNs874 (s.boundary i) (SchemesCurvesNs590.idealAbsDef_22 s T.ideal T.mult i)
        (SchemesCurvesNs590.idealAbsDef_20 s M T.mult i) (s.ideal i) ∧
      (i < s.length →
        (∀ x ∈ (s.center i).support, idealIdealDef_62 (s.ideal i) x = (μ : ℕ∞)) ∧
        (↑(s.center i).support : Set ↥(s.IsAbsEqPred4 i)) ⊆
          IsIdealAbsIdealIffPred2 (SchemesCurvesNs590.idealAbsDef_22 s T.ideal T.mult i) T.mult ∧
        ∃ AbelianHeightsNs314 : (s.IsAbsEqPred4 (i + 1)).IdealSheafData,
          s.mvpoly_poly_tot_deg_ne_zero_lem_28 i ^ T.mult * AbelianHeightsNs314 =
            (SchemesCurvesNs590.idealAbsDef_22 s T.ideal T.mult i).comap (s.schemesCurvesDef_78 i)) := by
  have h_step_hyp_27988 : IsIdealSuppSchemeMemPred.{u} := ideal_scheme_eq_lem_54
  have h_le_hyp_10528 : (T.idealDef_284 N μ).CoreArithmeticModelNs := hT.idealDef_284 hsplit hμ
  have h_le_hyp_2246 : ∀ j, j ≤ s.length →
      SchemesCurvesNs874 (s.boundary j) (SchemesCurvesNs590.idealAbsDef_22 s T.ideal T.mult j)
        (SchemesCurvesNs590.idealAbsDef_20 s M T.mult j) (s.ideal j) := by
    intro j
    induction j with
    | zero =>
        intro _
        rw [s.boundary_zero, s.matrix_linear_eq_zero_of_mvpoly_poly_lem_48]
        exact hsplit.ideal_eq_lem_4 s.isoZero
    | succ n ih =>
        intro hn
        have hn' : n < s.length := hn
        have mvpoly_poly_submodule_exists_lem_6 := ih (le_of_lt hn')
        have log_height_le_lem_26 : s.mvpoly_poly_tot_deg_ne_zero_lem_28 n ^ T.mult *
            ((SchemesCurvesNs590.idealAbsDef_20 s M T.mult n).comap (s.schemesCurvesDef_78 n)
              * s.mvpoly_poly_tot_deg_ne_zero_lem_28 n ^ (μ - T.mult) * s.ideal (n + 1))
            = (SchemesCurvesNs590.idealAbsDef_22 s T.ideal T.mult n).comap (s.schemesCurvesDef_78 n) :=
          schemes_curves_eq_of_ideal_lem_12 s T.mult hμ n hn' _ _ mvpoly_poly_submodule_exists_lem_6.eq_mul
        have h_step_hyp_57022 := schemes_curves_eq_of_ideal_lem_78 s T.ideal T.mult n ⟨_, log_height_le_lem_26⟩
        have heq : SchemesCurvesNs590.idealAbsDef_22 s T.ideal T.mult (n + 1)
            = SchemesCurvesNs590.idealAbsDef_20 s M T.mult (n + 1) * s.ideal (n + 1) := by
          refine schemes_curves_eq_of_ideal_scheme_lem_1070 (schemes_curves_prop_lem_574 s n hn')
            T.mult ?_
          rw [h_step_hyp_57022, ← log_height_le_lem_26]
          simp only [SchemesCurvesNs590.schemes_curves_eq_of_ideal_lem_482, mul_comm, mul_left_comm, mul_assoc]
        have h_eq_hyp_5220 := SchemesCurvesNs932.CoreArithmeticModelNs.artinGaloisDef_40 h_step_hyp_27988 h_le_hyp_10528 s n (le_of_lt hn')
        have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth ((s.center n).subschemeι ≫ s.schemesCurvesDef_454 n) := by
          rw [SchemesCurvesNs590.schemes_curves_eq_lem_2644]
          exact s.schemes_curves_subset_lem_8 n hn'
        have h_step_hyp_59650 : SchemesCurvesBaseNs2 (s.schemesCurvesDef_454 n) (s.center n) (s.boundary n) := by
          rw [SchemesCurvesNs590.schemes_curves_eq_lem_2644]
          exact s.schemes_curves_subset_lem n hn'
        have hbl : SchemesCurvesNs742 (s.schemesCurvesDef_78 n) (s.center n) := s.schemes_curves_prop_lem_1402 n hn'
        have h_cont_hyp_52 : s.boundary (n + 1) =
            List.map (idealIdealSchemeDef_4 (s.schemesCurvesDef_78 n) (s.center n)) (s.boundary n) ++
              [idealIdealSchemeDef_24 (s.schemesCurvesDef_78 n) (s.center n)] := s.prop_fld_34 n hn'
        have h_step_hyp_51194 : idealIdealSchemeDef_24 (s.schemesCurvesDef_78 n) (s.center n) ∈ s.boundary (n + 1) := by
          rw [h_cont_hyp_52]
          simp
        have h_mem_hyp_1922 : s.mvpoly_poly_tot_deg_ne_zero_lem_28 n ∈ s.boundary (n + 1) := by
          rw [schemes_curves_eq_lem_1404]
          exact h_step_hyp_51194
        have h_mem_hyp_4038 : ∀ D₀ ∈ s.boundary n,
            idealIdealSchemeDef_4 (s.schemesCurvesDef_78 n) (s.center n) D₀ ∈ s.boundary (n + 1) := by
          intro D₀ h_eq_hyp_3386
          rw [h_cont_hyp_52]
          exact List.mem_append_left _ (List.mem_map.2 ⟨D₀, h_eq_hyp_3386, rfl⟩)
        have hfac : ∀ D₀ ∈ s.boundary n, ∀ x' : ↥(s.IsAbsEqPred4 (n + 1)),
            ∃ (U : (s.IsAbsEqPred4 (n + 1)).Opens) (ε : ℕ), x' ∈ U ∧
              (D₀.comap (s.schemesCurvesDef_78 n)).comap U.ι =
                (idealIdealSchemeDef_4 (s.schemesCurvesDef_78 n) (s.center n) D₀).comap U.ι *
                  (idealIdealSchemeDef_24 (s.schemesCurvesDef_78 n) (s.center n)).comap U.ι ^ ε := by
          intro D₀ h_eq_hyp_3386 x'
          obtain ⟨U, ε, hxU, _, _, h_zmod_eq_hyp_14⟩ :=
            hG.val_fld_4510.val_fld_3872 _ h_eq_hyp_5220 (s.center n) polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_59650 _
              (s.schemesCurvesDef_78 n) hbl D₀ h_eq_hyp_3386 x'
          exact ⟨U, ε, hxU, h_zmod_eq_hyp_14⟩
        have h_mem_hyp_4 : ∀ D₀ ∈ s.boundary n,
            SchemesCurvesTransportNs2 (s.boundary (n + 1)) (D₀.comap (s.schemesCurvesDef_78 n)) := by
          intro D₀ h_eq_hyp_3386
          exact schemes_curves_prop_of_ideal_scheme_lem_584 _ _ _ _ (h_mem_hyp_4038 D₀ h_eq_hyp_3386) h_step_hyp_51194 (hfac D₀ h_eq_hyp_3386)
        have h_step_hyp_25474 : SchemesCurvesTransportNs2 (s.boundary (n + 1))
            ((SchemesCurvesNs590.idealAbsDef_20 s M T.mult n).comap (s.schemesCurvesDef_78 n)) := by
          refine schemes_curves_prop_of_ideal_scheme_lem_208 ?_ (mvpoly_poly_submodule_exists_lem_6.monomial.schemeDef_44 (s.schemesCurvesDef_78 n))
          intro D hD
          obtain ⟨D₀, h_eq_hyp_3386, rfl⟩ := List.mem_map.1 hD
          exact h_mem_hyp_4 D₀ h_eq_hyp_3386
        refine ⟨heq, ?_, ?_, ?_⟩
        · intro x hx
          rw [SchemesCurvesNs590.schemes_curves_eq_of_ideal_lem_482] at hx
          rcases supp_subset_of_ideal_scheme_lem _ _ hx with hx1 | hx2
          · rw [supp_eq_of_ideal_scheme_lem_26] at hx1
            obtain ⟨D₀, h_eq_hyp_3386, hxD⟩ := Set.mem_iUnion₂.1 (mvpoly_poly_submodule_exists_lem_6.val_fld_3816 hx1)
            have hx' : x ∈ (↑((D₀.comap (s.schemesCurvesDef_78 n))).support : Set ↥(s.IsAbsEqPred4 (n + 1))) := by
              rw [supp_eq_of_ideal_scheme_lem_26]
              exact hxD
            rcases supp_subset_of_ideal_scheme_lem_44 _ _ _ (hfac D₀ h_eq_hyp_3386) hx' with h1 | h2
            · exact Set.mem_iUnion₂.2 ⟨_, h_mem_hyp_4038 D₀ h_eq_hyp_3386, h1⟩
            · exact Set.mem_iUnion₂.2 ⟨_, h_step_hyp_51194, h2⟩
          · exact Set.mem_iUnion₂.2 ⟨_, h_mem_hyp_1922, supp_subset_of_ideal_scheme_lem_6 _ _ hx2⟩
        · rw [SchemesCurvesNs590.schemes_curves_eq_of_ideal_lem_482]
          exact schemes_curves_prop_of_ideal_scheme_lem_98 _ h_step_hyp_25474 (schemes_curves_prop_of_ideal_scheme_lem_478 _ (schemes_curves_prop_of_ideal_scheme_lem_526 h_mem_hyp_1922) _)
        · intro D hD C h_step_hyp_45642 hCD h_step_hyp_22746 h_subset_hyp_152
          rw [h_cont_hyp_52] at hD
          rcases List.mem_append.1 hD with hD' | hD'
          · obtain ⟨D₀, h_eq_hyp_3386, rfl⟩ := List.mem_map.1 hD'
            obtain ⟨η', C0, h_step_hyp_50554, _, h_step_hyp_20476, _, h_step_hyp_16788⟩ :=
              hG.val_fld_1358 _ h_eq_hyp_5220 (s.center n) polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_59650 _ (s.schemesCurvesDef_78 n) hbl
                D₀ h_eq_hyp_3386 C (schemes_curves_prop_of_irred_scheme_lem h_step_hyp_45642 hCD h_step_hyp_22746)
            obtain ⟨hc1, norm_le_lem_26, hc3⟩ := irred_subset_of_scheme_lem h_step_hyp_20476
            have h_mem_hyp_2474 : η' ∈ C := by
              rw [h_step_hyp_50554]
              exact subset_closure (Set.mem_singleton η')
            have h2 : η' ∈
                (↑((s.ideal n).comap (s.schemesCurvesDef_78 n)).support : Set ↥(s.IsAbsEqPred4 (n + 1))) := by
              rw [← s.prop_fld_1732 n hn']
              exact supp_subset_of_ideal_scheme_lem_8 _ _ (h_subset_hyp_152 h_mem_hyp_2474)
            rw [supp_eq_of_ideal_scheme_lem_26] at h2
            have h_subset_hyp_126 : C0 ⊆ (↑(s.ideal n).support : Set ↥(s.IsAbsEqPred4 n)) := by
              rw [h_step_hyp_16788]
              exact closure_minimal (Set.singleton_subset_iff.2 h2) (s.ideal n).support.2
            exact mvpoly_poly_submodule_exists_lem_6.val_fld_4900 D₀ h_eq_hyp_3386 C0 hc1 norm_le_lem_26 hc3 h_subset_hyp_126
          · rw [List.mem_singleton] at hD'
            subst hD'
            exact hG.prop_fld_780 _ h_eq_hyp_5220 (s.center n) polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_59650 _
              (s.schemesCurvesDef_78 n) hbl (s.ideal n) μ (schemes_curves_eq_of_supp_lem_6 s h_step_hyp_30152 n hn')
              (s.ideal (n + 1)) (s.prop_fld_1732 n hn') C (schemes_curves_prop_of_irred_scheme_lem h_step_hyp_45642 hCD h_step_hyp_22746) h_subset_hyp_152
  refine ⟨h_le_hyp_2246 i hi, ?_⟩
  intro hilt
  refine ⟨fun x hx => schemes_curves_eq_of_supp_lem_6 s h_step_hyp_30152 i hilt x hx, ?_, ?_⟩
  · refine schemes_curves_subset_of_ideal_scheme_lem_18 _ _ _ (h_le_hyp_2246 i hi).eq_mul T.mult _ ?_
    intro x hx
    exact schemes_curves_subset_of_ideal_lem (s.ideal i) hμ (s.prop_fld_1038 i hilt hx)
  · exact ⟨_, schemes_curves_eq_of_ideal_lem_12 s T.mult hμ i hilt _ _ (h_le_hyp_2246 i hi).eq_mul⟩

theorem schemes_curves_prop_of_ideal_lem_166 (hG : SchemesCurvesNs656.{u}) {T : SchemesCurvesNs932.{u}}
    (hT : T.CoreArithmeticModelNs) {M N : T.scheme.IdealSheafData}
    (hsplit : SchemesCurvesNs874 T.boundary T.ideal M N)
    {μ : ℕ} (hμ : T.mult ≤ μ) (s : SchemesCurvesNs590 T.schemesCurvesDef_52 N μ T.boundary)
    (h_step_hyp_30152 : ∀ i ≤ s.length, ∀ x : ↥(s.IsAbsEqPred4 i), idealIdealDef_62 (s.ideal i) x ≤ (μ : ℕ∞)) :
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.SchemesCurvesNs808 T.schemesCurvesDef_52 T.ideal T.mult
      T.boundary := by
  have ideal_mem_lem_130 := (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).schemes_curves_prop_of_ideal_scheme_lem_512
  refine ⟨?_, ?_, ideal_mem_lem_130.schemes_curves_subset_lem_8, ideal_mem_lem_130.schemes_curves_subset_lem⟩
  · intro i hi
    have hi' : i < s.length := hi
    obtain ⟨AbelianHeightsNs314, h_step_hyp_16512⟩ := ((schemes_curves_lt_of_ideal_lem_16 hG hT hsplit hμ s h_step_hyp_30152 i (le_of_lt hi')).2 hi').2.2
    exact ⟨AbelianHeightsNs314, h_step_hyp_16512.trans (schemes_curves_eq_of_ideal_scheme_lem_1144 s T.ideal T.mult i)⟩
  · intro i hi
    have hi' : i < s.length := hi
    have hsub := ((schemes_curves_lt_of_ideal_lem_16 hG hT hsplit hμ s h_step_hyp_30152 i (le_of_lt hi')).2 hi').2.1
    intro x hx
    have h1 : (T.mult : ℕ∞) ≤ idealIdealDef_62 (SchemesCurvesNs590.idealAbsDef_22 s T.ideal T.mult i) x :=
      (schemes_curves_iff_of_ideal_lem_38 _ _ _).1 (hsub hx)
    have he : idealIdealDef_62 (SchemesCurvesNs590.idealAbsDef_22 s T.ideal T.mult i) x
        = idealIdealDef_62 (((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430).idealAbsDef_8 T.ideal T.mult i) x :=
      congrArg (fun J : (s.IsAbsEqPred4 i).IdealSheafData => idealIdealDef_62 J x)
        (schemes_curves_eq_of_ideal_lem_538 s T.ideal T.mult i)
    exact (schemes_curves_iff_of_ideal_lem_38 _ _ _).2 (he ▸ h1)

theorem schemes_curves_prop_of_ideal_lem_42 (hG : SchemesCurvesNs656.{u}) {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs)
    {M N : T.scheme.IdealSheafData} (hsplit : SchemesCurvesNs874 T.boundary T.ideal M N)
    {μ : ℕ} (hμ : T.mult ≤ μ) (s : SchemesCurvesNs590 T.schemesCurvesDef_52 N μ T.boundary)
    (h_step_hyp_30152 : ∀ i ≤ s.length, ∀ x : ↥(s.IsAbsEqPred4 i), idealIdealDef_62 (s.ideal i) x ≤ (μ : ℕ∞))
    (h_eq_hyp_6184 : ∀ i < s.length,
      SchemesCurvesNs130 (s.IsAbsEqPred4 i) (s.schemesCurvesDef_454 i) (s.ideal i) μ (s.IsSuppIffPred i) (s.center i))
    (i : ℕ) (hi : i < s.length) :
    SchemesCurvesNs542 (s.IsAbsEqPred4 i) (s.schemesCurvesDef_454 i) (SchemesCurvesNs590.idealAbsDef_22 s T.ideal T.mult i) T.mult
      (s.IsSuppIffPred i) (s.center i) := by
  have mvpoly_poly_submodule_exists_lem_6 := (schemes_curves_lt_of_ideal_lem_16 hG hT hsplit hμ s h_step_hyp_30152 i (le_of_lt hi)).1
  have h_step_hyp_29552 : (↑(SchemesCurvesNs590.idealAbsDef_20 s M T.mult i).support : Set ↥(s.IsAbsEqPred4 i)) ⊆
      s.IsSuppIffPred i := by
    intro x hx
    obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.1 (mvpoly_poly_submodule_exists_lem_6.val_fld_3816 hx)
    exact (SchemesCurvesNs590.supp_iff_lem_58 s i x).2 ⟨D, hD, hxD⟩
  exact SchemesCurvesNs542.val_fld_1954 (SchemesCurvesNs590.idealAbsDef_20 s M T.mult i) (s.ideal i) μ mvpoly_poly_submodule_exists_lem_6.eq_mul
    h_step_hyp_29552 hμ (s.prop_fld_1038 i hi) (h_eq_hyp_6184 i hi)

theorem schemes_curves_prop_of_ideal_lem_116 (hG : SchemesCurvesNs656.{u})
    {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs) {M N : T.scheme.IdealSheafData}
    (hsplit : SchemesCurvesNs874 T.boundary T.ideal M N)
    {μ : ℕ} (hμ : T.mult ≤ μ) (s : SchemesCurvesNs590 T.schemesCurvesDef_52 N μ T.boundary)
    (h_step_hyp_30152 : ∀ i ≤ s.length, ∀ x : ↥(s.IsAbsEqPred4 i), idealIdealDef_62 (s.ideal i) x ≤ (μ : ℕ∞))
    (hTop : (T.subst (s.IsAbsEqPred4 s.length) (s.schemesCurvesDef_454 s.length)
      (SchemesCurvesNs590.idealAbsDef_22 s T.ideal T.mult s.length) (s.boundary s.length)).CoreArithmeticModelNs) :
    IsIdealIdealExistsPred6 (s.boundary s.length)
        (SchemesCurvesNs590.idealAbsDef_22 s T.ideal T.mult s.length) = s.ideal s.length ∧
      idealIdealDef_36 (s.boundary s.length)
        (SchemesCurvesNs590.idealAbsDef_22 s T.ideal T.mult s.length) =
          SchemesCurvesNs590.idealAbsDef_20 s M T.mult s.length := by
  have h_step_hyp_47738 := (schemes_curves_lt_of_ideal_lem_16 hG hT hsplit hμ s h_step_hyp_30152 s.length le_rfl).1
  exact ⟨hG.schemes_curves_eq_of_ideal_scheme_lem_978 _ hTop _ _ h_step_hyp_47738, hG.schemes_curves_eq_of_ideal_lem_428 _ hTop _ _ h_step_hyp_47738⟩

theorem schemes_curves_lt_of_ideal_scheme_lem_10 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {N : X.IdealSheafData} {μ : ℕ}
    {E : List X.IdealSheafData} (s : SchemesCurvesNs590 p N μ E)
    (h_step_hyp_30152 : ∀ i ≤ s.length, ∀ x : ↥(s.IsAbsEqPred4 i), idealIdealDef_62 (s.ideal i) x ≤ (μ : ℕ∞))
    (hempty : IsIdealAbsIdealIffPred2 (s.ideal s.length) μ = ∅) (hμ : 1 ≤ μ) :
    IsIdealAbsIdealExistsPred4 (s.ideal s.length) < μ :=
  schemes_curves_lt_of_ideal_lem_6 (s.ideal s.length) (h_step_hyp_30152 s.length le_rfl) hμ hempty

end h_step_hyp_43970

section h_step_hyp_27624

private theorem schemes_curves_le_lem_50 {a : ℕ∞} {m s : ℕ}
    (h : (m : ℕ∞) ≤ a + (s : ℕ∞)) : ((m - s : ℕ) : ℕ∞) ≤ a := by
  rcases eq_or_ne a ⊤ with rfl | coeff_ne_zero_of_val_lem
  · exact le_top
  · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp coeff_ne_zero_of_val_lem
    have h' : m ≤ n + s := by exact_mod_cast h
    have h'' : m - s ≤ n := by omega
    exact_mod_cast h''

theorem schemes_curves_prop_of_ideal_supp_lem_6 (h_step_hyp_24558 : SchemesCurvesNs656.{u}) (T : SchemesCurvesNs932.{u})
    (hT : T.CoreArithmeticModelNs) (Z : T.scheme.IdealSheafData)
    (h_step_hyp_13756 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.schemesCurvesDef_52))
    (h_step_hyp_59650 : SchemesCurvesBaseNs2 T.schemesCurvesDef_52 Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : SchemesCurvesNs742 π Z)
    (AbelianHeightsNs314 Mon MatrixLinearNs2008 : T.scheme.IdealSheafData) (m supp_coeff_tot_deg_le_lem_6 : ℕ)
    (hsplit : SchemesCurvesNs874 T.boundary AbelianHeightsNs314 Mon MatrixLinearNs2008)
    (h_disjoint_hyp_40 : (↑Z.support : Set ↥T.scheme) ⊆ IsIdealAbsIdealIffPred2 AbelianHeightsNs314 m)
    (h_supp_mem_hyp_20 : ∀ x ∈ Z.support, idealIdealDef_62 MatrixLinearNs2008 x = (supp_coeff_tot_deg_le_lem_6 : ℕ∞))
    (B' : X'.IdealSheafData) (h_step_hyp_44600 : idealIdealSchemeDef_24 π Z ^ m * B' = AbelianHeightsNs314.comap π)
    (A' : X'.IdealSheafData) (h_step_hyp_1042 : idealIdealSchemeDef_24 π Z ^ supp_coeff_tot_deg_le_lem_6 * A' = MatrixLinearNs2008.comap π) :
    ∃ C : X'.IdealSheafData,
      idealIdealSchemeDef_24 π Z ^ m * C = Mon.comap π * idealIdealSchemeDef_24 π Z ^ supp_coeff_tot_deg_le_lem_6 := by
  rcases Nat.lt_or_ge supp_coeff_tot_deg_le_lem_6 m with hms | hms
  · have := hT.charZero
    have := hT.smooth
    have : AlgebraicGeometry.IsNoetherian T.scheme := hT.schemes_curves_eq_lem_40
    have : AlgebraicGeometry.IsNoetherian X' := schemes_curves_prop_of_ideal_scheme_lem_56 hbl
    have hsub : (↑Z.support : Set ↥T.scheme) ⊆ IsIdealAbsIdealIffPred2 Mon (m - supp_coeff_tot_deg_le_lem_6) := by
      intro x hx
      refine (schemes_curves_iff_of_ideal_lem_38 Mon (m - supp_coeff_tot_deg_le_lem_6) x).2 ?_
      have h1 : (m : ℕ∞) ≤ idealIdealDef_62 AbelianHeightsNs314 x := (schemes_curves_iff_of_ideal_lem_38 AbelianHeightsNs314 m x).1 (h_disjoint_hyp_40 hx)
      rw [hsplit.schemes_curves_eq_of_ideal_scheme_lem_16 T.schemesCurvesDef_52 x, h_supp_mem_hyp_20 x hx] at h1
      exact schemes_curves_le_lem_50 h1
    have hle : Mon ≤ Z ^ (m - supp_coeff_tot_deg_le_lem_6) :=
      schemes_curves_le_of_ideal_supp_lem_8 T.schemesCurvesDef_52 Z Mon T.boundary h_step_hyp_59650 (m - supp_coeff_tot_deg_le_lem_6) hsub
    obtain ⟨C, hC, -⟩ := ideal_eq_lem_192 π Z Mon (m - supp_coeff_tot_deg_le_lem_6) hbl hle
    refine ⟨C, ?_⟩
    have h_step_hyp_53646 : m - supp_coeff_tot_deg_le_lem_6 + supp_coeff_tot_deg_le_lem_6 = m := Nat.sub_add_cancel hms.le
    calc idealIdealSchemeDef_24 π Z ^ m * C
        = idealIdealSchemeDef_24 π Z ^ (m - supp_coeff_tot_deg_le_lem_6) * idealIdealSchemeDef_24 π Z ^ supp_coeff_tot_deg_le_lem_6 * C := by
          rw [← pow_add, h_step_hyp_53646]
      _ = idealIdealSchemeDef_24 π Z ^ (m - supp_coeff_tot_deg_le_lem_6) * C * idealIdealSchemeDef_24 π Z ^ supp_coeff_tot_deg_le_lem_6 := by
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ = Mon.comap π * idealIdealSchemeDef_24 π Z ^ supp_coeff_tot_deg_le_lem_6 := by rw [hC]
  · refine ⟨Mon.comap π * idealIdealSchemeDef_24 π Z ^ (supp_coeff_tot_deg_le_lem_6 - m), ?_⟩
    have deriv_coeff_nat_deg_le_lem_6 : idealIdealSchemeDef_24 π Z ^ m * idealIdealSchemeDef_24 π Z ^ (supp_coeff_tot_deg_le_lem_6 - m)
        = idealIdealSchemeDef_24 π Z ^ supp_coeff_tot_deg_le_lem_6 := by
      rw [← pow_add, Nat.add_sub_cancel' hms]
    calc idealIdealSchemeDef_24 π Z ^ m * (Mon.comap π * idealIdealSchemeDef_24 π Z ^ (supp_coeff_tot_deg_le_lem_6 - m))
        = Mon.comap π * (idealIdealSchemeDef_24 π Z ^ m * idealIdealSchemeDef_24 π Z ^ (supp_coeff_tot_deg_le_lem_6 - m)) := by
          simp only [mul_assoc, mul_comm]
      _ = Mon.comap π * idealIdealSchemeDef_24 π Z ^ supp_coeff_tot_deg_le_lem_6 := by rw [deriv_coeff_nat_deg_le_lem_6]

private theorem schemes_curves_iff_of_scheme_lem_12 {Y : Scheme.{u}} (S : TopologicalSpace.Closeds ↥Y)
    (x : ↥Y) : x ∈ S.compl ↔ x ∉ S := Iff.rfl

private theorem schemes_curves_eq_of_ideal_supp_lem_30 {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (U : Y.Opens) (h : ∀ x : ↥Y, x ∈ U → x ∉ (↑I.support : Set ↥Y)) : I.comap U.ι = 1 := by
  rw [Scheme.IdealSheafData.one_eq_top]
  exact schemes_curves_eq_of_ideal_supp_lem_40 U.ι I (fun y => h y.1 y.2)

private theorem schemes_curves_eq_of_ideal_scheme_lem_882 {Y : Scheme.{u}} (U : Y.Opens) (I : Y.IdealSheafData)
    (x : ↥Y) (hx : x ∈ U) : idealIdealDef_62 (I.comap U.ι) ⟨x, hx⟩ = idealIdealDef_62 I x := by
  have h := schemes_curves_eq_of_ideal_scheme_lem_672 U.ι I ⟨x, hx⟩
  simpa using h

private theorem ideal_eq_of_scheme_lem_44 {A B : Scheme.{u}} (f : A ⟶ B) :
    ∀ L : List B.IdealSheafData,
      (L.prod).comap f = (L.map (fun D : B.IdealSheafData => D.comap f)).prod := by
  intro L
  induction L with
  | nil =>
      rw [List.prod_nil, List.map_nil, List.prod_nil]
      exact ideal_eq_of_scheme_lem_26 f
  | cons D L ih =>
      rw [List.prod_cons, Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502, ih, List.map_cons, List.prod_cons]

private theorem ideal_mem_of_abs_lem {A B : Scheme.{u}} (f : A ⟶ B)
    (E : List B.IdealSheafData) {y : A.IdealSheafData}
    (hy : y ∈ Submonoid.closure ((fun D : B.IdealSheafData => D.comap f) '' {D | D ∈ E})) :
    ∃ L : List B.IdealSheafData, (∀ D ∈ L, D ∈ E) ∧
      y = (L.map (fun D : B.IdealSheafData => D.comap f)).prod := by
  induction hy using Submonoid.closure_induction with
  | mem a ha =>
      obtain ⟨D, hD, rfl⟩ := ha
      refine ⟨[D], ?_, ?_⟩
      · intro D' hD'
        rw [List.mem_singleton.1 hD']
        exact hD
      · simp
  | one => exact ⟨[], by simp, by simp⟩
  | mul a b _ _ iha ihb =>
      obtain ⟨L1, h1, e1⟩ := iha
      obtain ⟨L2, h2, e2⟩ := ihb
      refine ⟨L1 ++ L2, ?_, ?_⟩
      · intro D hD
        rcases List.mem_append.1 hD with h | h
        · exact h1 D h
        · exact h2 D h
      · rw [e1, e2, List.map_append, List.prod_append]

private theorem irred_prop_lem_34 {α : Type u} [TopologicalSpace α] {S O : Set α}
    (hS : IsIrreducible S) (hO : IsOpen O) (coeff_ne_zero_of_val_lem : (S ∩ O).Nonempty) :
    IsIrreducible (S ∩ O) := by
  refine ⟨coeff_ne_zero_of_val_lem, ?_⟩
  intro u v hu core_arithmetic_eq_lem_15176 artin_galois_eq_lem_9628 artin_galois_eq_lem_4258
  obtain ⟨a, ha, hau⟩ := artin_galois_eq_lem_9628
  obtain ⟨b, hb, hbv⟩ := artin_galois_eq_lem_4258
  obtain ⟨c, h_mem_hyp_1054, hc⟩ :=
    hS.2 (u ∩ O) (v ∩ O) (hu.inter hO) (core_arithmetic_eq_lem_15176.inter hO) ⟨a, ha.1, hau, ha.2⟩ ⟨b, hb.1, hbv, hb.2⟩
  exact ⟨c, ⟨h_mem_hyp_1054, hc.1.2⟩, hc.1.1, hc.2.1⟩

private theorem schemes_curves_eq_of_irred_scheme_lem_4 (X : Scheme.{u}) {S : Set ↥X}
    (hS : IsIrreducible S) : ∃ η : ↥X, closure ({η} : Set ↥X) = closure S := by
  obtain ⟨η, hη⟩ := QuasiSober.sober hS.closure isClosed_closure
  exact ⟨η, hη⟩

private theorem schemes_curves_mem_lem_310 {α : Type u} [TopologicalSpace α] {S : Set α}
    {η : α} (hη : closure ({η} : Set α) = closure S) {O : Set α} (hO : IsOpen O)
    (coeff_ne_zero_of_val_lem : (S ∩ O).Nonempty) : η ∈ O := by
  by_contra hx
  have h1 : closure ({η} : Set α) ⊆ Oᶜ :=
    closure_minimal (Set.singleton_subset_iff.2 hx) hO.isClosed_compl
  rw [hη] at h1
  obtain ⟨a, haS, h_mem_hyp_1278⟩ := coeff_ne_zero_of_val_lem
  exact (h1 (subset_closure haS)) h_mem_hyp_1278

private theorem schemes_curves_subset_of_closed_lem_2 {α : Type u} [TopologicalSpace α]
    {S : Set α} {η : α} (hη : closure ({η} : Set α) = closure S) {F : Set α} (hF : IsClosed F)
    (hmem : η ∈ F) : S ⊆ F := by
  have h1 : closure ({η} : Set α) ⊆ F := closure_minimal (Set.singleton_subset_iff.2 hmem) hF
  rw [hη] at h1
  exact fun a ha => h1 (subset_closure ha)

private theorem schemes_curves_prop_lem_1648 (k : Type u) [Field k] :
    AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of k)) := by
  rw [AlgebraicGeometry.isNoetherian_Spec]
  infer_instance

private theorem schemes_curves_prop_of_ideal_lem_68 (T : SchemesCurvesNs932.{u}) (hT : T.CoreArithmeticModelNs)
    (Z : T.scheme.IdealSheafData)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.schemesCurvesDef_52)) :
    AlgebraicGeometry.IsNoetherian Z.subscheme := by
  have := polynomial_rings_eq_of_mvpoly_poly_lem_560
  have := hT.quasiCompact
  have : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of T.base)) :=
    schemes_curves_prop_lem_1648 T.base
  have : AlgebraicGeometry.LocallyOfFiniteType (Z.subschemeι ≫ T.schemesCurvesDef_52) := inferInstance
  have : AlgebraicGeometry.QuasiCompact (Z.subschemeι ≫ T.schemesCurvesDef_52) := inferInstance
  exact schemes_curves_prop_of_scheme_lem_724 (Z.subschemeι ≫ T.schemesCurvesDef_52)

private theorem irred_supp_mem_of_ideal_lem (T : SchemesCurvesNs932.{u}) (hT : T.CoreArithmeticModelNs)
    (Z : T.scheme.IdealSheafData)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.schemesCurvesDef_52))
    (y : ↥T.scheme) (hy : y ∈ (↑Z.support : Set ↥T.scheme)) :
    ∃ V : T.scheme.Opens, y ∈ V ∧
      IsIrreducible ((↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme)) := by
  have := hT.charZero
  have := hT.smooth
  have : AlgebraicGeometry.IsNoetherian Z.subscheme := schemes_curves_prop_of_ideal_lem_68 T hT Z polynomial_rings_eq_of_mvpoly_poly_lem_560
  have : TopologicalSpace.NoetherianSpace ↥Z.subscheme := inferInstance
  have h_eq_hyp_2418 : Topology.IsClosedEmbedding (⇑(Z.subschemeι).base) :=
    AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding Z.subschemeι
  have hrange : Set.range (⇑(Z.subschemeι).base) = (↑Z.support : Set ↥T.scheme) := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι]
  obtain ⟨y', hy'⟩ : ∃ y' : ↥Z.subscheme, (Z.subschemeι).base y' = y := by
    have h1 : y ∈ Set.range (⇑(Z.subschemeι).base) := by rw [hrange]; exact hy
    exact h1
  have hfin : (irreducibleComponents ↥Z.subscheme).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hC₁ : irreducibleComponent y' ∈ irreducibleComponents ↥Z.subscheme :=
    irreducibleComponent_mem_irreducibleComponents y'
  have h_mem_hyp_2044 : y' ∈ irreducibleComponent y' := mem_irreducibleComponent
  have h_closed_hyp_118 : IsClosed
      (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
        C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C) := by
    refine Set.Finite.isClosed_biUnion (hfin.subset (fun C hC => hC.1)) ?_
    intro C hC
    exact h_eq_hyp_2418.isClosedMap _ (isClosed_of_mem_irreducibleComponents C hC.1)
  have hyR : y ∉ (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
      C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C) := by
    intro hmem
    obtain ⟨C, hC, h_step_hyp_36306⟩ := Set.mem_iUnion₂.1 hmem
    obtain ⟨c, h_eq_zero_hyp_128, h_step_hyp_13646⟩ := h_step_hyp_36306
    have h_mem_hyp_4048 : c = y' := h_eq_hyp_2418.injective (by rw [h_step_hyp_13646, hy'])
    have hdisj := schemes_curves_eq_lem_2506 T.base Z.subscheme (Z.subschemeι ≫ T.schemesCurvesDef_52) polynomial_rings_eq_of_mvpoly_poly_lem_560
      C hC.1 (irreducibleComponent y') hC₁ hC.2
    exact (Set.disjoint_left.mp hdisj (h_mem_hyp_4048 ▸ h_eq_zero_hyp_128)) h_mem_hyp_2044
  have h_mem_hyp_4116 : (↑Z.support : Set ↥T.scheme) ∩
        (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
          C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C)ᶜ
      = ((⇑(Z.subschemeι).base) '' (irreducibleComponent y')) ∩
        (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
          C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C)ᶜ := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro a ⟨haS, h_mem_hyp_1580⟩
      rw [← hrange] at haS
      obtain ⟨c, rfl⟩ := haS
      refine ⟨⟨c, ?_, rfl⟩, h_mem_hyp_1580⟩
      by_contra hcc
      have coeff_ne_zero_of_val_lem : irreducibleComponent c ≠ irreducibleComponent y' := by
        intro h_zmod_eq_hyp_14
        exact hcc (h_zmod_eq_hyp_14 ▸ mem_irreducibleComponent)
      exact h_mem_hyp_1580 (Set.mem_iUnion₂.2 ⟨irreducibleComponent c,
        ⟨irreducibleComponent_mem_irreducibleComponents c, coeff_ne_zero_of_val_lem⟩,
        ⟨c, mem_irreducibleComponent, rfl⟩⟩)
    · rintro a ⟨h_mem_hyp_2950, h_mem_hyp_1580⟩
      refine ⟨?_, h_mem_hyp_1580⟩
      rw [← hrange]
      exact Set.image_subset_range _ _ h_mem_hyp_2950
  have h_card_le_hyp_212 : IsIrreducible ((↑Z.support : Set ↥T.scheme) ∩
      (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
        C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C)ᶜ) := by
    rw [h_mem_hyp_4116]
    exact irred_prop_lem_34
      (isIrreducible_irreducibleComponent.image _ h_eq_hyp_2418.continuous.continuousOn)
      h_closed_hyp_118.isOpen_compl ⟨y, ⟨y', h_mem_hyp_2044, hy'⟩, hyR⟩
  exact ⟨⟨_, h_closed_hyp_118.isOpen_compl⟩, hyR, h_card_le_hyp_212⟩

private theorem schemes_curves_prop_of_ideal_scheme_lem_84 (hG : SchemesCurvesNs656.{u}) (T : SchemesCurvesNs932.{u})
    (hT : T.CoreArithmeticModelNs) (Z : T.scheme.IdealSheafData)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.schemesCurvesDef_52))
    (h_step_hyp_59650 : SchemesCurvesBaseNs2 T.schemesCurvesDef_52 Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : SchemesCurvesNs742 π Z)
    (Mon : T.scheme.IdealSheafData) (h_step_hyp_52026 : SchemesCurvesTransportNs2 T.boundary Mon) :
    SchemesCurvesTransportNs2 (List.map (idealIdealSchemeDef_4 π Z) T.boundary ++ [idealIdealSchemeDef_24 π Z])
      (Mon.comap π) := by
  have h_step_hyp_51194 : idealIdealSchemeDef_24 π Z ∈
      List.map (idealIdealSchemeDef_4 π Z) T.boundary ++ [idealIdealSchemeDef_24 π Z] := by simp
  have h_mem_hyp_4038 : ∀ D₀ ∈ T.boundary, idealIdealSchemeDef_4 π Z D₀ ∈
      List.map (idealIdealSchemeDef_4 π Z) T.boundary ++ [idealIdealSchemeDef_24 π Z] := by
    intro D₀ h_eq_hyp_3386
    exact List.mem_append_left _ (List.mem_map.2 ⟨D₀, h_eq_hyp_3386, rfl⟩)
  have hfac : ∀ D₀ ∈ T.boundary, ∀ x' : ↥X',
      ∃ (U : X'.Opens) (ε : ℕ), x' ∈ U ∧
        (D₀.comap π).comap U.ι =
          (idealIdealSchemeDef_4 π Z D₀).comap U.ι * (idealIdealSchemeDef_24 π Z).comap U.ι ^ ε := by
    intro D₀ h_eq_hyp_3386 x'
    obtain ⟨U, ε, hxU, _, _, h_zmod_eq_hyp_14⟩ :=
      hG.val_fld_4510.val_fld_3872 T hT Z polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_59650 X' π hbl D₀ h_eq_hyp_3386 x'
    exact ⟨U, ε, hxU, h_zmod_eq_hyp_14⟩
  have h_mem_hyp_4 : ∀ D₀ ∈ T.boundary,
      SchemesCurvesTransportNs2 (List.map (idealIdealSchemeDef_4 π Z) T.boundary ++ [idealIdealSchemeDef_24 π Z])
        (D₀.comap π) := fun D₀ h_eq_hyp_3386 =>
    schemes_curves_prop_of_ideal_scheme_lem_584 _ _ _ _ (h_mem_hyp_4038 D₀ h_eq_hyp_3386) h_step_hyp_51194 (hfac D₀ h_eq_hyp_3386)
  refine schemes_curves_prop_of_ideal_scheme_lem_208 ?_ (h_step_hyp_52026.schemeDef_44 π)
  intro D hD
  obtain ⟨D₀, h_eq_hyp_3386, rfl⟩ := List.mem_map.1 hD
  exact h_mem_hyp_4 D₀ h_eq_hyp_3386

private theorem schemes_curves_prop_of_ideal_supp_lem_32 (hG : SchemesCurvesNs656.{u}) (T : SchemesCurvesNs932.{u})
    (hT : T.CoreArithmeticModelNs) (Z : T.scheme.IdealSheafData)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.schemesCurvesDef_52))
    (h_step_hyp_59650 : SchemesCurvesBaseNs2 T.schemesCurvesDef_52 Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : SchemesCurvesNs742 π Z)
    (x' : ↥X') (z : ↥T.scheme)
    (matrix_linear_eq_lem_13028 : ∀ D ∈ T.boundary,
      (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
        (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme)) →
      z ∈ D.support)
    (h_step_hyp_21172 : ∀ D ∈ T.boundary,
      ¬ (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
        (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme)) →
      z ∉ D.support) :
    ∀ L : List T.scheme.IdealSheafData, (∀ D ∈ L, D ∈ T.boundary) →
      ∃ (U : X'.Opens) (m : U.toScheme.IdealSheafData) (s : ℕ), x' ∈ U ∧
        m ∈ Submonoid.closure ((fun D : X'.IdealSheafData => D.comap U.ι) ''
          {D | D ∈ List.map (idealIdealSchemeDef_4 π Z) T.boundary}) ∧
        ((L.prod).comap π).comap U.ι = m * ((idealIdealSchemeDef_24 π Z).comap U.ι) ^ s ∧
        idealIdealDef_62 (L.prod) z = (s : ℕ∞) := by
  have := hT.charZero
  have := hT.smooth
  intro L
  induction L with
  | nil =>
      intro _
      refine ⟨⊤, 1, 0, trivial, one_mem _, ?_, ?_⟩
      · rw [List.prod_nil, ideal_eq_of_scheme_lem_26, ideal_eq_of_scheme_lem_26, pow_zero, mul_one]
      · rw [List.prod_nil, Scheme.IdealSheafData.one_eq_top, ideal_eq_zero_lem_46]
        simp
  | cons D L ih =>
      intro core_arithmetic_eq_lem_7230
      have hD : D ∈ T.boundary := core_arithmetic_eq_lem_7230 D List.mem_cons_self
      obtain ⟨U₁, m₁, s₁, hx1, hm1, heq1, h_step_hyp_4112⟩ :=
        ih (fun D' hD' => core_arithmetic_eq_lem_7230 D' (List.mem_cons_of_mem _ hD'))
      obtain ⟨U₂, ε, hx2, h_step_hyp_44816, h_step_hyp_24738, heq2⟩ :=
        hG.val_fld_4510.val_fld_3872 T hT Z polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_59650 X' π hbl D hD x'
      have h_step_hyp_25818 : (D.comap π).comap (U₁ ⊓ U₂).ι
          = (idealIdealSchemeDef_4 π Z D).comap (U₁ ⊓ U₂).ι
            * ((idealIdealSchemeDef_24 π Z).comap (U₁ ⊓ U₂).ι) ^ ε := by
        have h : ((D.comap π).comap U₂.ι).comap
              (X'.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂))
            = ((idealIdealSchemeDef_4 π Z D).comap U₂.ι
              * ((idealIdealSchemeDef_24 π Z).comap U₂.ι) ^ ε).comap
                (X'.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)) := by
          rw [heq2]
        simp only [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502, Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36,
          schemes_curves_eq_of_ideal_scheme_lem_306] at h
        exact h
      have h_scheme_hyp_4 : ((L.prod).comap π).comap (U₁ ⊓ U₂).ι
          = (m₁.comap (X'.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)))
            * ((idealIdealSchemeDef_24 π Z).comap (U₁ ⊓ U₂).ι) ^ s₁ := by
        have h : (((L.prod).comap π).comap U₁.ι).comap
              (X'.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁))
            = (m₁ * ((idealIdealSchemeDef_24 π Z).comap U₁.ι) ^ s₁).comap
                (X'.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)) := by
          rw [heq1]
        simp only [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502, Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36,
          schemes_curves_eq_of_ideal_scheme_lem_306] at h
        exact h
      have h_step_hyp_13450 : idealIdealDef_62 D z = (ε : ℕ∞) := by
        rcases h_step_hyp_44816 with h0 | h1
        · have h_not_hyp_202 : ¬ (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
              (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme)
                ⊆ (↑D.support : Set ↥T.scheme)) := by
            intro hex
            have h_eq_hyp_8490 : ε = 1 := h_step_hyp_24738.2 hex
            rw [h0] at h_eq_hyp_8490
            simp at h_eq_hyp_8490
          have h_mem_hyp_3560 := h_step_hyp_21172 D hD h_not_hyp_202
          rw [h0, (supp_iff_of_ideal_lem_4 D z).2 h_mem_hyp_3560]
          simp
        · have h_norm_sum_le_hyp_2 := matrix_linear_eq_lem_13028 D hD (h_step_hyp_24738.1 h1)
          rw [h1, SchemesCurvesNs164.supp_mem_lem_74 T hT D hD z h_norm_sum_le_hyp_2]
          simp
      refine ⟨U₁ ⊓ U₂, (idealIdealSchemeDef_4 π Z D).comap (U₁ ⊓ U₂).ι
        * (m₁.comap (X'.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁))), ε + s₁, ⟨hx1, hx2⟩, ?_, ?_, ?_⟩
      · refine mul_mem (Submonoid.subset_closure ⟨idealIdealSchemeDef_4 π Z D, ?_, rfl⟩) ?_
        · exact List.mem_map.2 ⟨D, hD, rfl⟩
        · exact ideal_abs_mem_of_scheme_lem_2
            (E := List.map (idealIdealSchemeDef_4 π Z) T.boundary) inf_le_left m₁ hm1
      · rw [List.prod_cons, Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502, Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502,
          h_step_hyp_25818, h_scheme_hyp_4, pow_add, mul_mul_mul_comm]
      · rw [List.prod_cons, schemes_curves_eq_of_ideal_scheme_lem_602 T.base T.schemesCurvesDef_52 D L.prod z, h_step_hyp_13450, h_step_hyp_4112,
          Nat.cast_add]

theorem schemes_curves_prop_of_ideal_scheme_lem_312 (hG : SchemesCurvesNs656.{u}) (T : SchemesCurvesNs932.{u})
    (hT : T.CoreArithmeticModelNs) (Z : T.scheme.IdealSheafData)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.schemesCurvesDef_52))
    (h_step_hyp_59650 : SchemesCurvesBaseNs2 T.schemesCurvesDef_52 Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : SchemesCurvesNs742 π Z)
    (Mon : T.scheme.IdealSheafData) (h_step_hyp_52026 : SchemesCurvesTransportNs2 T.boundary Mon)
    (d : ℕ) (hd : Mon ≤ Z ^ d)
    (C : X'.IdealSheafData) (hC : idealIdealSchemeDef_24 π Z ^ d * C = Mon.comap π) :
    SchemesCurvesTransportNs2 (List.map (idealIdealSchemeDef_4 π Z) T.boundary ++ [idealIdealSchemeDef_24 π Z]) C := by
  have := hT.charZero
  have := hT.smooth
  have h_step_hyp_22614 : SchemesCurvesNs714 (idealIdealSchemeDef_24 π Z) := schemes_curves_prop_of_ideal_scheme_lem_522 hbl
  have h_step_hyp_51194 : idealIdealSchemeDef_24 π Z ∈
      List.map (idealIdealSchemeDef_4 π Z) T.boundary ++ [idealIdealSchemeDef_24 π Z] := by simp
  have h_eq_hyp_8862 := schemes_curves_prop_of_ideal_scheme_lem_84 hG T hT Z polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_59650 X' π hbl Mon h_step_hyp_52026
  have h_step_hyp_21136 : ∀ U : X'.Opens,
      ((fun D : X'.IdealSheafData => D.comap U.ι) ''
          {D | D ∈ List.map (idealIdealSchemeDef_4 π Z) T.boundary})
        ⊆ ((fun D : X'.IdealSheafData => D.comap U.ι) ''
          {D | D ∈ List.map (idealIdealSchemeDef_4 π Z) T.boundary ++ [idealIdealSchemeDef_24 π Z]}) := by
    intro U
    exact Set.image_mono (fun D hD => List.mem_append_left _ hD)
  rw [ideal_abs_mem_lem_10]
  intro x'
  by_cases h_mem_hyp_3492 : x' ∈ (idealIdealSchemeDef_24 π Z).support
  · have h_step_hyp_43908 : (π.base x') ∈ (↑Z.support : Set ↥T.scheme) := by
      have h0 : (↑(idealIdealSchemeDef_24 π Z).support : Set ↥X')
          = ⇑π.base ⁻¹' (↑Z.support : Set ↥T.scheme) := by
        rw [schemes_curves_eq_of_ideal_scheme_lem_404, supp_eq_of_ideal_scheme_lem_26]
      have h1 : x' ∈ (↑(idealIdealSchemeDef_24 π Z).support : Set ↥X') := h_mem_hyp_3492
      rw [h0] at h1
      exact h1
    obtain ⟨V₀, h_step_hyp_36866, h_step_hyp_43100⟩ :=
      irred_supp_mem_of_ideal_lem T hT Z polynomial_rings_eq_of_mvpoly_poly_lem_560 (π.base x') h_step_hyp_43908
    obtain ⟨W, h_step_hyp_4652, h_step_hyp_818⟩ :=
      (ideal_abs_mem_lem_10 T.boundary Mon).1 h_step_hyp_52026 (π.base x')
    obtain ⟨L, h_mem_hyp_2384, h_scheme_hyp_4⟩ := ideal_mem_of_abs_lem W.ι T.boundary h_step_hyp_818
    have h_step_hyp_38784 : Mon.comap W.ι = (L.prod).comap W.ι := by
      rw [ideal_eq_of_scheme_lem_44 W.ι L]
      exact h_scheme_hyp_4
    have h_mem_hyp_118 : π.base x' ∈ ((↑Z.support : Set ↥T.scheme) ∩ (↑V₀ : Set ↥T.scheme))
        ∩ (↑W : Set ↥T.scheme) := ⟨⟨h_step_hyp_43908, h_step_hyp_36866⟩, h_step_hyp_4652⟩
    have hirr : IsIrreducible (((↑Z.support : Set ↥T.scheme) ∩ (↑V₀ : Set ↥T.scheme))
        ∩ (↑W : Set ↥T.scheme)) := irred_prop_lem_34 h_step_hyp_43100 W.2 ⟨_, h_mem_hyp_118⟩
    obtain ⟨η, hη⟩ := schemes_curves_eq_of_irred_scheme_lem_4 T.scheme hirr
    have h_mem_hyp_58 : η ∈ (↑Z.support : Set ↥T.scheme) := by
      have h1 : closure (((↑Z.support : Set ↥T.scheme) ∩ (↑V₀ : Set ↥T.scheme))
          ∩ (↑W : Set ↥T.scheme)) ⊆ (↑Z.support : Set ↥T.scheme) :=
        closure_minimal (fun a ha => ha.1.1) (Z.support).2
      have h2 : η ∈ closure (((↑Z.support : Set ↥T.scheme) ∩ (↑V₀ : Set ↥T.scheme))
          ∩ (↑W : Set ↥T.scheme)) := by
        rw [← hη]
        exact subset_closure rfl
      exact h1 h2
    have h_mem_hyp_86 : η ∈ W := schemes_curves_mem_lem_310 hη W.2 ⟨_, h_mem_hyp_118, h_step_hyp_4652⟩
    have matrix_linear_eq_lem_13028 : ∀ D ∈ T.boundary, (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
        (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme)) →
        η ∈ D.support := by
      rintro D hD ⟨V, hyV, hsub⟩
      have h_mem_hyp_1964 : η ∈ V := schemes_curves_mem_lem_310 hη V.2 ⟨_, h_mem_hyp_118, hyV⟩
      exact hsub ⟨h_mem_hyp_58, h_mem_hyp_1964⟩
    have h_step_hyp_21172 : ∀ D ∈ T.boundary, ¬ (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
        (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme)) →
        η ∉ D.support := by
      intro D _ hnot hmem
      refine hnot ⟨V₀ ⊓ W, ⟨h_step_hyp_36866, h_step_hyp_4652⟩, ?_⟩
      have hsub := schemes_curves_subset_of_closed_lem_2 hη (D.support).2 hmem
      intro a ha
      have polynomial_rings_lt_lem_106 : a ∈ (↑Z.support : Set ↥T.scheme) := ha.1
      have matrix_linear_eq_lem_2406 : a ∈ (↑(V₀ ⊓ W) : Set ↥T.scheme) := ha.2
      rw [TopologicalSpace.Opens.coe_inf] at matrix_linear_eq_lem_2406
      exact hsub ⟨⟨polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406.1⟩, matrix_linear_eq_lem_2406.2⟩
    obtain ⟨U₂, m, s, hx2, h_step_hyp_23700, h_eq_hyp_3798, h_step_hyp_31724⟩ :=
      schemes_curves_prop_of_ideal_supp_lem_32 hG T hT Z polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_59650 X' π hbl x' η matrix_linear_eq_lem_13028 h_step_hyp_21172 L h_mem_hyp_2384
    have h_le_hyp_3886 : ((d : ℕ) : ℕ∞) ≤ idealIdealDef_62 Mon η := by
      have h1 : η ∈ IsIdealAbsIdealIffPred2 Z 1 := (supp_iff_of_ideal_lem_2 Z η).2 h_mem_hyp_58
      have h2 : η ∈ IsIdealAbsIdealIffPred2 (Z ^ d) (d * 1) := schemes_curves_subset_of_ideal_lem_6 Z d 1 h1
      rw [mul_one] at h2
      have h3 : ((d : ℕ) : ℕ∞) ≤ idealIdealDef_62 (Z ^ d) η := (schemes_curves_iff_of_ideal_lem_38 _ _ _).1 h2
      exact le_trans h3 (schemes_curves_le_of_ideal_lem_88 hd η)
    have h_step_hyp_22240 : idealIdealDef_62 Mon η = idealIdealDef_62 (L.prod) η := by
      rw [← schemes_curves_eq_of_ideal_scheme_lem_882 W Mon η h_mem_hyp_86, ← schemes_curves_eq_of_ideal_scheme_lem_882 W (L.prod) η h_mem_hyp_86, h_step_hyp_38784]
    have hds : d ≤ s := by
      rw [h_step_hyp_22240, h_step_hyp_31724] at h_le_hyp_3886
      exact_mod_cast h_le_hyp_3886
    refine ⟨U₂ ⊓ π ⁻¹ᵁ W, ⟨hx2, h_step_hyp_4652⟩, ?_⟩
    have h_eq_hyp_322 : ∀ J : T.scheme.IdealSheafData,
        (J.comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
          = (J.comap W.ι).comap (π.resLE W (U₂ ⊓ π ⁻¹ᵁ W) inf_le_right) := by
      intro J
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        Scheme.Hom.resLE_comp_ι]
    have h_step_hyp_8730 : (Mon.comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
        = ((L.prod).comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι := by
      rw [h_eq_hyp_322 Mon, h_eq_hyp_322 (L.prod), h_step_hyp_38784]
    have h_le_hyp_9768 : ((L.prod).comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
        = (m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
          * ((idealIdealSchemeDef_24 π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ s := by
      have h : (((L.prod).comap π).comap U₂.ι).comap
            (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂))
          = (m * ((idealIdealSchemeDef_24 π Z).comap U₂.ι) ^ s).comap
              (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)) := by
        rw [h_eq_hyp_3798]
      simp only [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502, Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36,
        schemes_curves_eq_of_ideal_scheme_lem_306] at h
      exact h
    have hm' : (m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂))) ∈
        Submonoid.closure ((fun D : X'.IdealSheafData => D.comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ''
          {D | D ∈ List.map (idealIdealSchemeDef_4 π Z) T.boundary}) :=
      ideal_abs_mem_of_scheme_lem_2 (E := List.map (idealIdealSchemeDef_4 π Z) T.boundary)
        inf_le_left m h_step_hyp_23700
    have matrix_linear_eq_lem_5150 : d + (s - d) = s := Nat.add_sub_cancel' hds
    have h_step_hyp_11598 : ((idealIdealSchemeDef_24 π Z) ^ d).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
          * (C.comap (U₂ ⊓ π ⁻¹ᵁ W).ι)
        = ((idealIdealSchemeDef_24 π Z) ^ d).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
          * ((m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
            * ((idealIdealSchemeDef_24 π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ (s - d)) := by
      calc ((idealIdealSchemeDef_24 π Z) ^ d).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
              * (C.comap (U₂ ⊓ π ⁻¹ᵁ W).ι)
          = (((idealIdealSchemeDef_24 π Z) ^ d) * C).comap (U₂ ⊓ π ⁻¹ᵁ W).ι := by
            rw [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502]
        _ = (Mon.comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι := by rw [hC]
        _ = ((L.prod).comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι := h_step_hyp_8730
        _ = (m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
              * ((idealIdealSchemeDef_24 π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ s := h_le_hyp_9768
        _ = (m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
              * ((idealIdealSchemeDef_24 π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ (d + (s - d)) := by
            rw [matrix_linear_eq_lem_5150]
        _ = ((idealIdealSchemeDef_24 π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ d
              * ((m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
                * ((idealIdealSchemeDef_24 π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ (s - d)) := by
            rw [pow_add]
            exact mul_left_comm _ _ _
        _ = ((idealIdealSchemeDef_24 π Z) ^ d).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
              * ((m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
                * ((idealIdealSchemeDef_24 π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ (s - d)) := by
            rw [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36]
    have h_step_hyp_50554 := (h_step_hyp_22614.pow d).schemes_curves_eq_of_ideal_scheme_lem_1110 (U₂ ⊓ π ⁻¹ᵁ W) h_step_hyp_11598
    rw [h_step_hyp_50554]
    have h_mem_hyp_2436 : (idealIdealSchemeDef_24 π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι ∈
        ((fun D : X'.IdealSheafData => D.comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ''
          {D | D ∈ List.map (idealIdealSchemeDef_4 π Z) T.boundary ++ [idealIdealSchemeDef_24 π Z]}) :=
      ⟨idealIdealSchemeDef_24 π Z, h_step_hyp_51194, rfl⟩
    refine mul_mem (Submonoid.closure_mono (h_step_hyp_21136 (U₂ ⊓ π ⁻¹ᵁ W)) hm') ?_
    exact pow_mem (Submonoid.subset_closure h_mem_hyp_2436) (s - d)
  · obtain ⟨U₀, hx0, h_step_hyp_62996⟩ :=
      (ideal_abs_mem_lem_10 _ _).1 h_eq_hyp_8862 x'
    have h_mem_hyp_2882 : x' ∈ (idealIdealSchemeDef_24 π Z).support.compl :=
      (schemes_curves_iff_of_scheme_lem_12 _ _).2 h_mem_hyp_3492
    refine ⟨U₀ ⊓ (idealIdealSchemeDef_24 π Z).support.compl, ⟨hx0, h_mem_hyp_2882⟩, ?_⟩
    have val_fld_2826 : (idealIdealSchemeDef_24 π Z).comap (U₀ ⊓ (idealIdealSchemeDef_24 π Z).support.compl).ι = 1 := by
      refine schemes_curves_eq_of_ideal_supp_lem_30 _ _ ?_
      intro x hx
      exact (schemes_curves_iff_of_scheme_lem_12 _ _).1 hx.2
    have h_step_hyp_49010 : C.comap (U₀ ⊓ (idealIdealSchemeDef_24 π Z).support.compl).ι
        = (Mon.comap π).comap (U₀ ⊓ (idealIdealSchemeDef_24 π Z).support.compl).ι := by
      calc C.comap (U₀ ⊓ (idealIdealSchemeDef_24 π Z).support.compl).ι
          = (1 : (U₀ ⊓ (idealIdealSchemeDef_24 π Z).support.compl).toScheme.IdealSheafData) ^ d
              * C.comap (U₀ ⊓ (idealIdealSchemeDef_24 π Z).support.compl).ι := by
            rw [one_pow, one_mul]
        _ = ((idealIdealSchemeDef_24 π Z).comap (U₀ ⊓ (idealIdealSchemeDef_24 π Z).support.compl).ι) ^ d
              * C.comap (U₀ ⊓ (idealIdealSchemeDef_24 π Z).support.compl).ι := by rw [val_fld_2826]
        _ = (((idealIdealSchemeDef_24 π Z) ^ d) * C).comap
              (U₀ ⊓ (idealIdealSchemeDef_24 π Z).support.compl).ι := by
            rw [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502, Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36]
        _ = (Mon.comap π).comap (U₀ ⊓ (idealIdealSchemeDef_24 π Z).support.compl).ι := by rw [hC]
    rw [h_step_hyp_49010]
    have hfin := ideal_abs_mem_of_scheme_lem_2
      (E := List.map (idealIdealSchemeDef_4 π Z) T.boundary ++ [idealIdealSchemeDef_24 π Z])
      (inf_le_left : U₀ ⊓ (idealIdealSchemeDef_24 π Z).support.compl ≤ U₀) _ h_step_hyp_62996
    rwa [schemes_curves_eq_of_ideal_scheme_lem_306] at hfin

theorem schemes_curves_prop_of_ideal_supp_lem_78 (hG : SchemesCurvesNs656.{u}) (T : SchemesCurvesNs932.{u})
    (hT : T.CoreArithmeticModelNs) (Z : T.scheme.IdealSheafData)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.schemesCurvesDef_52))
    (h_step_hyp_59650 : SchemesCurvesBaseNs2 T.schemesCurvesDef_52 Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : SchemesCurvesNs742 π Z)
    (AbelianHeightsNs314 Mon MatrixLinearNs2008 : T.scheme.IdealSheafData) (m supp_coeff_tot_deg_le_lem_6 : ℕ)
    (hsplit : SchemesCurvesNs874 T.boundary AbelianHeightsNs314 Mon MatrixLinearNs2008)
    (h_disjoint_hyp_40 : (↑Z.support : Set ↥T.scheme) ⊆ IsIdealAbsIdealIffPred2 AbelianHeightsNs314 m)
    (h_supp_mem_hyp_20 : ∀ x ∈ Z.support, idealIdealDef_62 MatrixLinearNs2008 x = (supp_coeff_tot_deg_le_lem_6 : ℕ∞))
    (B' : X'.IdealSheafData) (hB' : idealIdealSchemeDef_24 π Z ^ m * B' = AbelianHeightsNs314.comap π)
    (A' : X'.IdealSheafData) (hA' : idealIdealSchemeDef_24 π Z ^ supp_coeff_tot_deg_le_lem_6 * A' = MatrixLinearNs2008.comap π)
    (C : X'.IdealSheafData)
    (hC : idealIdealSchemeDef_24 π Z ^ m * C = Mon.comap π * idealIdealSchemeDef_24 π Z ^ supp_coeff_tot_deg_le_lem_6) :
    SchemesCurvesNs874
      (List.map (idealIdealSchemeDef_4 π Z) T.boundary ++ [idealIdealSchemeDef_24 π Z]) B' C A' := by
  have := hT.charZero
  have := hT.smooth
  have h_step_hyp_22614 : SchemesCurvesNs714 (idealIdealSchemeDef_24 π Z) := schemes_curves_prop_of_ideal_scheme_lem_522 hbl
  have h_step_hyp_51194 : idealIdealSchemeDef_24 π Z ∈
      List.map (idealIdealSchemeDef_4 π Z) T.boundary ++ [idealIdealSchemeDef_24 π Z] := by
    simp
  have h_mem_hyp_4038 : ∀ D₀ ∈ T.boundary, idealIdealSchemeDef_4 π Z D₀ ∈
      List.map (idealIdealSchemeDef_4 π Z) T.boundary ++ [idealIdealSchemeDef_24 π Z] := by
    intro D₀ h_eq_hyp_3386
    exact List.mem_append_left _ (List.mem_map.2 ⟨D₀, h_eq_hyp_3386, rfl⟩)
  have hfac : ∀ D₀ ∈ T.boundary, ∀ x' : ↥X',
      ∃ (U : X'.Opens) (ε : ℕ), x' ∈ U ∧
        (D₀.comap π).comap U.ι =
          (idealIdealSchemeDef_4 π Z D₀).comap U.ι * (idealIdealSchemeDef_24 π Z).comap U.ι ^ ε := by
    intro D₀ h_eq_hyp_3386 x'
    obtain ⟨U, ε, hxU, _, _, h_zmod_eq_hyp_14⟩ :=
      hG.val_fld_4510.val_fld_3872 T hT Z polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_59650 X' π hbl D₀ h_eq_hyp_3386 x'
    exact ⟨U, ε, hxU, h_zmod_eq_hyp_14⟩
  have h_mem_hyp_4 : ∀ D₀ ∈ T.boundary,
      SchemesCurvesTransportNs2 (List.map (idealIdealSchemeDef_4 π Z) T.boundary ++ [idealIdealSchemeDef_24 π Z])
        (D₀.comap π) := by
    intro D₀ h_eq_hyp_3386
    exact schemes_curves_prop_of_ideal_scheme_lem_584 _ _ _ _ (h_mem_hyp_4038 D₀ h_eq_hyp_3386) h_step_hyp_51194 (hfac D₀ h_eq_hyp_3386)
  have h_step_hyp_3242 : SchemesCurvesTransportNs2 (List.map (idealIdealSchemeDef_4 π Z) T.boundary ++ [idealIdealSchemeDef_24 π Z])
      (Mon.comap π) := by
    refine schemes_curves_prop_of_ideal_scheme_lem_208 ?_ (hsplit.monomial.schemeDef_44 π)
    intro D hD
    obtain ⟨D₀, h_eq_hyp_3386, rfl⟩ := List.mem_map.1 hD
    exact h_mem_hyp_4 D₀ h_eq_hyp_3386
  have key : idealIdealSchemeDef_24 π Z ^ m * B' = idealIdealSchemeDef_24 π Z ^ m * (C * A') := by
    rw [← mul_assoc (idealIdealSchemeDef_24 π Z ^ m) C A', hC, hB', hsplit.eq_mul,
      Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502,
      mul_assoc (Mon.comap π) (idealIdealSchemeDef_24 π Z ^ supp_coeff_tot_deg_le_lem_6) A', hA']
  refine ⟨(h_step_hyp_22614.pow m).schemes_curves_eq_of_ideal_lem_188 key, ?_, ?_, ?_⟩
  · intro x hx
    have hx1 : x ∈ (↑(idealIdealSchemeDef_24 π Z ^ m * C).support : Set ↥X') :=
      supp_subset_of_ideal_scheme_lem_8 _ C hx
    rw [hC] at hx1
    rcases supp_subset_of_ideal_scheme_lem _ _ hx1 with h1 | h2
    · rw [supp_eq_of_ideal_scheme_lem_26] at h1
      obtain ⟨D₀, h_eq_hyp_3386, hxD⟩ := Set.mem_iUnion₂.1 (hsplit.val_fld_3816 h1)
      have hx' : x ∈ (↑((D₀.comap π)).support : Set ↥X') := by
        rw [supp_eq_of_ideal_scheme_lem_26]
        exact hxD
      rcases supp_subset_of_ideal_scheme_lem_44 _ _ _ (hfac D₀ h_eq_hyp_3386) hx' with h3 | h4
      · exact Set.mem_iUnion₂.2 ⟨_, h_mem_hyp_4038 D₀ h_eq_hyp_3386, h3⟩
      · exact Set.mem_iUnion₂.2 ⟨_, h_step_hyp_51194, h4⟩
    · exact Set.mem_iUnion₂.2 ⟨_, h_step_hyp_51194, supp_subset_of_ideal_scheme_lem_6 _ _ h2⟩
  · rcases Nat.lt_or_ge supp_coeff_tot_deg_le_lem_6 m with hms | hms
    · have hsub : (↑Z.support : Set ↥T.scheme) ⊆ IsIdealAbsIdealIffPred2 Mon (m - supp_coeff_tot_deg_le_lem_6) := by
        intro x hx
        refine (schemes_curves_iff_of_ideal_lem_38 Mon (m - supp_coeff_tot_deg_le_lem_6) x).2 ?_
        have h1 : (m : ℕ∞) ≤ idealIdealDef_62 AbelianHeightsNs314 x := (schemes_curves_iff_of_ideal_lem_38 AbelianHeightsNs314 m x).1 (h_disjoint_hyp_40 hx)
        rw [hsplit.schemes_curves_eq_of_ideal_scheme_lem_16 T.schemesCurvesDef_52 x, h_supp_mem_hyp_20 x hx] at h1
        exact schemes_curves_le_lem_50 h1
      have hle : Mon ≤ Z ^ (m - supp_coeff_tot_deg_le_lem_6) :=
        schemes_curves_le_of_ideal_supp_lem_8 T.schemesCurvesDef_52 Z Mon T.boundary h_step_hyp_59650 (m - supp_coeff_tot_deg_le_lem_6) hsub
      have val_fld_1540 : idealIdealSchemeDef_24 π Z ^ (m - supp_coeff_tot_deg_le_lem_6) * C = Mon.comap π := by
        refine (h_step_hyp_22614.pow supp_coeff_tot_deg_le_lem_6).schemes_curves_eq_of_ideal_lem_188 ?_
        rw [← mul_assoc (idealIdealSchemeDef_24 π Z ^ supp_coeff_tot_deg_le_lem_6) (idealIdealSchemeDef_24 π Z ^ (m - supp_coeff_tot_deg_le_lem_6)) C,
          ← pow_add, Nat.add_sub_cancel' hms.le, hC,
          mul_comm (Mon.comap π) (idealIdealSchemeDef_24 π Z ^ supp_coeff_tot_deg_le_lem_6)]
      exact schemes_curves_prop_of_ideal_scheme_lem_312 hG T hT Z polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_59650 X' π hbl Mon
        hsplit.monomial (m - supp_coeff_tot_deg_le_lem_6) hle C val_fld_1540
    · have val_fld_1626 : C = Mon.comap π * idealIdealSchemeDef_24 π Z ^ (supp_coeff_tot_deg_le_lem_6 - m) := by
        refine (h_step_hyp_22614.pow m).schemes_curves_eq_of_ideal_lem_188 ?_
        rw [hC,
          ← mul_assoc (idealIdealSchemeDef_24 π Z ^ m) (Mon.comap π)
            (idealIdealSchemeDef_24 π Z ^ (supp_coeff_tot_deg_le_lem_6 - m)),
          mul_comm (idealIdealSchemeDef_24 π Z ^ m) (Mon.comap π),
          mul_assoc (Mon.comap π) (idealIdealSchemeDef_24 π Z ^ m)
            (idealIdealSchemeDef_24 π Z ^ (supp_coeff_tot_deg_le_lem_6 - m)),
          ← pow_add, Nat.add_sub_cancel' hms]
      rw [val_fld_1626]
      exact schemes_curves_prop_of_ideal_scheme_lem_98 _ h_step_hyp_3242 (schemes_curves_prop_of_ideal_scheme_lem_478 _ (schemes_curves_prop_of_ideal_scheme_lem_526 h_step_hyp_51194) _)
  · rintro D hD LinearRecurrenceNs138 h_step_hyp_45642 hCD h_step_hyp_22746 hCA
    rcases List.mem_append.1 hD with hD' | hD'
    · obtain ⟨D₀, h_eq_hyp_3386, rfl⟩ := List.mem_map.1 hD'
      obtain ⟨η', C0, h_step_hyp_50554, _, h_step_hyp_20476, _, h_step_hyp_16788⟩ :=
        hG.val_fld_1358 T hT Z polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_59650 X' π hbl D₀ h_eq_hyp_3386 LinearRecurrenceNs138
          (schemes_curves_prop_of_irred_scheme_lem h_step_hyp_45642 hCD h_step_hyp_22746)
      obtain ⟨hc1, norm_le_lem_26, hc3⟩ := irred_subset_of_scheme_lem h_step_hyp_20476
      have h_mem_hyp_2474 : η' ∈ LinearRecurrenceNs138 := by
        rw [h_step_hyp_50554]
        exact subset_closure (Set.mem_singleton η')
      have h2 : η' ∈ (↑(MatrixLinearNs2008.comap π).support : Set ↥X') := by
        rw [← hA']
        exact supp_subset_of_ideal_scheme_lem_8 _ _ (hCA h_mem_hyp_2474)
      rw [supp_eq_of_ideal_scheme_lem_26] at h2
      have h_subset_hyp_126 : C0 ⊆ (↑MatrixLinearNs2008.support : Set ↥T.scheme) := by
        rw [h_step_hyp_16788]
        exact closure_minimal (Set.singleton_subset_iff.2 h2) MatrixLinearNs2008.support.2
      exact hsplit.val_fld_4900 D₀ h_eq_hyp_3386 C0 hc1 norm_le_lem_26 hc3 h_subset_hyp_126
    · rw [List.mem_singleton] at hD'
      subst hD'
      exact hG.prop_fld_780 T hT Z polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_59650 X' π hbl MatrixLinearNs2008 supp_coeff_tot_deg_le_lem_6 h_supp_mem_hyp_20 A' hA'
        LinearRecurrenceNs138 (schemes_curves_prop_of_irred_scheme_lem h_step_hyp_45642 hCD h_step_hyp_22746) hCA

end h_step_hyp_27624

end SchemesCurvesNs936

end
