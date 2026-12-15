import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves532
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart8
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SuppSubsetIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme52
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart32
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart53
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct34
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart27
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

def IdealSchemeStruct38 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X X₁ : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
      [AlgebraicGeometry.LocallyOfFiniteType p]
      (π : X₁ ⟶ X) (Z : X.IdealSheafData) (E : List X.IdealSheafData),
      SchemesCurvesBaseNs2 p Z E → SchemesCurvesNs742 π Z →
      ∀ [AlgebraicGeometry.IsLocallyNoetherian X₁] [AlgebraicGeometry.Smooth (π ≫ p)]
        [AlgebraicGeometry.LocallyOfFiniteType (π ≫ p)]
        (A : X.IdealSheafData) (μ : ℕ), 1 ≤ μ → A ≤ Z ^ μ →
      ∀ A₁ : X₁.IdealSheafData,
        idealIdealSchemeDef_24 π Z ^ μ * A₁ = A.comap π →
        (idealIdealDef_2 k p A μ).comap π ≤
          idealIdealSchemeDef_24 π Z * idealIdealDef_2 k (π ≫ p) A₁ μ

theorem schemes_curves_prop_of_ideal_scheme_lem_550 {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.Smooth q] {A : V.IdealSheafData}
    {μ : ℕ} {E : List V.IdealSheafData} (u : SchemesCurvesNs590 q A μ E) (i : ℕ)
    (hi : i ≤ u.length) : AlgebraicGeometry.Smooth (u.schemesCurvesDef_52 i ≫ q) := by
  revert hi
  induction i with
  | zero =>
    intro _
    have h0 : u.schemesCurvesDef_52 0 ≫ q = u.isoZero.hom ≫ q := by
      rw [SchemesCurvesNs174.schemes_curves_eq_lem_120]
    rw [h0]
    infer_instance
  | succ j ih =>
    intro hj1
    have hj : j < u.length := hj1
    have := ih hj.le
    have hsucc : u.schemesCurvesDef_52 (j + 1) ≫ q = u.schemesCurvesDef_78 j ≫ (u.schemesCurvesDef_52 j ≫ q) := by
      rw [SchemesCurvesNs174.schemes_curves_eq_lem_3602, Category.assoc]
    rw [hsucc]
    exact schemes_curves_prop_lem_546 (u.schemes_curves_subset_lem j hj) (u.schemes_curves_prop_lem_1402 j hj)

private theorem schemes_curves_le_of_ideal_scheme_lem_26 {X : Scheme.{u}} {b Z : X.IdealSheafData} (h : b ≤ Z) :
    b ≤ Z ^ 1 := by
  rw [pow_one]; exact h

private theorem schemes_curves_eq_of_ideal_scheme_lem_1126 {k : Type u} [Field k] {X : Scheme.{u}}
    (p p' : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.LocallyOfFiniteType p']
    (hp : p = p') (I J : X.IdealSheafData) (hI : I = J) (m : ℕ) :
    idealIdealDef_2 k p I m = idealIdealDef_2 k p' J m := by
  subst hp
  subst hI
  rfl

namespace SchemesCurvesNs590

def idealIdealSchemeDef_12 {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} {A : V.IdealSheafData} {μ : ℕ}
    {E : List V.IdealSheafData} (u : SchemesCurvesNs590 q A μ E)
    (hN : ∀ j : ℕ, j ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.IsAbsEqPred4 j))
    (i : ℕ) (hi : i < u.length) (b : (u.IsAbsEqPred4 i).IdealSheafData) (hb : b ≤ u.center i) :
    (u.IsAbsEqPred4 (i + 1)).IdealSheafData :=
  haveI : AlgebraicGeometry.IsLocallyNoetherian (u.IsAbsEqPred4 (i + 1)) := hN (i + 1) hi
  idealIdealDef_22 (u.schemesCurvesDef_78 i) (u.center i) b 1 (u.schemes_curves_prop_lem_1402 i hi)
    (schemes_curves_le_of_ideal_scheme_lem_26 hb)

theorem schemes_curves_eq_of_ideal_scheme_lem_228 {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} {A : V.IdealSheafData} {μ : ℕ}
    {E : List V.IdealSheafData} (u : SchemesCurvesNs590 q A μ E)
    (hN : ∀ j : ℕ, j ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.IsAbsEqPred4 j))
    (i : ℕ) (hi : i < u.length) (b : (u.IsAbsEqPred4 i).IdealSheafData) (hb : b ≤ u.center i) :
    idealIdealSchemeDef_24 (u.schemesCurvesDef_78 i) (u.center i) * u.idealIdealSchemeDef_12 hN i hi b hb =
      b.comap (u.schemesCurvesDef_78 i) := by
  have : AlgebraicGeometry.IsLocallyNoetherian (u.IsAbsEqPred4 (i + 1)) := hN (i + 1) hi
  have h := schemes_curves_eq_of_ideal_lem_138 (u.schemesCurvesDef_78 i) (u.center i) b 1
    (u.schemes_curves_prop_lem_1402 i hi) (schemes_curves_le_of_ideal_scheme_lem_26 hb)
  rw [pow_one] at h
  exact h

theorem schemes_curves_prop_of_ideal_scheme_lem_142 {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} {A : V.IdealSheafData} {μ : ℕ}
    {E : List V.IdealSheafData} (u : SchemesCurvesNs590 q A μ E)
    (hN : ∀ j : ℕ, j ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.IsAbsEqPred4 j))
    (i : ℕ) (hi : i < u.length) (b : (u.IsAbsEqPred4 i).IdealSheafData) (hb : b ≤ u.center i)
    (c : (u.IsAbsEqPred4 (i + 1)).IdealSheafData)
    (hc : idealIdealSchemeDef_24 (u.schemesCurvesDef_78 i) (u.center i) * c = b.comap (u.schemesCurvesDef_78 i)) :
    c = u.idealIdealSchemeDef_12 hN i hi b hb := by
  have : AlgebraicGeometry.IsLocallyNoetherian (u.IsAbsEqPred4 (i + 1)) := hN (i + 1) hi
  have h : idealIdealSchemeDef_24 (u.schemesCurvesDef_78 i) (u.center i) ^ 1 * c = b.comap (u.schemesCurvesDef_78 i) := by
    rw [pow_one]; exact hc
  exact schemes_curves_eq_of_ideal_lem_38 (u.schemesCurvesDef_78 i) (u.center i) b 1 (u.schemes_curves_prop_lem_1402 i hi)
    (schemes_curves_le_of_ideal_scheme_lem_26 hb) c h

theorem schemes_curves_prop_of_ideal_scheme_lem_402 {k : Type u} [Field k] [CharZero k]
    {V : Scheme.{u}} {q : V ⟶ Spec (CommRingCat.of k)} {A : V.IdealSheafData} {μ : ℕ}
    {E : List V.IdealSheafData} (core_arithmetic_exists_lem_630 : IdealSchemeStruct38.{u})
    (u : SchemesCurvesNs590 q A μ E) (hμ : 1 ≤ μ)
    (hN : ∀ j : ℕ, j ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.IsAbsEqPred4 j))
    (i : ℕ) (hi : i < u.length)
    [AlgebraicGeometry.Smooth (u.schemesCurvesDef_52 i ≫ q)]
    [AlgebraicGeometry.LocallyOfFiniteType (u.schemesCurvesDef_52 i ≫ q)]
    [AlgebraicGeometry.Smooth (u.schemesCurvesDef_52 (i + 1) ≫ q)]
    [AlgebraicGeometry.LocallyOfFiniteType (u.schemesCurvesDef_52 (i + 1) ≫ q)]
    (b : (u.IsAbsEqPred4 i).IdealSheafData) (hb : b ≤ u.center i)
    (artin_galois_exists_lem_376 : b ≤ idealIdealDef_2 k (u.schemesCurvesDef_52 i ≫ q) (u.ideal i) μ) :
    u.idealIdealSchemeDef_12 hN i hi b hb ≤
      idealIdealDef_2 k (u.schemesCurvesDef_52 (i + 1) ≫ q) (u.ideal (i + 1)) μ := by
  have : AlgebraicGeometry.IsLocallyNoetherian (u.IsAbsEqPred4 (i + 1)) := hN (i + 1) hi
  have h_eq_hyp_7968 : u.schemesCurvesDef_78 i ≫ (u.schemesCurvesDef_52 i ≫ q) = u.schemesCurvesDef_52 (i + 1) ≫ q := by
    rw [← Category.assoc, ← SchemesCurvesNs174.schemes_curves_eq_lem_3602]
  have : AlgebraicGeometry.Smooth (u.schemesCurvesDef_78 i ≫ (u.schemesCurvesDef_52 i ≫ q)) := by
    rw [h_eq_hyp_7968]; infer_instance
  have : AlgebraicGeometry.LocallyOfFiniteType (u.schemesCurvesDef_78 i ≫ (u.schemesCurvesDef_52 i ≫ q)) := by
    rw [h_eq_hyp_7968]; infer_instance
  have h_eq_hyp_76 : u.ideal i ≤ u.center i ^ μ :=
    schemes_curves_le_of_ideal_supp_lem_8 (u.schemesCurvesDef_52 i ≫ q) (u.center i) (u.ideal i) (u.boundary i)
      (u.schemes_curves_subset_lem i hi) μ (u.prop_fld_1038 i hi)
  have h_eq_hyp_1420 := core_arithmetic_exists_lem_630 k (u.IsAbsEqPred4 i) (u.IsAbsEqPred4 (i + 1)) (u.schemesCurvesDef_52 i ≫ q) (u.schemesCurvesDef_78 i)
    (u.center i) (u.boundary i) (u.schemes_curves_subset_lem i hi) (u.schemes_curves_prop_lem_1402 i hi)
    (u.ideal i) μ hμ h_eq_hyp_76 (u.ideal (i + 1)) (u.prop_fld_1732 i hi)
  have hM : idealIdealDef_2 k (u.schemesCurvesDef_78 i ≫ (u.schemesCurvesDef_52 i ≫ q)) (u.ideal (i + 1)) μ =
      idealIdealDef_2 k (u.schemesCurvesDef_52 (i + 1) ≫ q) (u.ideal (i + 1)) μ :=
    schemes_curves_eq_of_ideal_scheme_lem_1126 _ _ h_eq_hyp_7968 _ _ rfl μ
  rw [hM] at h_eq_hyp_1420
  have h1 : idealIdealSchemeDef_24 (u.schemesCurvesDef_78 i) (u.center i) * u.idealIdealSchemeDef_12 hN i hi b hb =
      b.comap (u.schemesCurvesDef_78 i) := schemes_curves_eq_of_ideal_scheme_lem_228 u hN i hi b hb
  have hF : SchemesCurvesNs714 (idealIdealSchemeDef_24 (u.schemesCurvesDef_78 i) (u.center i)) :=
    ((schemes_curves_iff_of_ideal_scheme_lem_28 (u.schemesCurvesDef_78 i ≫ (u.schemesCurvesDef_52 i ≫ q)) _).1
      (schemes_curves_prop_lem_622 (u.schemes_curves_subset_lem i hi) (u.schemes_curves_prop_lem_1402 i hi))).1
  refine hF.schemes_curves_le_of_ideal_lem_114 ?_
  rw [h1]
  exact le_trans (Scheme.IdealSheafData.comap_mono (u.schemesCurvesDef_78 i) artin_galois_exists_lem_376) h_eq_hyp_1420

end SchemesCurvesNs590

private def idealIdealSchemeDef_6 {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType q]
    {A' : V.IdealSheafData} {μ : ℕ} {E' : List V.IdealSheafData}
    (u : SchemesCurvesNs590 q A' μ E')
    (hN : ∀ i : ℕ, i ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.IsAbsEqPred4 i)) :
    ∀ i : ℕ, (u.IsAbsEqPred4 i).IdealSheafData := fun i =>
  Nat.rec (motive := fun j => (u.IsAbsEqPred4 j).IdealSheafData)
    ((idealIdealDef_2 k q A' μ).comap u.isoZero.hom)
    (fun j val_lt_lem_128 =>
      if h : j + 1 ≤ u.length then
        @idealIdealDef_34 (u.IsAbsEqPred4 (j + 1)) (hN (j + 1) h) (val_lt_lem_128.comap (u.schemesCurvesDef_78 j))
          (idealIdealSchemeDef_24 (u.schemesCurvesDef_78 j) (u.center j))
      else ⊤) i

private theorem schemes_curves_le_of_ideal_scheme_lem_32 {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType q]
    {A' : V.IdealSheafData} {μ : ℕ} {E' : List V.IdealSheafData}
    (u : SchemesCurvesNs590 q A' μ E')
    (hN : ∀ i : ℕ, i ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.IsAbsEqPred4 i)) (i : ℕ) :
    idealIdealSchemeDef_6 u hN (i + 1) =
      if h : i + 1 ≤ u.length then
        @idealIdealDef_34 (u.IsAbsEqPred4 (i + 1)) (hN (i + 1) h)
          ((idealIdealSchemeDef_6 u hN i).comap (u.schemesCurvesDef_78 i))
          (idealIdealSchemeDef_24 (u.schemesCurvesDef_78 i) (u.center i))
      else ⊤ := rfl

private def idealIdealSchemeDef_20 {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.Smooth q]
    {A' : V.IdealSheafData} {μ : ℕ} {E' : List V.IdealSheafData}
    (u : SchemesCurvesNs590 q A' μ E') (i : ℕ) (hi : i ≤ u.length) : (u.IsAbsEqPred4 i).IdealSheafData :=
  haveI := schemes_curves_prop_of_ideal_scheme_lem_550 u i hi
  idealIdealDef_2 k (u.schemesCurvesDef_52 i ≫ q) (u.ideal i) μ

theorem schemes_curves_prop_lem_142 (h : IdealSchemeStruct38.{u}) :
    IdealSchemeStruct44.{u} := by
  intro k _ _ V q _ _ A' μ hμ E' u hN prop_fld_860
  have matrix_linear_le_lem_2338 : ∀ i : ℕ, i ≤ u.length → AlgebraicGeometry.Smooth (u.schemesCurvesDef_52 i ≫ q) :=
    fun i hi => schemes_curves_prop_of_ideal_scheme_lem_550 u i hi
  have h_step_hyp_53988 : ∀ i : ℕ, i < u.length →
      SchemesCurvesNs714 (idealIdealSchemeDef_24 (u.schemesCurvesDef_78 i) (u.center i)) := by
    intro i hi
    have := matrix_linear_le_lem_2338 i hi.le
    exact ((schemes_curves_iff_of_ideal_scheme_lem_28 (u.schemesCurvesDef_78 i ≫ (u.schemesCurvesDef_52 i ≫ q)) _).1
      (schemes_curves_prop_lem_622 (u.schemes_curves_subset_lem i hi) (u.schemes_curves_prop_lem_1402 i hi))).1
  have h_step_hyp_59086 : ∀ i : ℕ, (hi : i < u.length) →
      idealIdealSchemeDef_6 u hN i ≤ idealIdealSchemeDef_20 u i hi.le → idealIdealSchemeDef_6 u hN i ≤ u.center i := by
    intro i hi hM
    have := matrix_linear_le_lem_2338 i hi.le
    refine prop_fld_860 i hi (idealIdealSchemeDef_6 u hN i) ?_
    have h1 : (((u.center i).support : Set ↥(u.IsAbsEqPred4 i))) ⊆ IsIdealAbsIdealIffPred2 (u.ideal i) μ :=
      u.prop_fld_1038 i hi
    have h2 : (((idealIdealSchemeDef_20 u i hi.le).support : Set ↥(u.IsAbsEqPred4 i))) = IsIdealAbsIdealIffPred2 (u.ideal i) μ := by
      show (((idealIdealDef_2 k (u.schemesCurvesDef_52 i ≫ q) (u.ideal i) μ).support :
        Set ↥(u.IsAbsEqPred4 i))) = _
      rw [schemes_curves_eq_of_ideal_lem_392]
      exact supp_eq_of_ideal_scheme_lem_4 k (u.schemesCurvesDef_52 i ≫ q) (u.ideal i) hμ
    have h3 : (((idealIdealSchemeDef_20 u i hi.le).support : Set ↥(u.IsAbsEqPred4 i))) ⊆
        (((idealIdealSchemeDef_6 u hN i).support : Set ↥(u.IsAbsEqPred4 i))) := by
      exact_mod_cast Scheme.IdealSheafData.support_antitone hM
    rw [h2] at h3
    exact fun x hx => h3 (h1 hx)
  have heq' : ∀ i : ℕ, i < u.length → idealIdealSchemeDef_6 u hN i ≤ u.center i →
      idealIdealSchemeDef_24 (u.schemesCurvesDef_78 i) (u.center i) * idealIdealSchemeDef_6 u hN (i + 1) =
        (idealIdealSchemeDef_6 u hN i).comap (u.schemesCurvesDef_78 i) := by
    intro i hi hb
    have hi' : i + 1 ≤ u.length := hi
    have : AlgebraicGeometry.IsLocallyNoetherian (u.IsAbsEqPred4 (i + 1)) := hN (i + 1) hi'
    have hI : (idealIdealSchemeDef_6 u hN i).comap (u.schemesCurvesDef_78 i) ≤
        idealIdealSchemeDef_24 (u.schemesCurvesDef_78 i) (u.center i) ^ 1 :=
      schemes_curves_le_of_ideal_lem_94 (u.schemesCurvesDef_78 i) (schemes_curves_le_of_ideal_scheme_lem_26 hb)
    rw [pow_one] at hI
    have hc : idealIdealSchemeDef_6 u hN (i + 1) =
        @idealIdealDef_34 (u.IsAbsEqPred4 (i + 1)) (hN (i + 1) hi')
          ((idealIdealSchemeDef_6 u hN i).comap (u.schemesCurvesDef_78 i))
          (idealIdealSchemeDef_24 (u.schemesCurvesDef_78 i) (u.center i)) := by
      rw [schemes_curves_le_of_ideal_scheme_lem_32, dif_pos hi']
    rw [hc]
    exact (h_step_hyp_53988 i hi).schemes_curves_eq_of_ideal_lem_152 hI
  have main : ∀ i : ℕ, (hi : i ≤ u.length) → idealIdealSchemeDef_6 u hN i ≤ idealIdealSchemeDef_20 u i hi := by
    intro i
    induction i with
    | zero =>
      intro hi
      have := matrix_linear_le_lem_2338 0 hi
      have : AlgebraicGeometry.Smooth u.isoZero.hom := inferInstance
      have : AlgebraicGeometry.Smooth (u.isoZero.hom ≫ q) := inferInstance
      show idealIdealSchemeDef_6 u hN 0 ≤ idealIdealDef_2 k (u.schemesCurvesDef_52 0 ≫ q) (u.ideal 0) μ
      have e1 : idealIdealDef_2 k (u.schemesCurvesDef_52 0 ≫ q) (u.ideal 0) μ =
          idealIdealDef_2 k (u.isoZero.hom ≫ q) (A'.comap u.isoZero.hom) μ :=
        schemes_curves_eq_of_ideal_scheme_lem_1126 _ _ (by rw [SchemesCurvesNs174.schemes_curves_eq_lem_120]) _ _ u.matrix_linear_eq_zero_of_mvpoly_poly_lem_48 μ
      have e2 : idealIdealDef_2 k (u.isoZero.hom ≫ q) (A'.comap u.isoZero.hom) μ =
          (idealIdealDef_2 k q A' μ).comap u.isoZero.hom := by
        simp only [schemes_curves_eq_of_ideal_lem_392]
        exact schemes_curves_eq_of_ideal_scheme_lem_64 k q u.isoZero.hom (μ - 1) A'
      rw [e1, e2]
      exact le_rfl
    | succ j ih =>
      intro hj1
      have hj : j < u.length := hj1
      have h_eq_hyp_6438 := ih hj.le
      have hb := h_step_hyp_59086 j hj h_eq_hyp_6438
      have hw : idealIdealSchemeDef_6 u hN (j + 1) = u.idealIdealSchemeDef_12 hN j hj (idealIdealSchemeDef_6 u hN j) hb :=
        SchemesCurvesNs590.schemes_curves_prop_of_ideal_scheme_lem_142 u hN j hj (idealIdealSchemeDef_6 u hN j) hb
          (idealIdealSchemeDef_6 u hN (j + 1)) (heq' j hj hb)
      have := matrix_linear_le_lem_2338 j hj.le
      have := matrix_linear_le_lem_2338 (j + 1) hj1
      rw [hw]
      exact SchemesCurvesNs590.schemes_curves_prop_of_ideal_scheme_lem_402 h u hμ hN j hj
        (idealIdealSchemeDef_6 u hN j) hb h_eq_hyp_6438
  exact ⟨idealIdealSchemeDef_6 u hN, rfl, fun i hi => heq' i hi (h_step_hyp_59086 i hi (main i hi.le)),
    fun i hi => h_step_hyp_59086 i hi (main i hi.le)⟩

end SchemesCurvesNs936

end
