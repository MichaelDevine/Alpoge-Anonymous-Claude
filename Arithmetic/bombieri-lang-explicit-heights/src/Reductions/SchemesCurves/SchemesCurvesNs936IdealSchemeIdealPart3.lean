import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

abbrev idealSchemeIdealDef_4 {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.Opens) :
    U.toScheme.IdealSheafData :=
  I.comap U.ι

theorem schemes_curves_eq_of_ideal_scheme_lem_962 {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.Opens) :
    idealSchemeIdealDef_4 I U = I.comap U.ι := rfl

theorem supp_mem_of_ideal_scheme_lem_16 {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.Opens) :
    idealSchemeIdealDef_4 I U = ⊤ ↔ ∀ x : X, x ∈ U → x ∉ I.support := by
  have hbot : ((⊥ : TopologicalSpace.Closeds U.toScheme) : Set U.toScheme) = ∅ := rfl
  have h_mvpoly_poly_hyp_38 : ∀ A : TopologicalSpace.Closeds U.toScheme,
      (A = ⊥ ↔ ∀ y : U.toScheme, y ∉ A) := by
    intro A
    constructor
    · rintro rfl y hy
      have hy' : y ∈ ((⊥ : TopologicalSpace.Closeds U.toScheme) : Set U.toScheme) := hy
      rw [hbot] at hy'
      exact hy'
    · intro core_arithmetic_eq_lem_7230
      have hA : (A : Set U.toScheme) = ∅ :=
        Set.Subset.antisymm (fun y hy => absurd hy (core_arithmetic_eq_lem_7230 y)) (Set.empty_subset _)
      exact SetLike.coe_injective (hA.trans hbot.symm)
  have key : ∀ (x : X) (hx : x ∈ U),
      ((⟨x, hx⟩ : U.toScheme) ∈ (I.comap U.ι).support ↔ x ∈ I.support) := by
    intro x hx
    simp only [Scheme.IdealSheafData.support_comap]
    rfl
  rw [schemes_curves_eq_of_ideal_scheme_lem_962]
  rw [← Scheme.IdealSheafData.support_eq_bot_iff, h_mvpoly_poly_hyp_38]
  constructor
  · intro h x hx hmem
    exact h ⟨x, hx⟩ ((key x hx).mpr hmem)
  · rintro h ⟨x, hx⟩ hy
    exact h x hx ((key x hx).mp hy)

theorem schemes_curves_eq_of_ideal_scheme_lem_158 {X : Scheme.{u}} (I : X.IdealSheafData)
    {U V : X.Opens} (h : V ≤ U) :
    idealSchemeIdealDef_4 I V = (idealSchemeIdealDef_4 I U).comap (X.homOfLE h) := by
  have hcomp : X.homOfLE h ≫ U.ι = V.ι := by simp
  show I.comap V.ι = (I.comap U.ι).comap (X.homOfLE h)
  rw [← Scheme.IdealSheafData.comap_comp, hcomp]

theorem schemes_curves_eq_of_ideal_scheme_lem_942 {X : Scheme.{u}} {I J : X.IdealSheafData} {U V : X.Opens}
    (h : V ≤ U) (hU : idealSchemeIdealDef_4 I U = idealSchemeIdealDef_4 J U) :
    idealSchemeIdealDef_4 I V = idealSchemeIdealDef_4 J V := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_158 I h,
    schemes_curves_eq_of_ideal_scheme_lem_158 J h, hU]

theorem schemes_curves_eq_of_ideal_scheme_lem_1102 {X Y : Scheme.{u}} (f : X ⟶ Y)
    (I : Y.IdealSheafData) (U : Y.Opens) (V : X.Opens) (h : V ≤ f ⁻¹ᵁ U) :
    idealSchemeIdealDef_4 (I.comap f) V = (idealSchemeIdealDef_4 I U).comap (f.resLE U V h) := by
  have hcomp : f.resLE U V h ≫ U.ι = V.ι ≫ f := by simp
  show (I.comap f).comap V.ι = (I.comap U.ι).comap (f.resLE U V h)
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hcomp]

abbrev idealSuppSchemeDef_2 {X : Scheme.{u}} (I : X.IdealSheafData) : TopologicalSpace.Closeds X :=
  I.support

theorem supp_eq_of_ideal_scheme_lem_32 {X : Scheme.{u}} (I : X.IdealSheafData) :
    idealSuppSchemeDef_2 I = I.support := rfl

def IsIdealSchemeIdealIffPred {X : Scheme.{u}} (I J : X.IdealSheafData) : Prop := I ≤ J

theorem schemes_curves_iff_of_ideal_scheme_lem_12 {X : Scheme.{u}} (I J : X.IdealSheafData) :
    IsIdealSchemeIdealIffPred I J ↔ I ≤ J := Iff.rfl

theorem ideal_scheme_eq_lem_28 {X : Scheme.{u}} (I : X.IdealSheafData) : IsIdealSchemeIdealIffPred I I :=
  le_refl I

theorem ideal_scheme_eq_lem_78 {X : Scheme.{u}} (I : X.IdealSheafData) : IsIdealSchemeIdealIffPred I ⊤ :=
  le_top

def SchemesCurvesNs420 {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∀ T ∈ irreducibleComponents (↥X), ¬ T ⊆ (I.support : Set ↥X)

theorem supp_iff_of_ideal_scheme_lem {X : Scheme.{u}} (I : X.IdealSheafData) :
    SchemesCurvesNs420 I ↔ ∀ T ∈ irreducibleComponents (↥X), ¬ T ⊆ (I.support : Set ↥X) :=
  Iff.rfl

def IsIdealSchemePropPred2 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (D : X.IdealSheafData) : Prop :=
  SchemesCurvesNs714 D ∧ AlgebraicGeometry.Smooth (D.subschemeι ≫ p)

theorem schemes_curves_iff_of_ideal_scheme_lem_28 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (D : X.IdealSheafData) :
    IsIdealSchemePropPred2 p D ↔
      SchemesCurvesNs714 D ∧ AlgebraicGeometry.Smooth (D.subschemeι ≫ p) :=
  Iff.rfl

abbrev schemeDef_144 (k : Type u) [Field k] (m : ℕ) : Scheme.{u} :=
  AffineSpace (ULift.{u} (Fin m)) (Spec (CommRingCat.of k))

abbrev schemesCurvesDef_378 (k : Type u) [Field k] (m : ℕ) :
    schemeDef_144 k m ⟶ Spec (CommRingCat.of k) :=
  (schemeDef_144 k m ↘ Spec (CommRingCat.of k))

structure SchemesCurvesNs632 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (m : ℕ) : Type u where
  map : U.toScheme ⟶ schemeDef_144 k m
  val_fld_5964 : map ≫ schemesCurvesDef_378 k m = U.ι ≫ p
  val_fld_5402 : AlgebraicGeometry.Etale map

def idealDef_246 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    (schemeDef_144 k m).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop
    (Ideal.span
      ((fun i : Fin m => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
        (S : Set (Fin m))))

theorem ideal_scheme_eq_lem_48 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    idealDef_246 k m S =
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.span
          ((fun i : Fin m => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
            (S : Set (Fin m)))) := rfl

def SchemesCurvesNs632.mvpolyPolyIdealDef_54 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (c : SchemesCurvesNs632 p U m) (S : Finset (Fin m)) : U.toScheme.IdealSheafData :=
  (idealDef_246 k m S).comap c.map

theorem SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (c : SchemesCurvesNs632 p U m) (S : Finset (Fin m)) :
    c.mvpolyPolyIdealDef_54 S = (idealDef_246 k m S).comap c.map := rfl

def SchemesCurvesNs908 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (x : X) : Prop :=
  ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : SchemesCurvesNs632 p U m) (a : ℕ → Option (Fin m)),
    (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
    (∀ i, ∀ h : i < E.length, a i = none → idealSchemeIdealDef_4 (E[i]'h) U = ⊤) ∧
    (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
      idealSchemeIdealDef_4 (E[i]'h) U = c.mvpolyPolyIdealDef_54 {t})

def SchemesCurvesNs108 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) : Prop :=
  (∀ D ∈ E, IsIdealSchemePropPred2 p D) ∧ ∀ x : X, SchemesCurvesNs908 p E x

theorem schemes_curves_prop_of_ideal_scheme_lem_582 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) :
    SchemesCurvesNs108 p E ↔
      (∀ D ∈ E, IsIdealSchemePropPred2 p D) ∧ ∀ x : X, SchemesCurvesNs908 p E x :=
  Iff.rfl

def SchemesCurvesBaseNs2 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) : Prop :=
  ∀ x ∈ Z.support,
    ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : SchemesCurvesNs632 p U m) (a : ℕ → Option (Fin m))
      (S : Finset (Fin m)),
      (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
      (∀ i, ∀ h : i < E.length, a i = none → idealSchemeIdealDef_4 (E[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
        idealSchemeIdealDef_4 (E[i]'h) U = c.mvpolyPolyIdealDef_54 {t}) ∧
      idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S

theorem supp_iff_of_ideal_scheme_lem_32 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    SchemesCurvesBaseNs2 p Z E ↔
      ∀ x ∈ Z.support,
        ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : SchemesCurvesNs632 p U m) (a : ℕ → Option (Fin m))
          (S : Finset (Fin m)),
          (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
          (∀ i, ∀ h : i < E.length, a i = none → idealSchemeIdealDef_4 (E[i]'h) U = ⊤) ∧
          (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
            idealSchemeIdealDef_4 (E[i]'h) U = c.mvpolyPolyIdealDef_54 {t}) ∧
          idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S :=
  Iff.rfl

theorem SchemesCurvesBaseNs2.convex_measure_exists_lem_112 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {Z : X.IdealSheafData}
    {E : List X.IdealSheafData} (h : SchemesCurvesBaseNs2 p Z E) {x : X} (hx : x ∈ Z.support) :
    ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : SchemesCurvesNs632 p U m) (a : ℕ → Option (Fin m))
      (S : Finset (Fin m)),
      (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
      (∀ i, ∀ h : i < E.length, a i = none → idealSchemeIdealDef_4 (E[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
        idealSchemeIdealDef_4 (E[i]'h) U = c.mvpolyPolyIdealDef_54 {t}) ∧
      idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S :=
  h x hx

theorem schemes_curves_lt_of_ideal_supp_lem {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    SchemesCurvesBaseNs2 p Z E ↔
      ∀ x ∈ Z.support,
        ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : SchemesCurvesNs632 p U m) (S : Finset (Fin m)),
          idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S ∧
          ∃ a : ℕ → Option (Fin m),
            (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
            (∀ i, ∀ h : i < E.length, a i = none → idealSchemeIdealDef_4 (E[i]'h) U = ⊤) ∧
            (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
              idealSchemeIdealDef_4 (E[i]'h) U = c.mvpolyPolyIdealDef_54 {t}) := by
  constructor
  · intro h x hx
    obtain ⟨U, hU, m, c, a, S, h1, h2, h3, h4⟩ := h x hx
    exact ⟨U, hU, m, c, S, h4, a, h1, h2, h3⟩
  · intro h x hx
    obtain ⟨U, hU, m, c, S, h4, a, h1, h2, h3⟩ := h x hx
    exact ⟨U, hU, m, c, a, S, h1, h2, h3, h4⟩

theorem schemes_curves_prop_of_ideal_supp_lem_106 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {Z : X.IdealSheafData}
    {E : List X.IdealSheafData}
    (h : ∀ x ∈ Z.support,
      ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : SchemesCurvesNs632 p U m) (a : ℕ → Option (Fin m))
        (S : Finset (Fin m)),
        (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
        (∀ i, ∀ h : i < E.length, a i = none → idealSchemeIdealDef_4 (E[i]'h) U = ⊤) ∧
        (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
          idealSchemeIdealDef_4 (E[i]'h) U = c.mvpolyPolyIdealDef_54 {t}) ∧
        idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) :
    SchemesCurvesBaseNs2 p Z E :=
  h

theorem schemes_curves_prop_of_ideal_scheme_lem_246 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {E : List X.IdealSheafData} {x : X}
    (h : ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : SchemesCurvesNs632 p U m) (a : ℕ → Option (Fin m)),
      (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
      (∀ i, ∀ h : i < E.length, a i = none → idealSchemeIdealDef_4 (E[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
        idealSchemeIdealDef_4 (E[i]'h) U = c.mvpolyPolyIdealDef_54 {t})) :
    SchemesCurvesNs908 p E x :=
  h

theorem SchemesCurvesNs908.convex_measure_exists_lem_112 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {E : List X.IdealSheafData} {x : X}
    (h : SchemesCurvesNs908 p E x) :
    ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : SchemesCurvesNs632 p U m) (a : ℕ → Option (Fin m)),
      (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
      (∀ i, ∀ h : i < E.length, a i = none → idealSchemeIdealDef_4 (E[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
        idealSchemeIdealDef_4 (E[i]'h) U = c.mvpolyPolyIdealDef_54 {t}) :=
  h

theorem SchemesCurvesBaseNs2.schemes_curves_exists_of_ideal_supp_lem_8 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {Z : X.IdealSheafData}
    {H : X.IdealSheafData} {E : List X.IdealSheafData}
    (h : SchemesCurvesBaseNs2 p Z (H :: E)) {x : X} (hx : x ∈ Z.support) :
    ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : SchemesCurvesNs632 p U m) (S : Finset (Fin m))
      (aH : Option (Fin m)) (a : ℕ → Option (Fin m)),
      idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S ∧
      (aH = none → idealSchemeIdealDef_4 H U = ⊤) ∧
      (∀ t : Fin m, aH = some t → idealSchemeIdealDef_4 H U = c.mvpolyPolyIdealDef_54 {t}) ∧
      (∀ i, ∀ h : i < E.length, a i = none → idealSchemeIdealDef_4 (E[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
        idealSchemeIdealDef_4 (E[i]'h) U = c.mvpolyPolyIdealDef_54 {t}) ∧
      (∀ i < E.length, ∀ t : Fin m, a i = some t → aH ≠ some t) ∧
      (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) := by
  obtain ⟨U, hU, m, c, a, S, h1, h2, h3, h4⟩ := h x hx
  have witt_subspace_eq_zero_lem_174 : 0 < (H :: E).length := by simp
  refine ⟨U, hU, m, c, S, a 0, fun i => a (i + 1), h4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hres := h2 0 witt_subspace_eq_zero_lem_174 h0
    simpa using hres
  · intro t ht
    have hres := h3 0 witt_subspace_eq_zero_lem_174 t ht
    simpa using hres
  · intro i hi hni
    have hi' : i + 1 < (H :: E).length := by
      simp only [List.length_cons]; omega
    have hres := h2 (i + 1) hi' hni
    simpa using hres
  · intro i hi t ht
    have hi' : i + 1 < (H :: E).length := by
      simp only [List.length_cons]; omega
    have hres := h3 (i + 1) hi' t ht
    simpa using hres
  · intro i hi t ht hc
    have hi' : i + 1 < (H :: E).length := by
      simp only [List.length_cons]; omega
    have := h1 (i + 1) hi' 0 witt_subspace_eq_zero_lem_174 t ht hc
    omega
  · intro i hi j hj t hti matrix_linear_eq_lem_4026
    have hi' : i + 1 < (H :: E).length := by
      simp only [List.length_cons]; omega
    have hj' : j + 1 < (H :: E).length := by
      simp only [List.length_cons]; omega
    have := h1 (i + 1) hi' (j + 1) hj' t hti matrix_linear_eq_lem_4026
    omega

theorem SchemesCurvesNs908.coreArithmeticDef_16 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {D : X.IdealSheafData} {L : List X.IdealSheafData}
    {x : X} (h : SchemesCurvesNs908 p (D :: L) x) : SchemesCurvesNs908 p [D] x := by
  obtain ⟨U, hU, m, c, a, h1, h2, h3⟩ := h
  have witt_subspace_eq_zero_lem_174 : 0 < (D :: L).length := by simp
  refine ⟨U, hU, m, c, a, ?_, ?_, ?_⟩
  · intro i hi j hj t hti matrix_linear_eq_lem_4026
    simp only [List.length_singleton] at hi hj
    omega
  · intro i hi hni
    simp only [List.length_singleton] at hi
    have matrix_linear_eq_zero_lem_1390 : i = 0 := by omega
    subst matrix_linear_eq_zero_lem_1390
    have := h2 0 witt_subspace_eq_zero_lem_174 hni
    simpa using this
  · intro i hi t ht
    simp only [List.length_singleton] at hi
    have matrix_linear_eq_zero_lem_1390 : i = 0 := by omega
    subst matrix_linear_eq_zero_lem_1390
    have := h3 0 witt_subspace_eq_zero_lem_174 t ht
    simpa using this

theorem SchemesCurvesNs108.coreArithmeticDef_16 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {D : X.IdealSheafData} {L : List X.IdealSheafData}
    (h : SchemesCurvesNs108 p (D :: L)) : SchemesCurvesNs108 p [D] := by
  refine ⟨?_, fun x => (h.2 x).coreArithmeticDef_16⟩
  intro D' hD'
  simp only [List.mem_singleton] at hD'
  subst hD'
  exact h.1 D' (by simp)

end SchemesCurvesNs936
