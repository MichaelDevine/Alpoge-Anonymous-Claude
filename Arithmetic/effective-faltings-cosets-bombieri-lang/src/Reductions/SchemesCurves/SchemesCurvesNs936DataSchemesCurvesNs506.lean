import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart8
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdeal74
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart8
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

structure SchemesCurvesNs506 {X' X : Scheme.{u}} (g : X' ⟶ X)
    (t : SchemesCurvesNs174 X') (s : SchemesCurvesNs174 X) where
  comp : ∀ i : ℕ, i ≤ t.length → (t.IsAbsEqPred4 i ⟶ s.IsAbsEqPred4 i)
  comp_zero : comp 0 (Nat.zero_le _) ≫ s.isoZero.hom = t.isoZero.hom ≫ g
  pullback : ∀ i : ℕ, ∀ hi : i < t.length,
    IsPullback (comp (i + 1) hi) (t.schemesCurvesDef_78 i) (s.schemesCurvesDef_78 i) (comp i hi.le)
  length_eq : t.length = s.length
  center_eq : ∀ i : ℕ, ∀ hi : i < t.length,
    t.center i = (s.center i).comap (comp i hi.le)

namespace SchemesCurvesNs506

variable {X' X : Scheme.{u}} {g : X' ⟶ X} {t : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X}

theorem schemes_curves_eq_lem_1760 (D : SchemesCurvesNs506 g t s) : SchemesCurvesNs138 g t s :=
  ⟨D.length_eq, D.comp, D.comp_zero, D.pullback, D.center_eq⟩

theorem schemes_curves_eq_lem_1544 (D : SchemesCurvesNs506 g t s) :
    D.comp 0 (Nat.zero_le _) = t.isoZero.hom ≫ g ≫ s.isoZero.inv := by
  rw [← Category.assoc, ← D.comp_zero, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem schemes_curves_prop_of_scheme_lem_280 {W₁ W₂ W₃ h_scheme_hyp_58 : Scheme.{u}}
    {fst : W₁ ⟶ W₂} {snd : W₁ ⟶ W₃} {f : W₂ ⟶ h_scheme_hyp_58} {gg : W₃ ⟶ h_scheme_hyp_58}
    (sq : IsPullback fst snd f gg) (hf : AlgebraicGeometry.Flat f) :
    AlgebraicGeometry.Flat snd :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Flat) sq hf

theorem schemes_curves_prop_lem_264 [AlgebraicGeometry.Flat g] (D : SchemesCurvesNs506 g t s)
    (i : ℕ) (hi : i ≤ t.length) : AlgebraicGeometry.Flat (D.comp i hi) := by
  revert hi
  induction i with
  | zero =>
      intro hi
      have sq : IsPullback t.isoZero.hom (D.comp 0 hi) g s.isoZero.hom :=
        IsPullback.of_horiz_isIso ⟨D.comp_zero.symm⟩
      exact schemes_curves_prop_of_scheme_lem_280 sq inferInstance
  | succ j ih =>
      intro hi
      have hjl : j < t.length := hi
      exact schemes_curves_prop_of_scheme_lem_280 (D.pullback j hjl).flip (ih hjl.le)

theorem surj_prop_lem [AlgebraicGeometry.Flat g] [AlgebraicGeometry.Surjective g]
    (D : SchemesCurvesNs506 g t s) (i : ℕ) (hi : i ≤ t.length) :
    AlgebraicGeometry.Surjective (D.comp i hi) :=
  (schemes_curves_prop_of_surj_lem_18 g t s t.length D.comp D.comp_zero D.pullback i hi).2

end SchemesCurvesNs506

noncomputable def SchemesCurvesNs138.schemeDef_22 {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X} (h : SchemesCurvesNs138 g t s) :
    SchemesCurvesNs506 g t s where
  comp := h.2.choose
  comp_zero := h.2.choose_spec.1
  pullback := h.2.choose_spec.2.1
  length_eq := h.schemes_curves_eq_of_supp_scheme_lem
  center_eq := h.2.choose_spec.2.2

theorem SchemesCurvesDataNs.schemes_curves_le_of_ideal_scheme_lem_50 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (t : SchemesCurvesDataNs p I m E) {i : ℕ} (hi : i ≤ t.length) :
    i ≤ t.schemesCurvesDef_138.toSchemesCurvesNs174.length := by
  rw [SchemesCurvesDataNs.schemes_curves_eq_lem_406, SchemesCurvesNs430.schemes_curves_eq_lem_1652]
  exact hi

theorem SchemesCurvesDataNs.schemes_curves_lt_of_ideal_scheme_lem_12 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (t : SchemesCurvesDataNs p I m E) {i : ℕ} (hi : i < t.length) :
    i < t.schemesCurvesDef_138.toSchemesCurvesNs174.length := by
  rw [SchemesCurvesDataNs.schemes_curves_eq_lem_406, SchemesCurvesNs430.schemes_curves_eq_lem_1652]
  exact hi

section Data

variable {k : Type u} [Field k] {X' X : Scheme.{u}} {q : X' ⟶ Spec (CommRingCat.of k)}
  {g : X' ⟶ X} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {d : SchemesCurvesNs430 X}

def SchemesCurvesDataNs.schemesCurvesDef_724
    (t : SchemesCurvesDataNs q (I.comap g) m (E.map fun A => A.comap g))
    (D : SchemesCurvesNs506 g t.schemesCurvesDef_138.toSchemesCurvesNs174 d.schemesCurvesDef_28)
    (i : ℕ) (hi : i ≤ t.length) : t.obj i ⟶ d.obj i :=
  D.comp i (t.schemes_curves_le_of_ideal_scheme_lem_50 hi)

theorem SchemesCurvesDataNs.schemes_curves_eq_lem_1156
    (t : SchemesCurvesDataNs q (I.comap g) m (E.map fun A => A.comap g))
    (D : SchemesCurvesNs506 g t.schemesCurvesDef_138.toSchemesCurvesNs174 d.schemesCurvesDef_28)
    (i : ℕ) (hi : i ≤ t.length) :
    t.schemesCurvesDef_724 D i hi = D.comp i (t.schemes_curves_le_of_ideal_scheme_lem_50 hi) := rfl

theorem SchemesCurvesDataNs.schemes_curves_eq_lem_3230
    (t : SchemesCurvesDataNs q (I.comap g) m (E.map fun A => A.comap g))
    (D : SchemesCurvesNs506 g t.schemesCurvesDef_138.toSchemesCurvesNs174 d.schemesCurvesDef_28) :
    t.schemesCurvesDef_724 D 0 (Nat.zero_le _) ≫ d.isoZero.hom = t.isoZero.hom ≫ g :=
  D.comp_zero

theorem SchemesCurvesDataNs.schemes_curves_prop_lem_1226 [AlgebraicGeometry.Flat g]
    (t : SchemesCurvesDataNs q (I.comap g) m (E.map fun A => A.comap g))
    (D : SchemesCurvesNs506 g t.schemesCurvesDef_138.toSchemesCurvesNs174 d.schemesCurvesDef_28)
    (i : ℕ) (hi : i ≤ t.length) : AlgebraicGeometry.Flat (t.schemesCurvesDef_724 D i hi) := by
  rw [SchemesCurvesDataNs.schemes_curves_eq_lem_1156]
  exact D.schemes_curves_prop_lem_264 i (t.schemes_curves_le_of_ideal_scheme_lem_50 hi)

theorem SchemesCurvesDataNs.surj_prop_lem_32 [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.Surjective g]
    (t : SchemesCurvesDataNs q (I.comap g) m (E.map fun A => A.comap g))
    (D : SchemesCurvesNs506 g t.schemesCurvesDef_138.toSchemesCurvesNs174 d.schemesCurvesDef_28)
    (i : ℕ) (hi : i ≤ t.length) : AlgebraicGeometry.Surjective (t.schemesCurvesDef_724 D i hi) := by
  rw [SchemesCurvesDataNs.schemes_curves_eq_lem_1156]
  exact D.surj_prop_lem i (t.schemes_curves_le_of_ideal_scheme_lem_50 hi)

theorem SchemesCurvesDataNs.schemes_curves_eq_lem_4058
    (t : SchemesCurvesDataNs q (I.comap g) m (E.map fun A => A.comap g))
    (D : SchemesCurvesNs506 g t.schemesCurvesDef_138.toSchemesCurvesNs174 d.schemesCurvesDef_28) :
    t.length = d.length := by
  have h := D.length_eq
  rw [SchemesCurvesDataNs.schemes_curves_eq_lem_406] at h
  simpa only [SchemesCurvesNs430.schemes_curves_eq_lem_1652] using h

theorem SchemesCurvesDataNs.schemes_curves_le_lem_108
    (t : SchemesCurvesDataNs q (I.comap g) m (E.map fun A => A.comap g))
    (D : SchemesCurvesNs506 g t.schemesCurvesDef_138.toSchemesCurvesNs174 d.schemesCurvesDef_28)
    (i : ℕ) (hi : i < t.length) :
    IsPullback (t.schemesCurvesDef_724 D (i + 1) (show i + 1 ≤ t.length from hi)) (t.map i) (d.map i)
      (t.schemesCurvesDef_724 D i hi.le) := by
  have h := D.pullback i (t.schemes_curves_lt_of_ideal_scheme_lem_12 hi)
  rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2978, SchemesCurvesNs430.schemes_curves_eq_lem_3706] at h
  exact h

theorem SchemesCurvesDataNs.schemes_curves_le_lem_426
    (t : SchemesCurvesDataNs q (I.comap g) m (E.map fun A => A.comap g))
    (D : SchemesCurvesNs506 g t.schemesCurvesDef_138.toSchemesCurvesNs174 d.schemesCurvesDef_28)
    (i : ℕ) (hi : i < t.length) :
    t.schemesCurvesDef_724 D (i + 1) (show i + 1 ≤ t.length from hi) ≫ d.map i =
      t.map i ≫ t.schemesCurvesDef_724 D i hi.le :=
  (t.schemes_curves_le_lem_108 D i hi).w

theorem SchemesCurvesDataNs.schemes_curves_eq_lem_1042
    (t : SchemesCurvesDataNs q (I.comap g) m (E.map fun A => A.comap g))
    (D : SchemesCurvesNs506 g t.schemesCurvesDef_138.toSchemesCurvesNs174 d.schemesCurvesDef_28)
    (i : ℕ) (hi : i < t.length) :
    t.center i = (d.center i).comap (t.schemesCurvesDef_724 D i hi.le) :=
  D.center_eq i (t.schemes_curves_lt_of_ideal_scheme_lem_12 hi)

theorem SchemesCurvesDataNs.schemes_curves_le_lem_162
    (t : SchemesCurvesDataNs q (I.comap g) m (E.map fun A => A.comap g))
    (D : SchemesCurvesNs506 g t.schemesCurvesDef_138.toSchemesCurvesNs174 d.schemesCurvesDef_28)
    (i : ℕ) (hi : i < t.length) :
    idealIdealSchemeDef_24 (t.map i) (t.center i) =
      (idealIdealSchemeDef_24 (d.map i) (d.center i)).comap
        (t.schemesCurvesDef_724 D (i + 1) (show i + 1 ≤ t.length from hi)) := by
  have hc : t.center i = (d.center i).comap (t.schemesCurvesDef_724 D i hi.le) := t.schemes_curves_eq_lem_1042 D i hi
  have hsq : t.schemesCurvesDef_724 D (i + 1) (show i + 1 ≤ t.length from hi) ≫ d.map i =
      t.map i ≫ t.schemesCurvesDef_724 D i hi.le := t.schemes_curves_le_lem_426 D i hi
  rw [schemes_curves_eq_of_ideal_scheme_lem_404, schemes_curves_eq_of_ideal_scheme_lem_404, hc, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, hsq]

theorem SchemesCurvesDataNs.schemes_curves_eq_of_ideal_lem_170
    (t : SchemesCurvesDataNs q (I.comap g) m (E.map fun A => A.comap g))
    (D : SchemesCurvesNs506 g t.schemesCurvesDef_138.toSchemesCurvesNs174 d.schemesCurvesDef_28)
    (log_height_le_lem_26 : ∀ i < d.length, ∃ B : (d.obj (i + 1)).IdealSheafData,
      idealIdealSchemeDef_24 (d.map i) (d.center i) ^ m * B =
        (d.idealAbsDef_8 I m i).comap (d.map i))
    (i : ℕ) (hi : i ≤ t.length) :
    t.ideal i = (d.idealAbsDef_8 I m i).comap (t.schemesCurvesDef_724 D i hi) := by
  revert hi
  induction i with
  | zero =>
      intro hi
      have h0 : t.schemesCurvesDef_724 D 0 hi ≫ d.isoZero.hom = t.isoZero.hom ≫ g := t.schemes_curves_eq_lem_3230 D
      rw [t.matrix_linear_eq_zero_of_mvpoly_poly_lem_48, d.schemes_curves_eq_of_ideal_scheme_lem_1130 I m, ← Scheme.IdealSheafData.comap_comp,
        ← Scheme.IdealSheafData.comap_comp, h0]
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have h_lt_hyp_170 : j < d.length := by
        have hlen := t.schemes_curves_eq_lem_4058 D
        omega
      have hct : idealIdealSchemeDef_24 (d.map j) (d.center j) ^ m * d.idealAbsDef_8 I m (j + 1) =
          (d.idealAbsDef_8 I m j).comap (d.map j) :=
        d.schemes_curves_eq_of_ideal_scheme_lem_278 I m j (log_height_le_lem_26 j h_lt_hyp_170)
      have h_step_hyp_41356 : idealIdealSchemeDef_24 (t.map j) (t.center j) =
          (idealIdealSchemeDef_24 (d.map j) (d.center j)).comap (t.schemesCurvesDef_724 D (j + 1) hi) :=
        t.schemes_curves_le_lem_162 D j hj
      have hcomp : t.schemesCurvesDef_724 D (j + 1) hi ≫ d.map j = t.map j ≫ t.schemesCurvesDef_724 D j hj.le :=
        t.schemes_curves_le_lem_426 D j hj
      have h_eq_hyp_6674 : t.ideal j = (d.idealAbsDef_8 I m j).comap (t.schemesCurvesDef_724 D j hj.le) := ih hj.le
      have hsucc : idealIdealSchemeDef_24 (t.map j) (t.center j) ^ m * t.ideal (j + 1) =
          (t.ideal j).comap (t.map j) := t.prop_fld_1732 j hj
      have main : idealIdealSchemeDef_24 (t.map j) (t.center j) ^ m *
          (d.idealAbsDef_8 I m (j + 1)).comap (t.schemesCurvesDef_724 D (j + 1) hi) =
          idealIdealSchemeDef_24 (t.map j) (t.center j) ^ m * t.ideal (j + 1) := by
        rw [hsucc, h_eq_hyp_6674, h_step_hyp_41356, ← Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36,
          ← Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502, hct, ← Scheme.IdealSheafData.comap_comp,
          ← Scheme.IdealSheafData.comap_comp, hcomp]
      exact (((schemes_curves_prop_of_ideal_scheme_lem_522
        (t.prop_fld_1030 j hj)).pow m).schemes_curves_eq_of_ideal_lem_188 main).symm

theorem SchemesCurvesDataNs.schemes_curves_eq_lem_1220 [AlgebraicGeometry.Flat g]
    (t : SchemesCurvesDataNs q (I.comap g) m (E.map fun A => A.comap g))
    (D : SchemesCurvesNs506 g t.schemesCurvesDef_138.toSchemesCurvesNs174 d.schemesCurvesDef_28)
    (h_tot_deg_le_hyp_6 : ∀ i ≤ d.length, IsLocallyNoetherian (d.obj i))
    (h_step_hyp_47464 : ∀ i ≤ t.length, IsLocallyNoetherian (t.obj i))
    (i : ℕ) (hi : i ≤ t.length) :
    t.boundary i = (d.idealAbsDef_24 E i).map (fun A => A.comap (t.schemesCurvesDef_724 D i hi)) := by
  revert hi
  induction i with
  | zero =>
      intro hi
      have h0 : t.schemesCurvesDef_724 D 0 hi ≫ d.isoZero.hom = t.isoZero.hom ≫ g := t.schemes_curves_eq_lem_3230 D
      have key : ∀ A : X.IdealSheafData,
          (A.comap g).comap t.isoZero.hom =
            (A.comap d.isoZero.hom).comap (t.schemesCurvesDef_724 D 0 hi) := by
        intro A
        rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, h0]
      rw [SchemesCurvesDataNs.boundary_zero, SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_462]
      simp only [List.map_map, Function.comp_def, key]
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have hlen : t.length = d.length := t.schemes_curves_eq_lem_4058 D
      have h_lt_hyp_170 : j < d.length := by omega
      have : IsLocallyNoetherian (d.obj (j + 1)) := h_tot_deg_le_hyp_6 (j + 1) h_lt_hyp_170
      have : IsLocallyNoetherian (t.obj (j + 1)) := h_step_hyp_47464 (j + 1) hi
      have : AlgebraicGeometry.Flat (t.schemesCurvesDef_724 D j hj.le) := t.schemes_curves_prop_lem_1226 D j hj.le
      have hst : ∀ A : (d.obj j).IdealSheafData,
          idealIdealSchemeDef_4 (t.map j) (t.center j) (A.comap (t.schemesCurvesDef_724 D j hj.le)) =
            (idealIdealSchemeDef_4 (d.map j) (d.center j) A).comap (t.schemesCurvesDef_724 D (j + 1) hi) := by
        intro A
        have h := schemes_curves_eq_of_ideal_scheme_lem_794 (d.map j)
          (t.schemesCurvesDef_724 D j hj.le) (t.map j) (t.schemesCurvesDef_724 D (j + 1) hi)
          (t.schemes_curves_le_lem_108 D j hj) (d.center j) A (d.prop_fld_1030 j h_lt_hyp_170)
        rw [h, t.schemes_curves_eq_lem_1042 D j hj]
      have h_step_hyp_41356 : idealIdealSchemeDef_24 (t.map j) (t.center j) =
          (idealIdealSchemeDef_24 (d.map j) (d.center j)).comap (t.schemesCurvesDef_724 D (j + 1) hi) :=
        t.schemes_curves_le_lem_162 D j hj
      rw [t.prop_fld_34 j hj, ih hj.le, d.schemes_curves_eq_of_ideal_scheme_lem_144 E j]
      simp only [List.map_append, List.map_map, List.map_cons, List.map_nil,
        Function.comp_def, hst, h_step_hyp_41356]

end Data

end SchemesCurvesNs936

end
