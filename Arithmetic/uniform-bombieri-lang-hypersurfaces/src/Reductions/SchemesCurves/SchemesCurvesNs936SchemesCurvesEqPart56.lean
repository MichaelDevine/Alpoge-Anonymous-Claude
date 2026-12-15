import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves760
import Reductions.SchemesCurves.SchemesCurvesNs936Ideal126
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart80
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_eq_lem_2040 {α : Type*} (j : ℕ) (a b : α) (t₁ t₂ : List α)
    (h : List.take (j + 1) (a :: t₁) = List.take (j + 1) (b :: t₂)) :
    a = b ∧ List.take j t₁ = List.take j t₂ :=
  Eq.mp (List.cons.injEq a (List.take j t₁) b (List.take j t₂)) h

private theorem schemes_curves_lt_lem_36 {α : Type*} :
    ∀ (j : ℕ) (l₁ l₂ : List α), List.take (j + 1) l₁ = List.take (j + 1) l₂ →
      ∀ (h₁ : j < l₁.length) (h₂ : j < l₂.length), l₁.get ⟨j, h₁⟩ = l₂.get ⟨j, h₂⟩ := by
  intro j
  induction j with
  | zero =>
    intro l₁ l₂ h_step_hyp_61534 h₁ h₂
    cases l₁ with
    | nil => exact absurd h₁ (Nat.not_lt_zero 0)
    | cons a t₁ =>
      cases l₂ with
      | nil => exact absurd h₂ (Nat.not_lt_zero 0)
      | cons b t₂ => exact (schemes_curves_eq_lem_2040 0 a b t₁ t₂ h_step_hyp_61534).1
  | succ j ih =>
    intro l₁ l₂ h_step_hyp_61534 h₁ h₂
    cases l₁ with
    | nil => exact absurd h₁ (Nat.not_lt_zero (j + 1))
    | cons a t₁ =>
      cases l₂ with
      | nil => exact absurd h₂ (Nat.not_lt_zero (j + 1))
      | cons b t₂ =>
        exact ih t₁ t₂ (schemes_curves_eq_lem_2040 (j + 1) a b t₁ t₂ h_step_hyp_61534).2
          (Nat.lt_of_succ_lt_succ h₁) (Nat.lt_of_succ_lt_succ h₂)

theorem schemes_curves_eq_lem_1070 {α : Type*} (l₁ l₂ : List α) (j : ℕ)
    (h_step_hyp_61534 : List.take (j + 1) l₁ = List.take (j + 1) l₂)
    (h₁ : j < l₁.length) (h₂ : j < l₂.length) :
    l₁.get ⟨j, h₁⟩ = l₂.get ⟨j, h₂⟩ :=
  schemes_curves_lt_lem_36 j l₁ l₂ h_step_hyp_61534 h₁ h₂

private theorem schemes_curves_eq_of_ideal_scheme_lem_6 {X Y : Scheme.{u}} (f : Y ⟶ X)
    (l : List X.IdealSheafData) :
    SchemesCurvesNs932.idealSchemeIdealDef (l.map fun D => D.comap f) =
      SchemesCurvesNs932.idealSchemeIdealDef ((SchemesCurvesNs932.idealSchemeIdealDef l).map fun D => D.comap f) := by
  unfold SchemesCurvesNs932.idealSchemeIdealDef
  induction l with
  | nil => simp
  | cons D l ih =>
    by_cases hD : D = ⊤
    · subst hD
      simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_top, ih]
    · simp [List.filter_cons, hD, ih]

theorem SchemesCurvesNs932.SchemesCurvesNs256.tensorLiouvilleDef_10 {X Y : Scheme.{u}} (f : Y ⟶ X)
    {E E' : List X.IdealSheafData} (h : SchemesCurvesNs932.SchemesCurvesNs256 E E') :
    SchemesCurvesNs932.SchemesCurvesNs256 (E.map fun D => D.comap f) (E'.map fun D => D.comap f) := by
  rw [SchemesCurvesNs932.schemes_curves_iff_of_ideal_scheme_lem_14] at h ⊢
  rw [schemes_curves_eq_of_ideal_scheme_lem_6 f E, schemes_curves_eq_of_ideal_scheme_lem_6 f E', h]

private theorem schemes_curves_eq_of_ideal_scheme_lem_876 {X : Scheme.{u}} {a : X.IdealSheafData}
    {s t : List X.IdealSheafData}
    (h : SchemesCurvesNs932.idealSchemeIdealDef s = SchemesCurvesNs932.idealSchemeIdealDef t) :
    SchemesCurvesNs932.idealSchemeIdealDef (a :: s) = SchemesCurvesNs932.idealSchemeIdealDef (a :: t) := by
  simp only [SchemesCurvesNs932.idealSchemeIdealDef] at h
  simp only [SchemesCurvesNs932.idealSchemeIdealDef]
  rw [List.filter_cons, List.filter_cons, h]

private theorem schemes_curves_eq_of_ideal_scheme_lem_758 {X : Scheme.{u}} {a : X.IdealSheafData}
    {s t : List X.IdealSheafData}
    (h : SchemesCurvesNs932.idealSchemeIdealDef (a :: s) = SchemesCurvesNs932.idealSchemeIdealDef (a :: t)) :
    SchemesCurvesNs932.idealSchemeIdealDef s = SchemesCurvesNs932.idealSchemeIdealDef t := by
  simp only [SchemesCurvesNs932.idealSchemeIdealDef] at h
  simp only [SchemesCurvesNs932.idealSchemeIdealDef]
  rw [List.filter_cons, List.filter_cons] at h
  split_ifs at h with hp
  · simpa using h
  · exact h

private theorem ideal_eq_of_scheme_lem_122 {X : Scheme.{u}} (j : ℕ) :
    ∀ E E' : List X.IdealSheafData,
      SchemesCurvesNs932.idealSchemeIdealDef E = SchemesCurvesNs932.idealSchemeIdealDef E' →
      List.take (j + 1) E = List.take (j + 1) E' →
      SchemesCurvesNs932.idealSchemeIdealDef (E.eraseIdx j) = SchemesCurvesNs932.idealSchemeIdealDef (E'.eraseIdx j) := by
  induction j with
  | zero =>
    intro E E' h h_step_hyp_61534
    cases E with
    | nil =>
      cases E' with
      | nil => rfl
      | cons b t => simp at h_step_hyp_61534
    | cons a s =>
      cases E' with
      | nil => simp at h_step_hyp_61534
      | cons b t =>
        rw [List.take_succ_cons, List.take_succ_cons, List.cons.injEq] at h_step_hyp_61534
        obtain ⟨hab, -⟩ := h_step_hyp_61534
        subst hab
        exact schemes_curves_eq_of_ideal_scheme_lem_758 h
  | succ j ih =>
    intro E E' h h_step_hyp_61534
    cases E with
    | nil =>
      cases E' with
      | nil => rfl
      | cons b t => simp at h_step_hyp_61534
    | cons a s =>
      cases E' with
      | nil => simp at h_step_hyp_61534
      | cons b t =>
        rw [List.take_succ_cons, List.take_succ_cons, List.cons.injEq] at h_step_hyp_61534
        obtain ⟨hab, core_arithmetic_prop_lem_1342⟩ := h_step_hyp_61534
        subst hab
        exact schemes_curves_eq_of_ideal_scheme_lem_876 (ih s t (schemes_curves_eq_of_ideal_scheme_lem_758 h) core_arithmetic_prop_lem_1342)

theorem SchemesCurvesNs932.SchemesCurvesNs256.schemes_curves_prop_of_ideal_scheme_lem_2 {X : Scheme.{u}} {E E' : List X.IdealSheafData}
    (h : SchemesCurvesNs932.SchemesCurvesNs256 E E') (j : ℕ)
    (h_step_hyp_61534 : List.take (j + 1) E = List.take (j + 1) E') :
    SchemesCurvesNs932.SchemesCurvesNs256 (E.eraseIdx j) (E'.eraseIdx j) :=
  (SchemesCurvesNs932.schemes_curves_iff_of_ideal_scheme_lem_14 _ _).2
    (ideal_eq_of_scheme_lem_122 j E E' ((SchemesCurvesNs932.schemes_curves_iff_of_ideal_scheme_lem_14 _ _).1 h) h_step_hyp_61534)

theorem surj_prop_of_scheme_lem_20 {X Y S S' : Scheme.{u}} (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X)
    (ψ : S' ⟶ S) [AlgebraicGeometry.Surjective φ] (hpb : IsPullback σ' ψ φ σ) :
    AlgebraicGeometry.Surjective ψ := by
  have hφ : AlgebraicGeometry.Surjective φ := inferInstance
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb hφ

namespace SchemesCurvesNs70

private theorem scheme_le_of_ideal_lem_6 {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h) :
    Scheme.Hom.ker D.subschemeι ≤ Scheme.Hom.ker (D'.subschemeι ≫ h) := by
  subst hD
  rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι, AlgebraicGeometry.Scheme.Hom.ker_comp,
    AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι]
  exact AlgebraicGeometry.Scheme.IdealSheafData.le_map_comap D h

private theorem ideal_eq_of_scheme_lem_42 {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h) :
    ∃ g : D'.subscheme ⟶ D.subscheme,
      g ≫ D.subschemeι = D'.subschemeι ≫ h ∧
        ∀ I₀ : X.IdealSheafData,
          (I₀.comap D.subschemeι).comap g = (I₀.comap h).comap D'.subschemeι := by
  have hsq : AlgebraicGeometry.IsClosedImmersion.lift D.subschemeι (D'.subschemeι ≫ h)
      (scheme_le_of_ideal_lem_6 h D D' hD) ≫ D.subschemeι = D'.subschemeι ≫ h :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac ..
  refine ⟨AlgebraicGeometry.IsClosedImmersion.lift D.subschemeι (D'.subschemeι ≫ h)
      (scheme_le_of_ideal_lem_6 h D D' hD), hsq, fun I₀ => ?_⟩
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hsq,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_comp]

def idealSchemeDef_86 {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData) (D' : Y.IdealSheafData)
    (hD : D' = D.comap h) : D'.subscheme ⟶ D.subscheme :=
  (ideal_eq_of_scheme_lem_42 h D D' hD).choose

theorem schemes_curves_eq_of_ideal_scheme_lem_878 {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h) :
    idealSchemeDef_86 h D D' hD ≫ D.subschemeι = D'.subschemeι ≫ h :=
  (ideal_eq_of_scheme_lem_42 h D D' hD).choose_spec.1

theorem schemes_curves_eq_of_ideal_scheme_lem_828 {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h) (I₀ : X.IdealSheafData) :
    (I₀.comap D.subschemeι).comap (idealSchemeDef_86 h D D' hD) = (I₀.comap h).comap D'.subschemeι :=
  (ideal_eq_of_scheme_lem_42 h D D' hD).choose_spec.2 I₀

private theorem schemes_curves_eq_of_ideal_scheme_lem_164 {X Y : Scheme.{u}} (h : Y ⟶ X)
    (D : X.IdealSheafData) (D' : Y.IdealSheafData) (hD : D' = D.comap h)
    (M : List X.IdealSheafData) :
    ((M.map fun I => I.comap h).map fun I => I.comap D'.subschemeι)
      = (M.map fun I => I.comap D.subschemeι).map fun I => I.comap (idealSchemeDef_86 h D D' hD) := by
  induction M with
  | nil => rfl
  | cons I t ih =>
    simp only [List.map_cons]
    rw [schemes_curves_eq_of_ideal_scheme_lem_828 h D D' hD I, ih]

theorem schemes_curves_eq_of_ideal_scheme_lem_820 {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h) (M : List X.IdealSheafData)
    (M' : List Y.IdealSheafData)
    (hM : SchemesCurvesNs932.SchemesCurvesNs256 M' (M.map fun I => I.comap h)) :
    SchemesCurvesNs932.SchemesCurvesNs256 (M'.map fun I => I.comap D'.subschemeι)
      ((M.map fun I => I.comap D.subschemeι).map fun I => I.comap (idealSchemeDef_86 h D D' hD)) := by
  rw [← schemes_curves_eq_of_ideal_scheme_lem_164 h D D' hD M]
  exact hM.tensorLiouvilleDef_10 D'.subschemeι

def idealIdealSchemeDef_36 {X : Scheme.{u}} (I : X.IdealSheafData) (m : ℕ) (D : X.IdealSheafData) :
    X.IdealSheafData :=
  @dite X.IdealSheafData
    (IsOpen {x : ↥D.subscheme | connectedComponent x ⊆ ⇑D.subschemeι ⁻¹' IsIdealAbsIdealIffPred2 I m})
    (Classical.propDecidable _)
    (fun complex_analytic_eq_lem_858 =>
      Scheme.Hom.ker
        (Scheme.Opens.ι
            ({ carrier := {x : ↥D.subscheme |
                  connectedComponent x ⊆ ⇑D.subschemeι ⁻¹' IsIdealAbsIdealIffPred2 I m},
                is_open' := complex_analytic_eq_lem_858 } : D.subscheme.Opens) ≫
          D.subschemeι))
    (fun _ => ⊤)

theorem schemes_curves_eq_lem_3634 (T : SchemesCurvesNs932.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    idealDef_124 T j hj = idealIdealSchemeDef_36 T.ideal T.mult (T.boundary.get ⟨j, hj⟩) := by
  unfold idealIdealSchemeDef_36
  split_ifs with h
  · exact abs_scheme_subset_lem_2 T j hj h
  · exact schemes_curves_eq_of_abs_lem T j hj h

structure SchemeIdealSurjStruct : Prop where
  comap_ne_top : ∀ (X Y : Scheme.{u}) (h : Y ⟶ X) [AlgebraicGeometry.Surjective h]
    (Z : X.IdealSheafData), Z ≠ ⊤ → Z.comap h ≠ ⊤
  schemes_curves_eq_of_ideal_scheme_lem_246 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.schemesCurvesDef_52 = q →
      ∀ m : ℕ, IsIdealAbsIdealIffPred2 (T.ideal.comap h) m = ⇑h ⁻¹' IsIdealAbsIdealIffPred2 T.ideal m
  schemes_curves_prop_of_ideal_scheme_lem_528 : ∀ (X Y : Scheme.{u}) (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h),
      IsPullback (idealSchemeDef_86 h D D' hD) D'.subschemeι D.subschemeι h
  schemes_curves_prop_of_scheme_lem_814 : ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X)
    (ψ : S' ⟶ S), IsPullback σ' ψ φ σ → AlgebraicGeometry.Smooth φ → AlgebraicGeometry.Smooth ψ
  prop_fld_832 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.schemesCurvesDef_52 = q →
      ∀ (E' : List Y.IdealSheafData),
        SchemesCurvesNs932.SchemesCurvesNs256 (T.schemeDef_36 Y q h).boundary E' →
        ∀ (j : ℕ) (hj : j < T.boundary.length) (h_le_hyp_9772 : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.schemeDef_36 Y q h).boundary →
          ((T.schemeDef_36 Y q h).idealDef_138 E').CoreArithmeticModelNs →
          T.IsSchemesCurvesIffPred20 →
          idealDef_124 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772 = (idealDef_124 T j hj).comap h →
            idealDef_6 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772 =
              (idealDef_6 T j hj).comap h
  prop_fld_778 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.schemesCurvesDef_52 = q →
      ∀ (E' : List Y.IdealSheafData),
        SchemesCurvesNs932.SchemesCurvesNs256 (T.schemeDef_36 Y q h).boundary E' →
        ∀ (j : ℕ) (hj : j < T.boundary.length) (h_le_hyp_9772 : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.schemeDef_36 Y q h).boundary →
          ((T.schemeDef_36 Y q h).idealDef_138 E').CoreArithmeticModelNs →
          T.IsSchemesCurvesIffPred20 →
          idealDef_124 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772 = (idealDef_124 T j hj).comap h →
            SchemesCurvesNs932.SchemesCurvesNs256
              (List.take (E'.length - 1)
                ((idealDef_294 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772).eraseIdx j))
              (List.map (fun D => D.comap h)
                (List.take (T.boundary.length - 1) ((idealDef_294 T j hj).eraseIdx j)))
  prop_fld_1108 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.schemesCurvesDef_52 = q →
      ∀ (E' : List Y.IdealSheafData),
        SchemesCurvesNs932.SchemesCurvesNs256 (T.schemeDef_36 Y q h).boundary E' →
        ∀ (j : ℕ) (hj : j < T.boundary.length) (h_le_hyp_9772 : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.schemeDef_36 Y q h).boundary →
          ((T.schemeDef_36 Y q h).idealDef_138 E').CoreArithmeticModelNs →
            idealDef_124 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772 = (idealDef_124 T j hj).comap h

def idealSchemeDef_4 (T : SchemesCurvesNs932.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData) (Y : Scheme.{u})
    (h : Y ⟶ T.scheme) (D' : Y.IdealSheafData) (hD : D' = (T.boundary.get ⟨j, hj⟩).comap h) :
    D'.subscheme ⟶ (idealDef_18 T j hj I₀ E₀).scheme :=
  idealSchemeDef_86 h (T.boundary.get ⟨j, hj⟩) D' hD

theorem schemes_curves_prop_of_ideal_scheme_lem_212 (hbc : SchemeIdealSurjStruct.{u}) (T : SchemesCurvesNs932.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData) (Y : Scheme.{u}) (h : Y ⟶ T.scheme)
    (D' : Y.IdealSheafData) (hD : D' = (T.boundary.get ⟨j, hj⟩).comap h) :
    IsPullback (idealSchemeDef_4 T j hj I₀ E₀ Y h D' hD) D'.subschemeι
      (T.boundary.get ⟨j, hj⟩).subschemeι h :=
  hbc.schemes_curves_prop_of_ideal_scheme_lem_528 _ _ h _ D' hD

theorem schemes_curves_eq_of_ideal_scheme_lem_102 (T : SchemesCurvesNs932.{u}) (j : ℕ) (hj : j < T.boundary.length) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData)
    (h_le_hyp_9772 : j < E'.length)
    (h_step_hyp_61534 : List.take (j + 1) E' = List.take (j + 1) (T.schemeDef_36 Y q h).boundary) :
    E'.get ⟨j, h_le_hyp_9772⟩ = (T.boundary.get ⟨j, hj⟩).comap h := by
  have hb : (T.schemeDef_36 Y q h).boundary = List.map (fun D => D.comap h) T.boundary :=
    SchemesCurvesNs932.schemes_curves_eq_of_scheme_lem_1166 T Y q h
  have h_step_hyp_15504 : List.take (j + 1) E' =
      List.take (j + 1) (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary) := by
    rw [h_step_hyp_61534, hb]
    rfl
  have hlen : j < (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary).length := by
    simpa using hj
  rw [schemes_curves_eq_lem_1070 E'
    (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary) j h_step_hyp_15504 h_le_hyp_9772 hlen]
  simp

private theorem schemes_curves_eq_of_ideal_scheme_lem_1074 {X : Scheme.{u}} (I : X.IdealSheafData) (m : ℕ)
    {D D' : X.IdealSheafData} (hD : D = D') :
    idealIdealSchemeDef_36 I m D = idealIdealSchemeDef_36 I m D' := by
  rw [hD]

theorem schemes_curves_eq_of_ideal_scheme_lem_1020 (T : SchemesCurvesNs932.{u}) (j : ℕ) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData)
    (h_le_hyp_9772 : j < E'.length) (hj' : j < (T.schemeDef_36 Y q h).boundary.length)
    (h_step_hyp_61534 : List.take (j + 1) E' = List.take (j + 1) (T.schemeDef_36 Y q h).boundary) :
    idealDef_124 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772 =
      idealDef_124 (T.schemeDef_36 Y q h) j hj' := by
  have h_eq_hyp_5016 : E'.get ⟨j, h_le_hyp_9772⟩ = ((T.schemeDef_36 Y q h).boundary).get ⟨j, hj'⟩ :=
    schemes_curves_eq_lem_1070 E' ((T.schemeDef_36 Y q h).boundary) j h_step_hyp_61534 h_le_hyp_9772 hj'
  rw [schemes_curves_eq_lem_3634 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772,
    schemes_curves_eq_lem_3634 (T.schemeDef_36 Y q h) j hj']
  exact schemes_curves_eq_of_ideal_scheme_lem_1074 _ _ h_eq_hyp_5016

theorem schemes_curves_ne_of_ideal_surj_lem (hbc : SchemeIdealSurjStruct.{u}) {X Y : Scheme.{u}} (h : Y ⟶ X)
    [AlgebraicGeometry.Surjective h] (Z : X.IdealSheafData) (IsConvexMeasureExistsPred82 : Z ≠ ⊤) : Z.comap h ≠ ⊤ :=
  hbc.comap_ne_top _ _ h Z IsConvexMeasureExistsPred82

theorem schemes_curves_eq_of_ideal_scheme_lem_1042 (hbc : SchemeIdealSurjStruct.{u}) (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.schemesCurvesDef_52 = q) (E' : List Y.IdealSheafData)
    (m : ℕ) :
    IsIdealAbsIdealIffPred2 ((T.schemeDef_36 Y q h).idealDef_138 E').ideal m = ⇑h ⁻¹' IsIdealAbsIdealIffPred2 T.ideal m :=
  hbc.schemes_curves_eq_of_ideal_scheme_lem_246 T hV Y q h hq m

theorem schemes_curves_eq_of_ideal_scheme_lem_508 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData) :
    idealDef_126 ((T.schemeDef_36 Y q h).idealDef_138 E') = (idealDef_126 T).comap h := by
  have h1 : ((T.schemeDef_36 Y q h).idealDef_138 E').ideal = (T.schemeDef_36 Y q h).ideal :=
    SchemesCurvesNs932.schemes_curves_eq_of_ideal_lem_172 (T.schemeDef_36 Y q h) E'
  have h2 : (T.schemeDef_36 Y q h).ideal = T.ideal.comap h :=
    SchemesCurvesNs932.schemes_curves_eq_of_scheme_lem_952 T Y q h
  simp [idealDef_126, h1, h2]
  exact AlgebraicGeometry.Scheme.IdealSheafData.comap_id ..

private theorem schemes_curves_eq_lem_2474 {α : Type*} (l : List α) (j : ℕ) (hj : j < l.length) :
    List.take (l.length - 1) (l.eraseIdx j) = l.eraseIdx j := by
  refine List.take_of_length_le ?_
  have h2 := List.length_eraseIdx_add_one hj
  omega

theorem schemes_curves_prop_of_ideal_scheme_lem_564 (T : SchemesCurvesNs932.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    (E' : List Y.IdealSheafData)
    (h_step_hyp_35208 : SchemesCurvesNs932.SchemesCurvesNs256 (T.schemeDef_36 Y q h).boundary E')
    (h_step_hyp_61534 : List.take (j + 1) E' = List.take (j + 1) (T.schemeDef_36 Y q h).boundary)
    (h_le_hyp_9772 : j < E'.length) :
    SchemesCurvesNs932.SchemesCurvesNs256
      (List.take (E'.length - 1)
        ((idealDef_74 ((T.schemeDef_36 Y q h).idealDef_138 E')).eraseIdx j))
      (List.map (fun D => D.comap h)
        (List.take (T.boundary.length - 1) ((idealDef_74 T).eraseIdx j))) := by
  have hpb : List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary
      = ((T.schemeDef_36 Y q h).boundary : List Y.IdealSheafData) :=
    (SchemesCurvesNs932.schemes_curves_eq_of_scheme_lem_1166 T Y q h).symm
  have h_step_hyp_50662 : SchemesCurvesNs932.SchemesCurvesNs256
      (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary) E' :=
    (SchemesCurvesNs932.schemes_curves_iff_of_ideal_scheme_lem_14 _ _).2
      ((congrArg (fun l : List Y.IdealSheafData => SchemesCurvesNs932.idealSchemeIdealDef l) hpb).trans
        ((SchemesCurvesNs932.schemes_curves_iff_of_ideal_scheme_lem_14 _ _).1 h_step_hyp_35208))
  have h_step_hyp_15504 : List.take (j + 1) E'
      = List.take (j + 1) (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary) :=
    h_step_hyp_61534.trans (congrArg (fun l : List Y.IdealSheafData => List.take (j + 1) l) hpb.symm)
  have hmid : SchemesCurvesNs932.idealSchemeIdealDef (E'.eraseIdx j)
      = SchemesCurvesNs932.idealSchemeIdealDef
        ((List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary).eraseIdx j) :=
    (SchemesCurvesNs932.schemes_curves_iff_of_ideal_scheme_lem_14 _ _).1 (h_step_hyp_50662.symm.schemes_curves_prop_of_ideal_scheme_lem_2 j h_step_hyp_15504)
  have mvpoly_poly_coeff_eq_lem_106 : (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary).eraseIdx j
      = List.map (fun D : T.scheme.IdealSheafData => D.comap h) (T.boundary.eraseIdx j) :=
    List.eraseIdx_map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary j
  have h_ne_zero_hyp_1368 : ((idealDef_74 ((T.schemeDef_36 Y q h).idealDef_138 E')) : List Y.IdealSheafData)
      = E' :=
    (ideal_lt_lem_2 ((T.schemeDef_36 Y q h).idealDef_138 E')).trans
      (SchemesCurvesNs932.schemes_curves_eq_of_ideal_lem_486 (T.schemeDef_36 Y q h) E')
  have h_scheme_hyp_4 : List.take (E'.length - 1)
        (((idealDef_74 ((T.schemeDef_36 Y q h).idealDef_138 E')) :
          List Y.IdealSheafData).eraseIdx j)
      = E'.eraseIdx j :=
    (congrArg (fun l : List Y.IdealSheafData =>
        List.take (E'.length - 1) (l.eraseIdx j)) h_ne_zero_hyp_1368).trans
      (schemes_curves_eq_lem_2474 E' j h_le_hyp_9772)
  have h_step_hyp_50554 : List.take (T.boundary.length - 1) ((idealDef_74 T).eraseIdx j)
      = T.boundary.eraseIdx j :=
    (congrArg (fun l : List T.scheme.IdealSheafData =>
        List.take (T.boundary.length - 1) (l.eraseIdx j)) (ideal_lt_lem_2 T)).trans
      (schemes_curves_eq_lem_2474 T.boundary j hj)
  exact (SchemesCurvesNs932.schemes_curves_iff_of_ideal_scheme_lem_14 _ _).2
    (((congrArg (fun l : List Y.IdealSheafData => SchemesCurvesNs932.idealSchemeIdealDef l) h_scheme_hyp_4).trans
        (hmid.trans
          (congrArg (fun l : List Y.IdealSheafData => SchemesCurvesNs932.idealSchemeIdealDef l) mvpoly_poly_coeff_eq_lem_106))).trans
      (congrArg (fun l : List T.scheme.IdealSheafData =>
          SchemesCurvesNs932.idealSchemeIdealDef
            (List.map (fun D : T.scheme.IdealSheafData => D.comap h) l)) h_step_hyp_50554.symm))

theorem schemes_curves_prop_of_ideal_scheme_lem_404 (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_52744 : SchemesCurvesStruct208 hres schemes_curves_eq_lem_3704) (j : ℕ)
    (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    (hq : h ≫ T.schemesCurvesDef_52 = q) (E' : List Y.IdealSheafData)
    (h_step_hyp_61534 : List.take (j + 1) E' = List.take (j + 1) (T.schemeDef_36 Y q h).boundary)
    (hV' : (T.schemeDef_36 Y q h).CoreArithmeticModelNs) (hj : j < T.boundary.length) (h_le_hyp_9772 : j < E'.length)
    (hj' : j < (T.schemeDef_36 Y q h).boundary.length) :
    idealDef_124 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772 = (idealDef_124 T j hj).comap h :=
  (schemes_curves_eq_of_ideal_scheme_lem_1020 T j Y q h E' h_le_hyp_9772 hj' h_step_hyp_61534).trans
    (h_step_hyp_52744.prop_fld_798 T hV Y q h hq hV' j hj hj')

theorem schemes_curves_prop_of_ideal_scheme_lem_442 (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_52744 : SchemesCurvesStruct208 hres schemes_curves_eq_lem_3704) (j : ℕ)
    (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData)
    (hV' : ((T.schemeDef_36 Y q h).idealDef_138 E').CoreArithmeticModelNs) (hj : j < T.boundary.length)
    (h_le_hyp_9772 : j < E'.length)
    (heq : idealDef_124 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772 = (idealDef_124 T j hj).comap h) :
    SchemesCurvesNs742 (𝟙 Y) ((idealDef_124 T j hj).comap h) := by
  rw [← heq]
  exact h_step_hyp_52744.schemes_curves_prop_lem_1190 _ hV' j h_le_hyp_9772

private theorem schemes_curves_prop_lem_1258 (L : SchemesCurvesNs54.{u}) {S₁ S₂ : SchemesCurvesNs932.{u}}
    (hS : S₁ = S₂) : HEq (L S₁).toSchemesCurvesNs174 (L S₂).toSchemesCurvesNs174 := by
  cases hS
  exact HEq.refl _

private theorem schemes_curves_prop_of_scheme_lem_228 {X' X : Scheme.{u}} (φ : X' ⟶ X) (B : SchemesCurvesNs174 X)
    {B₁ B₂ : SchemesCurvesNs174 X'} (hB : HEq B₁ B₂) (h : SchemesCurvesNs138 φ B₁ B) :
    SchemesCurvesNs138 φ B₂ B := by
  have hB' : B₁ = B₂ := eq_of_heq hB
  rw [← hB']
  exact h

theorem schemes_curves_prop_of_scheme_lem_866 (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_52744 : SchemesCurvesStruct208 hres schemes_curves_eq_lem_3704) (n : ℕ)
    (L O : SchemesCurvesNs54.{u}) (hL : SchemesCurvesNs734 (fun d => d < n) L O) (j : ℕ)
    (hbc : SchemeIdealSurjStruct.{u}) (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (hdim : T.dim ≤ n)
    (hO : T.IsSchemesCurvesIffPred20) (h_step_hyp_40508 : T.IsSchemesCurvesPropPred64 hV.val_fld_6262)
    (hj : j < T.boundary.length) (hcs : (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    [AlgebraicGeometry.Surjective h] (hq : h ≫ T.schemesCurvesDef_52 = q) (E' : List Y.IdealSheafData)
    (h_step_hyp_35208 : SchemesCurvesNs932.SchemesCurvesNs256 (T.schemeDef_36 Y q h).boundary E')
    (h_step_hyp_61534 : List.take (j + 1) E' = List.take (j + 1) (T.schemeDef_36 Y q h).boundary)
    (hV' : ((T.schemeDef_36 Y q h).idealDef_138 E').CoreArithmeticModelNs)
    (h_le_hyp_68 : ((T.schemeDef_36 Y q h).idealDef_138 E').dim ≤ n)
    (h_eq_hyp_4800 : ((T.schemeDef_36 Y q h).idealDef_138 E').IsSchemesCurvesIffPred20)
    (h_eq_hyp_5752 : ((T.schemeDef_36 Y q h).idealDef_138 E').IsSchemesCurvesPropPred64 hV'.val_fld_6262)
    (h_le_hyp_9772 : j < E'.length)
    (hcs' : (IsIdealAbsIdealIffPred2 ((T.schemeDef_36 Y q h).idealDef_138 E').ideal T.mult).Nonempty)
    (IsConvexMeasureExistsPred82 : idealDef_124 T j hj = ⊤)
    (hZ' : idealDef_124 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772 = ⊤) :
    SchemesCurvesNs138
      (idealSchemeDef_4 T j hj (idealDef_126 T) (idealDef_74 T) Y h (E'.get ⟨j, h_le_hyp_9772⟩)
        (schemes_curves_eq_of_ideal_scheme_lem_102 T j hj Y q h E' h_le_hyp_9772 h_step_hyp_61534))
      (L (schemesCurvesDef_760 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772)).toSchemesCurvesNs174
      (L (schemesCurvesDef_760 T j hj)).toSchemesCurvesNs174 := by
  have hD : E'.get ⟨j, h_le_hyp_9772⟩ = (T.boundary.get ⟨j, hj⟩).comap h :=
    schemes_curves_eq_of_ideal_scheme_lem_102 T j hj Y q h E' h_le_hyp_9772 h_step_hyp_61534
  have hpb : IsPullback
      (idealSchemeDef_4 T j hj (idealDef_126 T) (idealDef_74 T) Y h (E'.get ⟨j, h_le_hyp_9772⟩) hD)
      (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι (T.boundary.get ⟨j, hj⟩).subschemeι h :=
    schemes_curves_prop_of_ideal_scheme_lem_212 hbc T j hj (idealDef_126 T) (idealDef_74 T) Y h
      (E'.get ⟨j, h_le_hyp_9772⟩) hD
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth
      (idealSchemeDef_4 T j hj (idealDef_126 T) (idealDef_74 T) Y h (E'.get ⟨j, h_le_hyp_9772⟩) hD) :=
    hbc.schemes_curves_prop_of_scheme_lem_814 T.scheme Y (T.boundary.get ⟨j, hj⟩).subscheme
      (E'.get ⟨j, h_le_hyp_9772⟩).subscheme (T.boundary.get ⟨j, hj⟩).subschemeι
      (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι h
      (idealSchemeDef_4 T j hj (idealDef_126 T) (idealDef_74 T) Y h (E'.get ⟨j, h_le_hyp_9772⟩) hD)
      hpb.flip inferInstance
  have hsj : AlgebraicGeometry.Surjective
      (idealSchemeDef_4 T j hj (idealDef_126 T) (idealDef_74 T) Y h (E'.get ⟨j, h_le_hyp_9772⟩) hD) :=
    surj_prop_of_scheme_lem_20 (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι h
      (idealSchemeDef_4 T j hj (idealDef_126 T) (idealDef_74 T) Y h (E'.get ⟨j, h_le_hyp_9772⟩) hD)
      hpb.flip
  have hq₀ : (idealSchemeDef_4 T j hj (idealDef_126 T) (idealDef_74 T) Y h
        (E'.get ⟨j, h_le_hyp_9772⟩) hD) ≫ (schemesCurvesDef_760 T j hj).schemesCurvesDef_52
      = (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ q := by
    have key : idealSchemeDef_86 h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_le_hyp_9772⟩) hD ≫
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52)
          = (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ q := by
      rw [← Category.assoc, schemes_curves_eq_of_ideal_scheme_lem_878, Category.assoc, hq]
    exact key
  have h_ideal_norm_ideal_le_hyp_10 : ((schemesCurvesDef_760 T j hj).ideal).comap
        (idealSchemeDef_4 T j hj (idealDef_126 T) (idealDef_74 T) Y h (E'.get ⟨j, h_le_hyp_9772⟩) hD)
      = (idealDef_126 ((T.schemeDef_36 Y q h).idealDef_138 E')).comap
          (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_508 T Y q h E']
    exact schemes_curves_eq_of_ideal_scheme_lem_828 h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_le_hyp_9772⟩) hD (idealDef_126 T)
  have h_step_hyp_1710 : ((schemesCurvesDef_760 T j hj).schemeDef_36 (E'.get ⟨j, h_le_hyp_9772⟩).subscheme
        ((E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ q)
        (idealSchemeDef_4 T j hj (idealDef_126 T) (idealDef_74 T) Y h
          (E'.get ⟨j, h_le_hyp_9772⟩) hD)).idealDef_138
        ((schemesCurvesDef_760 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772).boundary)
      = schemesCurvesDef_760 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772 :=
    congrArg
      (fun J => T.subst (E'.get ⟨j, h_le_hyp_9772⟩).subscheme ((E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ q) J
        ((schemesCurvesDef_760 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772).boundary)) h_ideal_norm_ideal_le_hyp_10
  have h_step_hyp_19454 : SchemesCurvesNs932.SchemesCurvesNs256
      (((schemesCurvesDef_760 T j hj).schemeDef_36 (E'.get ⟨j, h_le_hyp_9772⟩).subscheme
          ((E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ q)
          (idealSchemeDef_4 T j hj (idealDef_126 T) (idealDef_74 T) Y h
            (E'.get ⟨j, h_le_hyp_9772⟩) hD)).boundary)
      ((schemesCurvesDef_760 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772).boundary) := by
    rw [SchemesCurvesNs932.schemes_curves_eq_of_scheme_lem_1166]
    exact (schemes_curves_eq_of_ideal_scheme_lem_820 h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_le_hyp_9772⟩) hD
      (List.take (T.boundary.length - 1) ((idealDef_74 T).eraseIdx j))
      (List.take (E'.length - 1)
        ((idealDef_74 ((T.schemeDef_36 Y q h).idealDef_138 E')).eraseIdx j))
      (schemes_curves_prop_of_ideal_scheme_lem_564 T j hj Y q h E' h_step_hyp_35208 h_step_hyp_61534 h_le_hyp_9772)).symm
  have h_step_hyp_31698 : (((schemesCurvesDef_760 T j hj).schemeDef_36 (E'.get ⟨j, h_le_hyp_9772⟩).subscheme
        ((E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ q)
        (idealSchemeDef_4 T j hj (idealDef_126 T) (idealDef_74 T) Y h
          (E'.get ⟨j, h_le_hyp_9772⟩) hD)).idealDef_138
        ((schemesCurvesDef_760 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772).boundary)).CoreArithmeticModelNs := by
    rw [h_step_hyp_1710]
    exact h_step_hyp_52744.prop_fld_1954 ((T.schemeDef_36 Y q h).idealDef_138 E') hV' h_eq_hyp_4800 h_eq_hyp_5752 j h_le_hyp_9772 hZ'
  have h_step_hyp_6796 : (((schemesCurvesDef_760 T j hj).schemeDef_36 (E'.get ⟨j, h_le_hyp_9772⟩).subscheme
        ((E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ q)
        (idealSchemeDef_4 T j hj (idealDef_126 T) (idealDef_74 T) Y h
          (E'.get ⟨j, h_le_hyp_9772⟩) hD)).idealDef_138
        ((schemesCurvesDef_760 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772).boundary)).dim < n := by
    rw [h_step_hyp_1710]
    exact lt_of_lt_of_le
      (h_step_hyp_52744.schemes_curves_lt_of_ideal_lem_2 ((T.schemeDef_36 Y q h).idealDef_138 E') hV' hcs' j h_le_hyp_9772
        (idealDef_126 ((T.schemeDef_36 Y q h).idealDef_138 E'))
        (idealDef_74 ((T.schemeDef_36 Y q h).idealDef_138 E'))) h_le_hyp_68
  have h_eq_hyp_1326 := hL.val_fld_3690 (schemesCurvesDef_760 T j hj)
    (h_step_hyp_52744.prop_fld_1954 T hV hO h_step_hyp_40508 j hj IsConvexMeasureExistsPred82)
    (lt_of_lt_of_le (h_step_hyp_52744.schemes_curves_lt_of_ideal_lem_2 T hV hcs j hj (idealDef_126 T) (idealDef_74 T))
      hdim)
    (E'.get ⟨j, h_le_hyp_9772⟩).subscheme ((E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ q)
    (idealSchemeDef_4 T j hj (idealDef_126 T) (idealDef_74 T) Y h (E'.get ⟨j, h_le_hyp_9772⟩) hD)
    hq₀ ((schemesCurvesDef_760 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772).boundary) h_step_hyp_19454 h_step_hyp_31698 h_step_hyp_6796
  exact schemes_curves_prop_of_scheme_lem_228 _ _ (schemes_curves_prop_lem_1258 L h_step_hyp_1710) h_eq_hyp_1326

theorem schemes_curves_prop_of_scheme_lem_498 (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_52744 : SchemesCurvesStruct208 hres schemes_curves_eq_lem_3704) (n : ℕ)
    (L O : SchemesCurvesNs54.{u}) (hL : SchemesCurvesNs734 (fun d => d < n) L O) (j : ℕ)
    (hbc : SchemeIdealSurjStruct.{u}) (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (hdim : T.dim ≤ n)
    (hO : T.IsSchemesCurvesIffPred20) (h_step_hyp_40508 : T.IsSchemesCurvesPropPred64 hV.val_fld_6262)
    (hj : j < T.boundary.length) (hcs : (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    [AlgebraicGeometry.Surjective h] (hq : h ≫ T.schemesCurvesDef_52 = q) (E' : List Y.IdealSheafData)
    (h_step_hyp_35208 : SchemesCurvesNs932.SchemesCurvesNs256 (T.schemeDef_36 Y q h).boundary E')
    (h_step_hyp_61534 : List.take (j + 1) E' = List.take (j + 1) (T.schemeDef_36 Y q h).boundary)
    (hV' : ((T.schemeDef_36 Y q h).idealDef_138 E').CoreArithmeticModelNs)
    (h_le_hyp_68 : ((T.schemeDef_36 Y q h).idealDef_138 E').dim ≤ n)
    (h_eq_hyp_4800 : ((T.schemeDef_36 Y q h).idealDef_138 E').IsSchemesCurvesIffPred20)
    (h_eq_hyp_5752 : ((T.schemeDef_36 Y q h).idealDef_138 E').IsSchemesCurvesPropPred64 hV'.val_fld_6262)
    (h_le_hyp_9772 : j < E'.length)
    (hcs' : (IsIdealAbsIdealIffPred2 ((T.schemeDef_36 Y q h).idealDef_138 E').ideal T.mult).Nonempty)
    (IsConvexMeasureExistsPred82 : idealDef_124 T j hj ≠ ⊤)
    (hZ' : idealDef_124 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772 =
      (idealDef_124 T j hj).comap h) :
    SchemesCurvesNs138
      (idealSchemeDef_4 T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) Y h (E'.get ⟨j, h_le_hyp_9772⟩)
        (schemes_curves_eq_of_ideal_scheme_lem_102 T j hj Y q h E' h_le_hyp_9772 h_step_hyp_61534))
      (L (schemesCurvesDef_400 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772)).toSchemesCurvesNs174
      (L (schemesCurvesDef_400 T j hj)).toSchemesCurvesNs174 := by
  have hD : E'.get ⟨j, h_le_hyp_9772⟩ = (T.boundary.get ⟨j, hj⟩).comap h :=
    schemes_curves_eq_of_ideal_scheme_lem_102 T j hj Y q h E' h_le_hyp_9772 h_step_hyp_61534
  have h_step_hyp_6030 : idealDef_124 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772 ≠ ⊤ := by
    rw [hZ']
    exact schemes_curves_ne_of_ideal_surj_lem hbc h (idealDef_124 T j hj) IsConvexMeasureExistsPred82
  have hpb : IsPullback
      (idealSchemeDef_4 T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) Y h
        (E'.get ⟨j, h_le_hyp_9772⟩) hD)
      (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι (T.boundary.get ⟨j, hj⟩).subschemeι h :=
    schemes_curves_prop_of_ideal_scheme_lem_212 hbc T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) Y h
      (E'.get ⟨j, h_le_hyp_9772⟩) hD
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth
      (idealSchemeDef_4 T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) Y h
        (E'.get ⟨j, h_le_hyp_9772⟩) hD) :=
    hbc.schemes_curves_prop_of_scheme_lem_814 T.scheme Y (T.boundary.get ⟨j, hj⟩).subscheme
      (E'.get ⟨j, h_le_hyp_9772⟩).subscheme (T.boundary.get ⟨j, hj⟩).subschemeι
      (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι h
      (idealSchemeDef_4 T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) Y h
        (E'.get ⟨j, h_le_hyp_9772⟩) hD)
      hpb.flip inferInstance
  have hsj : AlgebraicGeometry.Surjective
      (idealSchemeDef_4 T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) Y h
        (E'.get ⟨j, h_le_hyp_9772⟩) hD) :=
    surj_prop_of_scheme_lem_20 (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι h
      (idealSchemeDef_4 T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) Y h
        (E'.get ⟨j, h_le_hyp_9772⟩) hD)
      hpb.flip
  have hq₀ : (idealSchemeDef_4 T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) Y h
        (E'.get ⟨j, h_le_hyp_9772⟩) hD) ≫ (schemesCurvesDef_400 T j hj).schemesCurvesDef_52
      = (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ q := by
    have key : idealSchemeDef_86 h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_le_hyp_9772⟩) hD ≫
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52)
          = (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ q := by
      rw [← Category.assoc, schemes_curves_eq_of_ideal_scheme_lem_878, Category.assoc, hq]
    exact key
  have h_ideal_norm_ideal_le_hyp_10 : ((schemesCurvesDef_400 T j hj).ideal).comap
        (idealSchemeDef_4 T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) Y h
          (E'.get ⟨j, h_le_hyp_9772⟩) hD)
      = (idealDef_6 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772).comap
          (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι := by
    rw [hbc.prop_fld_832 T hV Y q h hq E' h_step_hyp_35208 j hj h_le_hyp_9772 h_step_hyp_61534 hV' hO hZ']
    exact schemes_curves_eq_of_ideal_scheme_lem_828 h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_le_hyp_9772⟩) hD (idealDef_6 T j hj)
  have h_step_hyp_1710 : ((schemesCurvesDef_400 T j hj).schemeDef_36 (E'.get ⟨j, h_le_hyp_9772⟩).subscheme
        ((E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ q)
        (idealSchemeDef_4 T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) Y h
          (E'.get ⟨j, h_le_hyp_9772⟩) hD)).idealDef_138
        ((schemesCurvesDef_400 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772).boundary)
      = schemesCurvesDef_400 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772 :=
    congrArg
      (fun J => T.subst (E'.get ⟨j, h_le_hyp_9772⟩).subscheme ((E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ q) J
        ((schemesCurvesDef_400 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772).boundary)) h_ideal_norm_ideal_le_hyp_10
  have h_step_hyp_19454 : SchemesCurvesNs932.SchemesCurvesNs256
      (((schemesCurvesDef_400 T j hj).schemeDef_36 (E'.get ⟨j, h_le_hyp_9772⟩).subscheme
          ((E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ q)
          (idealSchemeDef_4 T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) Y h
            (E'.get ⟨j, h_le_hyp_9772⟩) hD)).boundary)
      ((schemesCurvesDef_400 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772).boundary) := by
    rw [SchemesCurvesNs932.schemes_curves_eq_of_scheme_lem_1166]
    exact (schemes_curves_eq_of_ideal_scheme_lem_820 h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_le_hyp_9772⟩) hD
      (List.take (T.boundary.length - 1) ((idealDef_294 T j hj).eraseIdx j))
      (List.take (E'.length - 1)
        ((idealDef_294 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772).eraseIdx j))
      (hbc.prop_fld_778 T hV Y q h hq E' h_step_hyp_35208 j hj h_le_hyp_9772 h_step_hyp_61534 hV' hO hZ')).symm
  have h_step_hyp_31698 : (((schemesCurvesDef_400 T j hj).schemeDef_36 (E'.get ⟨j, h_le_hyp_9772⟩).subscheme
        ((E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ q)
        (idealSchemeDef_4 T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) Y h
          (E'.get ⟨j, h_le_hyp_9772⟩) hD)).idealDef_138
        ((schemesCurvesDef_400 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772).boundary)).CoreArithmeticModelNs := by
    rw [h_step_hyp_1710]
    exact h_step_hyp_52744.prop_fld_1320 ((T.schemeDef_36 Y q h).idealDef_138 E') hV' h_eq_hyp_4800 h_eq_hyp_5752 j h_le_hyp_9772 h_step_hyp_6030
  have h_step_hyp_6796 : (((schemesCurvesDef_400 T j hj).schemeDef_36 (E'.get ⟨j, h_le_hyp_9772⟩).subscheme
        ((E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ q)
        (idealSchemeDef_4 T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) Y h
          (E'.get ⟨j, h_le_hyp_9772⟩) hD)).idealDef_138
        ((schemesCurvesDef_400 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772).boundary)).dim < n := by
    rw [h_step_hyp_1710]
    exact lt_of_lt_of_le
      (h_step_hyp_52744.schemes_curves_lt_of_ideal_lem_2 ((T.schemeDef_36 Y q h).idealDef_138 E') hV' hcs' j h_le_hyp_9772
        (idealDef_6 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772)
        (idealDef_294 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772)) h_le_hyp_68
  have h_eq_hyp_1326 := hL.val_fld_3690 (schemesCurvesDef_400 T j hj)
    (h_step_hyp_52744.prop_fld_1320 T hV hO h_step_hyp_40508 j hj IsConvexMeasureExistsPred82)
    (lt_of_lt_of_le
      (h_step_hyp_52744.schemes_curves_lt_of_ideal_lem_2 T hV hcs j hj (idealDef_6 T j hj) (idealDef_294 T j hj))
      hdim)
    (E'.get ⟨j, h_le_hyp_9772⟩).subscheme ((E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ q)
    (idealSchemeDef_4 T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) Y h (E'.get ⟨j, h_le_hyp_9772⟩) hD)
    hq₀ ((schemesCurvesDef_400 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772).boundary) h_step_hyp_19454 h_step_hyp_31698 h_step_hyp_6796
  exact schemes_curves_prop_of_scheme_lem_228 _ _ (schemes_curves_prop_lem_1258 L h_step_hyp_1710) h_eq_hyp_1326

end SchemesCurvesNs70

end SchemesCurvesNs936

end
