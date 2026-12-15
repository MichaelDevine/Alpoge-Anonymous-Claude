import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart12
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs174

variable {X : Scheme.{u}}

@[simp]
theorem schemes_curves_eq_lem_3418 (s : SchemesCurvesNs174 X) {i : ℕ} (h : i ≤ i) :
    s.ideal_prime_eq_zero_lem h = 𝟙 (s.IsAbsEqPred4 i) := by
  rw [s.schemes_curves_eq_lem_2892, show ((homOfLE h).op : op i ⟶ op i) = 𝟙 (op i) from rfl, s.tower.map_id]

theorem schemes_curves_eq_lem_2266 (s : SchemesCurvesNs174 X) :
    s.isoZero.inv ≫ s.schemesCurvesDef_52 0 = 𝟙 X := by
  rw [s.schemes_curves_eq_lem_120, s.isoZero.inv_hom_id]

theorem schemes_curves_eq_lem_2344 (s : SchemesCurvesNs174 X) :
    s.schemesCurvesDef_52 0 ≫ s.isoZero.inv = 𝟙 (s.IsAbsEqPred4 0) := by
  rw [s.schemes_curves_eq_lem_120, s.isoZero.hom_inv_id]

instance h_step_hyp_11672 (s : SchemesCurvesNs174 X) : IsIso (s.schemesCurvesDef_52 0) := by
  rw [s.schemes_curves_eq_lem_120]
  infer_instance

@[reassoc, simp]
theorem schemes_curves_eq_of_scheme_lem_292 (s : SchemesCurvesNs174 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ}
    (h : i ≤ i') :
    s.schemeDef_2 φ h ≫ pullback.fst φ (s.schemesCurvesDef_52 i) = pullback.fst φ (s.schemesCurvesDef_52 i') :=
  s.schemes_curves_eq_of_scheme_lem_6 φ h

@[reassoc, simp]
theorem schemes_curves_eq_of_scheme_lem_984 (s : SchemesCurvesNs174 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ}
    (h : i ≤ i') :
    s.schemeDef_2 φ h ≫ pullback.snd φ (s.schemesCurvesDef_52 i) =
      pullback.snd φ (s.schemesCurvesDef_52 i') ≫ s.ideal_prime_eq_zero_lem h :=
  s.schemes_curves_eq_of_scheme_lem_4 φ h

private theorem schemes_curves_eq_of_scheme_lem_1004 (s : SchemesCurvesNs174 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    {a : ℕ} (h : a ≤ a) :
    s.schemeDef_2 φ h = 𝟙 (pullback φ (s.schemesCurvesDef_52 a)) := by
  refine pullback.hom_ext ?_ ?_
  · rw [s.schemes_curves_eq_of_scheme_lem_6, Category.id_comp]
  · rw [s.schemes_curves_eq_of_scheme_lem_4, s.schemes_curves_eq_lem_3418, Category.comp_id, Category.id_comp]

private theorem schemes_curves_eq_of_scheme_lem_1134 (s : SchemesCurvesNs174 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    {a b c : ℕ} (hba : b ≤ a) (hcb : c ≤ b) (hca : c ≤ a) :
    s.schemeDef_2 φ hca = s.schemeDef_2 φ hba ≫ s.schemeDef_2 φ hcb := by
  refine pullback.hom_ext ?_ ?_
  · rw [s.schemes_curves_eq_of_scheme_lem_6, Category.assoc, s.schemes_curves_eq_of_scheme_lem_6, s.schemes_curves_eq_of_scheme_lem_6]
  · rw [s.schemes_curves_eq_of_scheme_lem_4, Category.assoc, s.schemes_curves_eq_of_scheme_lem_4, ← Category.assoc,
      s.schemes_curves_eq_of_scheme_lem_4, Category.assoc, s.schemes_curves_eq_lem_2442]

def schemeSchemeDef_4 (s : SchemesCurvesNs174 X) {X' : Scheme.{u}} (φ : X' ⟶ X) : ℕᵒᵖ ⥤ Scheme.{u} where
  obj i := pullback φ (s.schemesCurvesDef_52 i.unop)
  map {_ _} f := s.schemeDef_2 φ (leOfHom f.unop)
  map_id i := schemes_curves_eq_of_scheme_lem_1004 s φ (leOfHom (𝟙 i).unop)
  map_comp {_ _ _} f g :=
    schemes_curves_eq_of_scheme_lem_1134 s φ (leOfHom f.unop) (leOfHom g.unop) (leOfHom (f ≫ g).unop)

@[simp]
theorem schemes_curves_eq_of_scheme_lem_882 (s : SchemesCurvesNs174 X) {X' : Scheme.{u}} (φ : X' ⟶ X) (i : ℕ) :
    (s.schemeSchemeDef_4 φ).obj (op i) = pullback φ (s.schemesCurvesDef_52 i) := rfl

@[simp]
theorem schemes_curves_eq_of_scheme_lem_390 (s : SchemesCurvesNs174 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ}
    (h : i ≤ i') :
    (s.schemeSchemeDef_4 φ).map (homOfLE h).op = s.schemeDef_2 φ h := rfl

theorem schemes_curves_prop_of_scheme_lem_104 (s : SchemesCurvesNs174 X) {X' : Scheme.{u}} (φ : X' ⟶ X) :
    IsIso (pullback.fst φ (s.schemesCurvesDef_52 0)) := by
  have hcomm : (𝟙 X') ≫ φ = (φ ≫ inv (s.schemesCurvesDef_52 0)) ≫ s.schemesCurvesDef_52 0 := by
    simp
  refine ⟨pullback.lift (𝟙 X') (φ ≫ inv (s.schemesCurvesDef_52 0)) hcomm, ?_, ?_⟩
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp, ← Category.assoc,
        pullback.condition, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · rw [pullback.lift_fst]

instance h_step_hyp_938 (s : SchemesCurvesNs174 X) {X' : Scheme.{u}} (φ : X' ⟶ X) :
    IsIso (pullback.fst φ (s.schemesCurvesDef_52 0)) :=
  s.schemes_curves_prop_of_scheme_lem_104 φ

def schemeDef_218 (s : SchemesCurvesNs174 X) {X' : Scheme.{u}} (φ : X' ⟶ X) :
    (s.schemeSchemeDef_4 φ).obj (op 0) ≅ X' :=
  @asIso Scheme.{u} _ _ _ (pullback.fst φ (s.schemesCurvesDef_52 0)) (s.schemes_curves_prop_of_scheme_lem_104 φ)

@[simp]
theorem schemes_curves_eq_of_scheme_lem_140 (s : SchemesCurvesNs174 X) {X' : Scheme.{u}} (φ : X' ⟶ X) :
    (s.schemeDef_218 φ).hom = pullback.fst φ (s.schemesCurvesDef_52 0) := rfl

theorem schemes_curves_prop_of_scheme_lem_504 (s : SchemesCurvesNs174 X) {X' : Scheme.{u}} (φ : X' ⟶ X) (i : ℕ) :
    IsPullback (pullback.snd φ (s.schemesCurvesDef_52 (i + 1))) (s.schemeDef_2 φ (Nat.le_succ i))
      (s.schemesCurvesDef_78 i) (pullback.snd φ (s.schemesCurvesDef_52 i)) := by
  have t : IsPullback (pullback.snd φ (s.schemesCurvesDef_52 i)) (pullback.fst φ (s.schemesCurvesDef_52 i))
      (s.schemesCurvesDef_52 i) φ := (IsPullback.of_hasPullback φ (s.schemesCurvesDef_52 i)).flip
  have hfst : s.schemeDef_2 φ (Nat.le_succ i) ≫ pullback.fst φ (s.schemesCurvesDef_52 i)
      = pullback.fst φ (s.schemesCurvesDef_52 (i + 1)) := s.schemes_curves_eq_of_scheme_lem_6 φ (Nat.le_succ i)
  have h_step_hyp_11072 : s.schemesCurvesDef_78 i ≫ s.schemesCurvesDef_52 i = s.schemesCurvesDef_52 (i + 1) := by
    rw [s.schemes_curves_eq_lem_2434, s.schemes_curves_eq_lem_1100]
  have hsnd : pullback.snd φ (s.schemesCurvesDef_52 (i + 1)) ≫ s.schemesCurvesDef_78 i
      = s.schemeDef_2 φ (Nat.le_succ i) ≫ pullback.snd φ (s.schemesCurvesDef_52 i) := by
    rw [s.schemes_curves_eq_of_scheme_lem_4, s.schemes_curves_eq_lem_2434]
  have sq : IsPullback (pullback.snd φ (s.schemesCurvesDef_52 (i + 1)))
      (s.schemeDef_2 φ (Nat.le_succ i) ≫ pullback.fst φ (s.schemesCurvesDef_52 i))
      (s.schemesCurvesDef_78 i ≫ s.schemesCurvesDef_52 i) φ := by
    rw [hfst, h_step_hyp_11072]
    exact (IsPullback.of_hasPullback φ (s.schemesCurvesDef_52 (i + 1))).flip
  exact sq.of_bot hsnd t

private theorem schemes_curves_prop_of_scheme_lem_822 (s : SchemesCurvesNs174 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] (i : ℕ) (hi : i < s.length) :
    SchemesCurvesNs742 ((s.schemeSchemeDef_4 φ).map (homOfLE (Nat.le_succ i)).op)
      ((s.center i).comap (pullback.snd φ (s.schemesCurvesDef_52 i))) :=
  (s.schemes_curves_prop_lem_1402 i hi).schemes_curves_prop_of_ideal_scheme_lem_184 (pullback.snd φ (s.schemesCurvesDef_52 i))
    (s.schemes_curves_prop_of_scheme_lem_504 φ i)

def schemeDef_66 (s : SchemesCurvesNs174 X) {X' : Scheme.{u}} (φ : X' ⟶ X) [AlgebraicGeometry.Flat φ] :
    SchemesCurvesNs174 X' where
  length := s.length
  tower := s.schemeSchemeDef_4 φ
  isoZero := s.schemeDef_218 φ
  center i := (s.center i).comap (pullback.snd φ (s.schemesCurvesDef_52 i))
  prop_fld_1030 i hi := schemes_curves_prop_of_scheme_lem_822 s φ i hi

@[simp]
theorem schemes_curves_eq_of_scheme_lem_500 (s : SchemesCurvesNs174 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] : (s.schemeDef_66 φ).length = s.length := rfl

@[simp]
theorem schemes_curves_eq_of_scheme_lem_948 (s : SchemesCurvesNs174 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] (i : ℕ) :
    (s.schemeDef_66 φ).IsAbsEqPred4 i = pullback φ (s.schemesCurvesDef_52 i) := rfl

@[simp]
theorem schemes_curves_eq_of_scheme_lem_252 (s : SchemesCurvesNs174 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] (i : ℕ) :
    (s.schemeDef_66 φ).schemesCurvesDef_78 i = s.schemeDef_2 φ (Nat.le_succ i) := rfl

@[simp]
theorem schemes_curves_eq_of_scheme_lem_560 (s : SchemesCurvesNs174 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] :
    (s.schemeDef_66 φ).isoZero.hom = pullback.fst φ (s.schemesCurvesDef_52 0) := rfl

@[simp]
theorem schemes_curves_eq_of_scheme_lem_528 (s : SchemesCurvesNs174 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] (i : ℕ) :
    (s.schemeDef_66 φ).center i = (s.center i).comap (pullback.snd φ (s.schemesCurvesDef_52 i)) := rfl

end SchemesCurvesNs174

theorem schemes_curves_prop_of_scheme_lem_712 {X X' : Scheme.{u}} (s : SchemesCurvesNs174 X) (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] : SchemesCurvesNs138 φ (s.schemeDef_66 φ) s := by
  refine ⟨rfl, fun i _ => pullback.snd φ (s.schemesCurvesDef_52 i), ?_, ?_, ?_⟩
  · show pullback.snd φ (s.schemesCurvesDef_52 0) ≫ s.isoZero.hom
      = pullback.fst φ (s.schemesCurvesDef_52 0) ≫ φ
    rw [← s.schemes_curves_eq_lem_120, pullback.condition]
  · intro i _
    exact s.schemes_curves_prop_of_scheme_lem_504 φ i
  · intro i _
    rfl

end SchemesCurvesNs936
