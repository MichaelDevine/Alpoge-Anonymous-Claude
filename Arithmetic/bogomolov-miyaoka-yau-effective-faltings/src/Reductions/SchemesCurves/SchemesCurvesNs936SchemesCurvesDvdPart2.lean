import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq42
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

namespace SchemesCurvesNs936

private theorem schemes_curves_dvd_of_scheme_lem_2 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (V : Z.Opens)
    (h1 : IsIso (f ∣_ (g ⁻¹ᵁ V))) (h2 : IsIso (g ∣_ V)) : IsIso ((f ≫ g) ∣_ V) := by
  have := h1
  have := h2
  have h : IsIso (f ∣_ (g ⁻¹ᵁ V) ≫ g ∣_ V) := inferInstance
  rw [morphismRestrict_comp]
  exact h

private theorem schemes_curves_dvd_of_disjoint_scheme_lem_2 {X : Scheme.{u}} (s : SchemesCurvesNs174 X)
    (S : Set X) (U : X.Opens) (hU : Disjoint (U : Set X) S) (hs : s.IsSuppSchemeLtPred4 S)
    (i : ℕ) (hi : i ≤ s.length) :
    IsIso (s.schemesCurvesDef_52 i ∣_ U) := by
  revert hi
  induction i with
  | zero =>
    intro _
    show IsIso (s.schemesCurvesDef_52 0 ∣_ U)
    have h0 : (homOfLE (Nat.zero_le 0) : (0 : ℕ) ⟶ 0).op = 𝟙 (op (0 : ℕ)) := rfl
    have : IsIso (s.schemesCurvesDef_52 0) := by
      rw [SchemesCurvesNs174.schemes_curves_eq_lem_2214, SchemesCurvesNs174.schemes_curves_eq_lem_2892, h0, CategoryTheory.Functor.map_id,
        Category.id_comp]
      infer_instance
    infer_instance
  | succ i ih =>
    intro hi
    have hi' : i < s.length := hi
    have h2 : IsIso (s.schemesCurvesDef_52 i ∣_ U) := ih (Nat.le_of_succ_le hi)
    have hcomp : s.schemesCurvesDef_78 i ≫ s.schemesCurvesDef_52 i = s.schemesCurvesDef_52 (i + 1) :=
      s.schemes_curves_eq_lem_1100 (Nat.le_succ i)
    have hb : SchemesCurvesNs742 (s.schemesCurvesDef_78 i) (s.center i) := s.schemes_curves_prop_lem_1402 i hi'
    have hres := hb.core_arithmetic_prop_of_inj_lem (s.schemesCurvesDef_52 i ⁻¹ᵁ U)
    have htop : (s.center i).comap (s.schemesCurvesDef_52 i ⁻¹ᵁ U).ι = ⊤ := by
      apply schemes_curves_eq_of_ideal_supp_lem_40
      intro x hx
      have h1 := hs i hi' ((s.schemesCurvesDef_52 i ⁻¹ᵁ U).ι.base x) hx
      have hxV : (s.schemesCurvesDef_52 i ⁻¹ᵁ U).ι.base x
          ∈ ((s.schemesCurvesDef_52 i ⁻¹ᵁ U : (s.IsAbsEqPred4 i).Opens) : Set (s.IsAbsEqPred4 i)) := by
        rw [← Scheme.Opens.range_ι]
        exact Set.mem_range_self x
      have h2' : (s.schemesCurvesDef_52 i).base ((s.schemesCurvesDef_52 i ⁻¹ᵁ U).ι.base x) ∈ (U : Set X) := hxV
      exact Set.disjoint_left.mp hU h2' h1
    rw [htop] at hres
    have h1 : IsIso (s.schemesCurvesDef_78 i ∣_ (s.schemesCurvesDef_52 i ⁻¹ᵁ U)) := hres.schemes_curves_prop_of_ideal_scheme_lem_276
    have key : IsIso ((s.schemesCurvesDef_78 i ≫ s.schemesCurvesDef_52 i) ∣_ U) :=
      schemes_curves_dvd_of_scheme_lem_2 (s.schemesCurvesDef_78 i) (s.schemesCurvesDef_52 i) U h1 h2
    rw [hcomp] at key
    exact key

theorem schemes_curves_dvd_of_disjoint_scheme_lem {X : Scheme.{u}} (s : SchemesCurvesNs174 X)
    (S : Set X) (U : X.Opens) (hU : Disjoint (U : Set X) S) (hs : s.IsSuppSchemeLtPred4 S) :
    IsIso (s.schemesCurvesDef_12 ∣_ U) := by
  rw [SchemesCurvesNs174.scheme_le_lem_6]
  exact schemes_curves_dvd_of_disjoint_scheme_lem_2 s S U hU hs s.length le_rfl

theorem schemes_curves_dvd_of_scheme_lem_8 {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFinitePresentation f] (s : SchemesCurvesNs174 X)
    (hs : s.IsSuppSchemeLtPred4 ((schemeDef_152 f : TopologicalSpace.Closeds X) : Set X)) :
    IsIso (s.schemesCurvesDef_12 ∣_ f.smoothLocus) := by
  refine schemes_curves_dvd_of_disjoint_scheme_lem s _ f.smoothLocus ?_ hs
  show Disjoint (f.smoothLocus : Set X) ((f.smoothLocus : Set X)ᶜ)
  exact disjoint_compl_right

end SchemesCurvesNs936
