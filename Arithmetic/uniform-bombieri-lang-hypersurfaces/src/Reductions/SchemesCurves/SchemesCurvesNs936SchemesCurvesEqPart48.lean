import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart21
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves532
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart73
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart26
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

theorem schemes_curves_eq_of_ideal_scheme_lem_704 {X X₀ : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (e : X₀ ≅ X) (E : List X.IdealSheafData) (x₀ : X₀)
    (h : SchemesCurvesNs908 p E (e.hom.base x₀)) :
    SchemesCurvesNs908 (e.hom ≫ p) (E.map (fun D => D.comap e.hom)) x₀ := by
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := h.convex_measure_exists_lem_112
  have hiso : IsIso (e.hom.resLE U (e.hom ⁻¹ᵁ U) le_rfl) := by
    rw [Scheme.Hom.resLE_eq_morphismRestrict]; infer_instance
  have h_step_hyp_32082 : AlgebraicGeometry.Etale c.map := c.val_fld_5402
  have h_step_hyp_38550 : AlgebraicGeometry.Etale (e.hom.resLE U (e.hom ⁻¹ᵁ U) le_rfl) := inferInstance
  have hmem : x₀ ∈ e.hom ⁻¹ᵁ U := hxU
  refine schemes_curves_prop_of_ideal_scheme_lem_246
    ⟨e.hom ⁻¹ᵁ U, hmem, m,
      ⟨e.hom.resLE U (e.hom ⁻¹ᵁ U) le_rfl ≫ c.map, ?_, inferInstance⟩, a, ?_, ?_, ?_⟩
  · rw [Category.assoc, c.val_fld_5964, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]
  · intro i hi j hj t core_arithmetic_le_of_exp_norm_lem h_step_hyp_17044
    exact h1 i (by simpa using hi) j (by simpa using hj) t core_arithmetic_le_of_exp_norm_lem h_step_hyp_17044
  · intro i hi hnone
    have hi' : i < E.length := by simpa using hi
    have h_eq_hyp_5016 : (E.map (fun D => D.comap e.hom))[i]'hi = (E[i]'hi').comap e.hom := by simp
    rw [h_eq_hyp_5016,
      schemes_curves_eq_of_ideal_scheme_lem_1102 e.hom (E[i]'hi') U (e.hom ⁻¹ᵁ U) le_rfl,
      h2 i hi' hnone]
    simp
  · intro i hi t core_arithmetic_le_of_exp_norm_lem
    have hi' : i < E.length := by simpa using hi
    have key : idealSchemeIdealDef_4 ((E[i]'hi').comap e.hom) (e.hom ⁻¹ᵁ U)
        = (idealDef_246 k m {t}).comap
            (e.hom.resLE U (e.hom ⁻¹ᵁ U) le_rfl ≫ c.map) := by
      rw [schemes_curves_eq_of_ideal_scheme_lem_1102 e.hom (E[i]'hi') U (e.hom ⁻¹ᵁ U) le_rfl,
        h3 i hi' t core_arithmetic_le_of_exp_norm_lem, SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210, ← Scheme.IdealSheafData.comap_comp]
    have h_eq_hyp_5016 : (E.map (fun D => D.comap e.hom))[i]'hi = (E[i]'hi').comap e.hom := by simp
    rw [h_eq_hyp_5016]
    exact key

theorem schemes_curves_eq_of_ideal_scheme_lem_1006 {X X₀ : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (e : X₀ ≅ X) (E : List X.IdealSheafData)
    (h : SchemesCurvesNs108 p E) :
    SchemesCurvesNs108 (e.hom ≫ p) (E.map (fun D => D.comap e.hom)) := by
  obtain ⟨-, matrix_linear_exists_lem_288⟩ := (schemes_curves_prop_of_ideal_scheme_lem_582 p E).mp h
  refine (schemes_curves_prop_of_ideal_scheme_lem_582 _ _).mpr
    ⟨?_, fun x₀ => schemes_curves_eq_of_ideal_scheme_lem_704 p e E x₀ (matrix_linear_exists_lem_288 (e.hom.base x₀))⟩
  intro D hD
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hD
  refine schemes_curves_prop_of_ideal_lem_132 _ ?_
  intro x
  obtain ⟨U₀, h_step_hyp_38870, n, c₀, a, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ :=
    (schemes_curves_eq_of_ideal_scheme_lem_704 p e E x (matrix_linear_exists_lem_288 (e.hom.base x))).convex_measure_exists_lem_112
  refine ⟨U₀, h_step_hyp_38870, n, c₀, ?_⟩
  rcases hai : a i with _ | t
  · exact Or.inl (linear_recurrence_eq_lem_500 i hi hai)
  · exact Or.inr ⟨t, linear_recurrence_eq_lem_320 i hi t hai⟩

namespace SchemesCurvesNs226

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {E : List X.IdealSheafData}

theorem schemes_curves_eq_lem_1750 (s : SchemesCurvesNs226 p I E) :
    s.schemesCurvesDef_434 0 = s.toSchemesCurvesNs174.isoZero.hom ≫ p := by
  rw [schemes_curves_eq_lem_3626, SchemesCurvesNs174.schemes_curves_eq_lem_120]

theorem schemes_curves_eq_lem_2670 (s : SchemesCurvesNs226 p I E) (i : ℕ) :
    s.schemesCurvesDef_434 (i + 1) = s.toSchemesCurvesNs174.schemesCurvesDef_78 i ≫ s.schemesCurvesDef_434 i := by
  rw [schemes_curves_eq_lem_3626, schemes_curves_eq_lem_3626, SchemesCurvesNs174.schemes_curves_eq_lem_2434, ← Category.assoc,
    SchemesCurvesNs174.schemes_curves_eq_lem_1100]

theorem schemes_curves_prop_lem_1084 [AlgebraicGeometry.Smooth p] (s : SchemesCurvesNs226 p I E) (i : ℕ)
    (hi : i ≤ s.toSchemesCurvesNs174.length) :
    AlgebraicGeometry.Smooth (s.schemesCurvesDef_434 i) := by
  revert hi
  induction i with
  | zero =>
    intro _
    rw [schemes_curves_eq_lem_1750]
    infer_instance
  | succ n ih =>
    intro hi
    have hn : n < s.toSchemesCurvesNs174.length := hi
    have := ih (le_of_lt hn)
    rw [schemes_curves_eq_lem_2670]
    exact schemes_curves_prop_lem_546 (s.schemes_curves_prop_lem_1456 n hn)
      (s.toSchemesCurvesNs174.schemes_curves_prop_lem_1402 n hn)

theorem schemes_curves_le_lem_456 [AlgebraicGeometry.Smooth p] (s : SchemesCurvesNs226 p I E)
    (hE : SchemesCurvesNs108 p E)
    (hN : ∀ i, i ≤ s.toSchemesCurvesNs174.length → NoetherianSpace ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 i)) :
    ∀ i, i ≤ s.toSchemesCurvesNs174.length → SchemesCurvesNs108 (s.schemesCurvesDef_434 i) (s.boundary i) := by
  intro i
  induction i with
  | zero =>
    intro _
    have hb : s.boundary 0 = E.map (fun D => D.comap s.toSchemesCurvesNs174.isoZero.hom) := by
      rw [s.boundary_zero, SchemesCurvesNs174.schemes_curves_eq_lem_120]
    rw [hb, schemes_curves_eq_lem_1750]
    exact schemes_curves_eq_of_ideal_scheme_lem_1006 p s.toSchemesCurvesNs174.isoZero E hE
  | succ n ih =>
    intro hi
    have hn : n < s.toSchemesCurvesNs174.length := hi
    have : NoetherianSpace ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 (n + 1)) := hN (n + 1) hi
    have key := schemes_curves_prop_of_ideal_scheme_lem_112 (s.schemesCurvesDef_434 n)
      (s.toSchemesCurvesNs174.schemesCurvesDef_78 n) (s.toSchemesCurvesNs174.center n) (s.boundary n)
      (s.toSchemesCurvesNs174.schemes_curves_prop_lem_1402 n hn) (ih (le_of_lt hn))
      (s.schemes_curves_prop_lem_1456 n hn)
    rw [schemes_curves_eq_lem_2670, s.schemes_curves_eq_lem_3014 n hn]
    exact key

theorem schemes_curves_prop_lem_112 [AlgebraicGeometry.IsNoetherian X] (s : SchemesCurvesNs226 p I E) (i : ℕ)
    (hi : i ≤ s.toSchemesCurvesNs174.length) :
    AlgebraicGeometry.IsNoetherian (s.toSchemesCurvesNs174.IsAbsEqPred4 i) :=
  schemes_curves_prop_of_scheme_lem_856 s.toSchemesCurvesNs174 i hi

theorem schemes_curves_le_lem_328 [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.IsNoetherian X] (s : SchemesCurvesNs226 p I E) (hE : SchemesCurvesNs108 p E) :
    ∀ i, i ≤ s.toSchemesCurvesNs174.length → SchemesCurvesNs108 (s.schemesCurvesDef_434 i) (s.boundary i) := by
  refine schemes_curves_le_lem_456 s hE ?_
  intro i hi
  have := s.schemes_curves_prop_lem_112 i hi
  infer_instance

end SchemesCurvesNs226

end SchemesCurvesNs936

end
