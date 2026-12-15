import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEqIdealPart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart37
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs960

private theorem scheme_eq_lem_254 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    Scheme.Hom.ker (f ≫ g) = Scheme.Hom.ker ((Scheme.Hom.ker f).subschemeι ≫ g) :=
  (schemes_curves_eq_of_scheme_lem_132 f g).trans (schemes_curves_eq_of_ideal_scheme_lem_714 g f.ker)

theorem comp {Y H X : Scheme.{u}} (σ : Y ⟶ H) [IsClosedImmersion σ]
    (ρ : H ⟶ X) [IsClosedImmersion ρ]
    {s : SchemesCurvesNs174 Y} {t : SchemesCurvesNs174 H} {u : SchemesCurvesNs174 X}
    (h_step_hyp_47464 : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.IsAbsEqPred4 i))
    (h_le_hyp_1094 : ∀ i : ℕ, i ≤ u.length → AlgebraicGeometry.IsNoetherian (u.IsAbsEqPred4 i))
    (hst : SchemesCurvesNs960 σ s t) (htu : SchemesCurvesNs960 ρ t u) :
    SchemesCurvesNs960 (σ ≫ ρ) s u := by
  obtain ⟨val_fld_1682, a, h_step_hyp_49294, ha0, hasq, hac, hak⟩ := hst
  obtain ⟨polynomial_rings_mem_of_mvpoly_poly_lem_170, b, h_step_hyp_51612, polynomial_rings_eq_lem_496, h_sqrt_hyp_42, hbc, h_le_hyp_774⟩ := htu
  refine ⟨val_fld_1682.trans polynomial_rings_mem_of_mvpoly_poly_lem_170, fun i hi => a i hi ≫ b i (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have core_arithmetic_le_of_exp_norm_lem : i ≤ t.length := by omega
    have := h_step_hyp_49294 i hi
    have := h_step_hyp_51612 i core_arithmetic_le_of_exp_norm_lem
    show IsClosedImmersion (a i hi ≫ b i core_arithmetic_le_of_exp_norm_lem)
    infer_instance
  · show (a 0 (Nat.zero_le _) ≫ b 0 (Nat.zero_le _)) ≫ u.isoZero.hom
      = s.isoZero.hom ≫ (σ ≫ ρ)
    rw [Category.assoc, polynomial_rings_eq_lem_496, ← Category.assoc, ha0, Category.assoc]
  · intro i hi
    have core_arithmetic_le_of_exp_norm_lem : i < t.length := by omega
    show (a (i + 1) hi ≫ b (i + 1) core_arithmetic_le_of_exp_norm_lem) ≫ u.schemesCurvesDef_78 i
      = s.schemesCurvesDef_78 i ≫ (a i hi.le ≫ b i core_arithmetic_le_of_exp_norm_lem.le)
    rw [Category.assoc, h_sqrt_hyp_42 i core_arithmetic_le_of_exp_norm_lem, ← Category.assoc, hasq i hi, Category.assoc]
  · intro i hi
    have core_arithmetic_le_of_exp_norm_lem : i < t.length := by omega
    have := h_step_hyp_49294 i hi.le
    have := h_step_hyp_51612 i core_arithmetic_le_of_exp_norm_lem.le
    show u.center i = idealSchemeIdealDef_14 (a i hi.le ≫ b i core_arithmetic_le_of_exp_norm_lem.le) (s.center i)
    rw [hbc i core_arithmetic_le_of_exp_norm_lem, hac i hi, schemes_curves_eq_of_ideal_scheme_lem_812]
  · intro i hi
    have core_arithmetic_le_of_exp_norm_lem : i < t.length := by omega
    have hiu : i < u.length := by omega
    have := h_step_hyp_51612 i core_arithmetic_le_of_exp_norm_lem.le
    have := h_step_hyp_51612 (i + 1) core_arithmetic_le_of_exp_norm_lem
    have := h_step_hyp_49294 i hi.le
    have := h_step_hyp_49294 (i + 1) hi
    have := h_step_hyp_47464 (i + 1) core_arithmetic_le_of_exp_norm_lem
    have := h_le_hyp_1094 (i + 1) hiu
    have det_exists_lem_30 : Scheme.Hom.ker (b (i + 1) core_arithmetic_le_of_exp_norm_lem)
        = idealIdealSchemeDef_4 (u.schemesCurvesDef_78 i)
            (Scheme.Hom.ker ((t.center i).subschemeι ≫ b i core_arithmetic_le_of_exp_norm_lem.le))
            (Scheme.Hom.ker (b i core_arithmetic_le_of_exp_norm_lem.le)) := by
      rw [h_le_hyp_774 i core_arithmetic_le_of_exp_norm_lem, hbc i core_arithmetic_le_of_exp_norm_lem, schemes_curves_eq_of_ideal_scheme_lem_714]
    have key := scheme_eq_of_ideal_closed_lem_6 (b i core_arithmetic_le_of_exp_norm_lem.le) (t.center i)
      (Scheme.Hom.ker (a i hi.le)) (t.schemesCurvesDef_78 i) (u.schemesCurvesDef_78 i) (b (i + 1) core_arithmetic_le_of_exp_norm_lem)
      (h_sqrt_hyp_42 i core_arithmetic_le_of_exp_norm_lem) det_exists_lem_30
    have hL : Scheme.Hom.ker (a (i + 1) hi ≫ b (i + 1) core_arithmetic_le_of_exp_norm_lem)
        = Scheme.Hom.ker ((idealIdealSchemeDef_4 (t.schemesCurvesDef_78 i) (t.center i)
            (Scheme.Hom.ker (a i hi.le))).subschemeι ≫ b (i + 1) core_arithmetic_le_of_exp_norm_lem) := by
      rw [scheme_eq_lem_254, hak i hi]
    have hD : Scheme.Hom.ker (a i hi.le ≫ b i core_arithmetic_le_of_exp_norm_lem.le)
        = Scheme.Hom.ker ((Scheme.Hom.ker (a i hi.le)).subschemeι ≫ b i core_arithmetic_le_of_exp_norm_lem.le) :=
      scheme_eq_lem_254 _ _
    have hC : u.center i = Scheme.Hom.ker ((t.center i).subschemeι ≫ b i core_arithmetic_le_of_exp_norm_lem.le) := by
      rw [hbc i core_arithmetic_le_of_exp_norm_lem, schemes_curves_eq_of_ideal_scheme_lem_714]
    show Scheme.Hom.ker (a (i + 1) hi ≫ b (i + 1) core_arithmetic_le_of_exp_norm_lem)
      = idealIdealSchemeDef_4 (u.schemesCurvesDef_78 i) (u.center i)
          (Scheme.Hom.ker (a i hi.le ≫ b i core_arithmetic_le_of_exp_norm_lem.le))
    rw [hL, key, hC, hD]

theorem schemes_curves_prop_of_closed_scheme_lem_16 {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {s s' : SchemesCurvesNs174 S} {t : SchemesCurvesNs174 X}
    (hs : s.SchemesCurvesNs26 s') (h : SchemesCurvesNs960 j s t) :
    SchemesCurvesNs960 j s' t := by
  obtain ⟨hlen, e, h0, h_step_hyp_47202, hce⟩ := hs
  have hpb : SchemesCurvesNs138 (𝟙 S) s' s := by
    refine ⟨hlen.symm, fun i hi => (e i (by omega)).inv, ?_, ?_, ?_⟩
    · show (e 0 (Nat.zero_le _)).inv ≫ s.isoZero.hom = s'.isoZero.hom ≫ 𝟙 S
      rw [Category.comp_id, ← h0, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    · intro i hi
      have hi' : i < s.length := by omega
      have hsq : (e (i + 1) hi').inv ≫ s.schemesCurvesDef_78 i
          = s'.schemesCurvesDef_78 i ≫ (e i hi'.le).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, h_step_hyp_47202 i hi', Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      show IsPullback ((e (i + 1) hi').inv) (s'.schemesCurvesDef_78 i) (s.schemesCurvesDef_78 i)
        ((e i hi'.le).inv)
      exact IsPullback.of_horiz_isIso ⟨hsq⟩
    · intro i hi
      have hi' : i < s.length := by omega
      have h1 : idealSchemeIdealDef_14 (e i hi'.le).hom ((s'.center i).comap (e i hi'.le).hom)
          = idealSchemeIdealDef_14 (e i hi'.le).hom (s.center i) := by rw [hce i hi']
      rw [schemes_curves_eq_of_ideal_scheme_lem_68] at h1
      have h2 : inv (e i hi'.le).hom = (e i hi'.le).inv :=
        IsIso.inv_eq_of_hom_inv_id (Iso.hom_inv_id (e i hi'.le))
      show s'.center i = (s.center i).comap ((e i hi'.le).inv)
      rw [h1, schemes_curves_eq_of_ideal_scheme_lem_804, h2]
  exact SchemesCurvesNs960.schemes_curves_prop_of_scheme_lem_324 (𝟙 S) j j (Category.id_comp j).symm hpb h

theorem schemes_curves_prop_of_closed_scheme_lem_50 {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {s s' : SchemesCurvesNs174 S} {t t' : SchemesCurvesNs174 X}
    (hs : s.SchemesCurvesNs26 s') (ht : t.SchemesCurvesNs26 t') (h : SchemesCurvesNs960 j s t) :
    SchemesCurvesNs960 j s' t' :=
  SchemesCurvesNs960.core_arithmetic_prop_lem_14 j (schemes_curves_prop_of_closed_scheme_lem_16 j hs h) ht

end SchemesCurvesNs960

end SchemesCurvesNs936
