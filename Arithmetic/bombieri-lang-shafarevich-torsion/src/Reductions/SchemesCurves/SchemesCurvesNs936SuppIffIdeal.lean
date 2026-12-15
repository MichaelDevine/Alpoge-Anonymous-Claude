import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936PrimeIffScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart21
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs294
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart31
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart57
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936Surj8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart73
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart26
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.IsOpenMapSchemesCurvesMem
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme82
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme92
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart27
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

theorem supp_iff_of_ideal_scheme_lem_38 {Y : Scheme.{u}} (K : Y.IdealSheafData) (V : Y.Opens)
    (v : ↥V.toScheme) :
    v ∈ (idealSchemeIdealDef_4 K V).support ↔ V.ι v ∈ K.support := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_962]
  have h : (↑(K.comap V.ι).support : Set ↥V.toScheme) = ⇑V.ι ⁻¹' (↑K.support : Set ↥Y) :=
    supp_eq_of_ideal_scheme_lem_34 V.ι K
  exact Set.ext_iff.mp h v

theorem supp_iff_of_ideal_scheme_lem_18 {Y : Scheme.{u}} (K : Y.IdealSheafData) (V : Y.Opens)
    (v : ↥V.toScheme) :
    v ∉ (idealSchemeIdealDef_4 K V).support ↔ V.ι v ∉ K.support :=
  not_congr (supp_iff_of_ideal_scheme_lem_38 K V v)

theorem schemes_curves_mem_of_ideal_supp_lem_8 {X X₁ : Scheme.{u}}
    [IsLocallyNoetherian X₁] (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (x₁ : ↥X₁)
    (hx₁ : π x₁ ∉ Z.support) :
    ∃ V : X₁.Opens, x₁ ∈ V ∧
      idealSchemeIdealDef_4 (D.comap π) V =
        idealSchemeIdealDef_4 (idealIdealSchemeDef_4 π Z D) V * idealSchemeIdealDef_4 (idealIdealSchemeDef_24 π Z) V ^ 1 := by
  refine ⟨π ⁻¹ᵁ Z.support.compl, hx₁, ?_⟩
  rw [schemes_curves_eq_of_ideal_supp_lem_36 π Z D _ le_rfl,
    schemes_curves_eq_of_ideal_supp_lem_52 π Z _ le_rfl, pow_one,
    Scheme.IdealSheafData.mul_top]

theorem supp_subset_of_ideal_scheme_lem_14 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) {U : X.Opens} {m : ℕ} (c : SchemesCurvesNs632 p U m)
    (Z D : X.IdealSheafData) (S : Finset (Fin m)) (j : Fin m) (hj : j ∈ S)
    (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S)
    (hD : idealSchemeIdealDef_4 D U = c.mvpolyPolyIdealDef_54 {j}) :
    (↑Z.support : Set ↥X) ∩ (U : Set ↥X) ⊆ (↑D.support : Set ↥X) := by
  have hle : idealSchemeIdealDef_4 D U ≤ idealSchemeIdealDef_4 Z U := by
    rw [hD, IsConvexMeasureExistsPred82]
    exact c.schemes_curves_le_of_scheme_lem_10 (Finset.singleton_subset_iff.mpr hj)
  intro x hx
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v : ↥U.toScheme, U.ι v = x := ⟨⟨x, hx.2⟩, rfl⟩
  have h1 : v ∈ (idealSchemeIdealDef_4 Z U).support := by
    rw [supp_iff_of_ideal_scheme_lem_38, core_arithmetic_eq_lem_15176]
    exact hx.1
  have h2 : v ∈ (idealSchemeIdealDef_4 D U).support := Scheme.IdealSheafData.support_antitone hle h1
  rw [supp_iff_of_ideal_scheme_lem_38, core_arithmetic_eq_lem_15176] at h2
  exact h2

theorem supp_subset_of_ideal_lem_2 {X : Scheme.{u}} {k : Type u}
    [Field k] [NoetherianSpace ↥X] (p : X ⟶ Spec (CommRingCat.of k)) {U : X.Opens}
    (hU : IsAffineOpen U) {m : ℕ} (c : SchemesCurvesNs632 p U m) (Z D : X.IdealSheafData)
    (S : Finset (Fin m)) (j : Fin m) (hj : j ∉ S)
    (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S)
    (hD : idealSchemeIdealDef_4 D U = c.mvpolyPolyIdealDef_54 {j})
    (x : ↥X) (hxU : x ∈ U) (h_step_hyp_54742 : x ∈ Z.support) :
    ¬ ((↑Z.support : Set ↥X) ∩ (U : Set ↥X) ⊆ (↑D.support : Set ↥X)) := by
  intro hsub
  obtain ⟨i, hi⟩ := card_eq_lem_482 m S hj
  have hD' : idealSchemeIdealDef_4 D U = c.mvpolyPolyIdealDef_54 {cardDef_80 m S i} := by
    rw [hi]; exact hD
  have hG : idealSchemeIdealDef_4 (D.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U)
      = (c.cardIdealDef hU Z S IsConvexMeasureExistsPred82).mvpolyPolyIdealDef_54 {i} :=
    c.schemes_curves_eq_of_ideal_card_lem_6 hU Z S IsConvexMeasureExistsPred82 i D hD'
  have h_step_hyp_53988 : SchemesCurvesNs714 (idealSchemeIdealDef_4 (D.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U)) := by
    refine schemes_curves_prop_of_ideal_lem_92
      (p := (Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p)) _ ?_
    intro y
    refine ⟨⊤, trivial, m - S.card, (c.cardIdealDef hU Z S IsConvexMeasureExistsPred82).schemeDef_70 ⊤,
      Or.inr ⟨i, ?_⟩⟩
    rw [hG]
    exact (c.cardIdealDef hU Z S IsConvexMeasureExistsPred82).schemes_curves_eq_of_scheme_lem_1118 ⊤ {i}
  have core_arithmetic_eq_lem_7230 : ∀ y : ↥(Z.subschemeι ⁻¹ᵁ U).toScheme,
      y ∈ (idealSchemeIdealDef_4 (D.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U)).support := by
    intro y
    rw [supp_iff_of_ideal_scheme_lem_38]
    have hyU : Z.subschemeι ((Z.subschemeι ⁻¹ᵁ U).ι y) ∈ (U : Set ↥X) := y.2
    have h_step_hyp_43908 : Z.subschemeι ((Z.subschemeι ⁻¹ᵁ U).ι y) ∈ (↑Z.support : Set ↥X) := by
      rw [← Scheme.IdealSheafData.range_subschemeι Z]
      exact Set.mem_range_self _
    have hmem : Z.subschemeι ((Z.subschemeι ⁻¹ᵁ U).ι y) ∈ (↑D.support : Set ↥X) :=
      hsub ⟨h_step_hyp_43908, hyU⟩
    have h2 : ((Z.subschemeι ⁻¹ᵁ U).ι y) ∈
        (↑(D.comap Z.subschemeι).support : Set ↥Z.subscheme) := by
      rw [supp_eq_of_ideal_scheme_lem_34 Z.subschemeι D]
      exact hmem
    exact h2
  obtain ⟨z, hz⟩ : ∃ z : ↥Z.subscheme, Z.subschemeι z = x := by
    have hxr : x ∈ Set.range (⇑Z.subschemeι) := by
      rw [Scheme.IdealSheafData.range_subschemeι Z]
      exact h_step_hyp_54742
    exact hxr
  have h_mem_hyp_1992 : z ∈ Z.subschemeι ⁻¹ᵁ U := by
    show Z.subschemeι z ∈ U
    rw [hz]
    exact hxU
  obtain ⟨y₀, -⟩ : ∃ y₀ : ↥(Z.subschemeι ⁻¹ᵁ U).toScheme, (Z.subschemeι ⁻¹ᵁ U).ι y₀ = z :=
    ⟨⟨z, h_mem_hyp_1992⟩, rfl⟩
  exact h_step_hyp_53988.supp_subset_of_ideal_scheme_lem_26
    (irreducibleComponent_mem_irreducibleComponents y₀) (fun w _ => core_arithmetic_eq_lem_7230 w)

theorem supp_iff_of_ideal_scheme_lem_6 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ Z : T.scheme.IdealSheafData,
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.schemesCurvesDef_52) →
      SchemesCurvesBaseNs2 T.schemesCurvesDef_52 Z T.boundary →
      ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), SchemesCurvesNs742 π Z →
      ∀ D ∈ T.boundary, ∀ x' : ↥X',
        ∃ (U' : X'.Opens) (ε : ℕ), x' ∈ U' ∧ (ε = 0 ∨ ε = 1) ∧
          (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
            ((↑Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme)) ⊆ (↑D.support : Set ↥T.scheme)) ∧
          (D.comap π).comap U'.ι =
            (idealIdealSchemeDef_4 π Z D).comap U'.ι * ((idealIdealSchemeDef_24 π Z).comap U'.ι) ^ ε := by
  intro T hV Z h_step_hyp_22436 h_step_hyp_59650 X' π hπ D hD x'
  have : AlgebraicGeometry.IsNoetherian T.scheme := hV.schemes_curves_eq_lem_40
  have : NoetherianSpace ↥T.scheme := inferInstance
  have : AlgebraicGeometry.IsNoetherian X' := schemes_curves_prop_of_ideal_scheme_lem_56 hπ
  have : AlgebraicGeometry.IsLocallyNoetherian X' := inferInstance
  by_cases hx : π x' ∈ Z.support
  · obtain ⟨U, hxU, m, c, a, S, h_step_hyp_4160, hnone, hsome, hZU⟩ := h_step_hyp_59650.convex_measure_exists_lem_112 hx
    obtain ⟨i, hi, h_le_hyp_12454⟩ := List.mem_iff_getElem.mp hD
    have hx'U : x' ∈ π ⁻¹ᵁ U := hxU
    obtain ⟨s, hs, B, h_step_hyp_54048⟩ :
        ∃ (s : Fin m) (_ : s ∈ S) (B : SchemesCurvesNs294 π c S s), x' ∈ B.domain := by
      obtain ⟨s, hs, hmem⟩ := schemes_curves_exists_of_ideal_scheme_lem_2 π c S hπ hZU x' hx'U
      exact ⟨s, hs, _, hmem⟩
    cases hai : a i with
    | none =>
      have h_step_hyp_874 : idealSchemeIdealDef_4 D U = ⊤ := by
        have h1 := hnone i hi hai
        rwa [h_le_hyp_12454] at h1
      refine ⟨B.domain, 0, h_step_hyp_54048, Or.inl rfl, ?_, ?_⟩
      · refine ⟨fun h0 => absurd h0 (by omega), fun hV' => ?_⟩
        obtain ⟨V, hxV, h_step_hyp_61544⟩ := hV'
        exact absurd (h_step_hyp_61544 ⟨hx, hxV⟩)
          (supp_prop_of_ideal_scheme_lem_6 D U _ hxU h_step_hyp_874)
      · show idealSchemeIdealDef_4 (D.comap π) B.domain =
          idealSchemeIdealDef_4 (idealIdealSchemeDef_4 π Z D) B.domain *
            idealSchemeIdealDef_4 (idealIdealSchemeDef_24 π Z) B.domain ^ 0
        rw [B.schemes_curves_eq_of_ideal_lem_494 D h_step_hyp_874, B.schemes_curves_eq_of_ideal_lem_508 Z D h_step_hyp_874,
          pow_zero, mul_one]
    | some t =>
      have h_step_hyp_40914 : idealSchemeIdealDef_4 D U = c.mvpolyPolyIdealDef_54 {t} := by
        have h1 := hsome i hi t hai
        rwa [h_le_hyp_12454] at h1
      by_cases htS : t ∈ S
      · by_cases primeSpectrumIdealPrimeDef : t = s
        · rw [primeSpectrumIdealPrimeDef] at h_step_hyp_40914
          have polynomialRingsDef_1086 : ∃ V : T.scheme.Opens, π x' ∈ V ∧
              ((↑Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme)) ⊆
                (↑D.support : Set ↥T.scheme) :=
            ⟨U, hxU,
              supp_subset_of_ideal_scheme_lem_14 T.schemesCurvesDef_52 c Z D S s hs hZU h_step_hyp_40914⟩
          refine ⟨B.domain, 1, h_step_hyp_54048, Or.inr rfl, ⟨fun _ => polynomialRingsDef_1086, fun _ => rfl⟩, ?_⟩
          show idealSchemeIdealDef_4 (D.comap π) B.domain =
            idealSchemeIdealDef_4 (idealIdealSchemeDef_4 π Z D) B.domain *
              idealSchemeIdealDef_4 (idealIdealSchemeDef_24 π Z) B.domain ^ 1
          rw [B.schemes_curves_eq_of_ideal_lem_510 D h_step_hyp_40914,
            B.schemes_curves_eq_of_ideal_lem_218 Z D hs hZU h_step_hyp_40914,
            B.schemes_curves_dvd_of_ideal_scheme_lem_2 Z hs hZU, pow_one,
            Scheme.IdealSheafData.top_mul]
        · have polynomialRingsDef_1086 : ∃ V : T.scheme.Opens, π x' ∈ V ∧
              ((↑Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme)) ⊆
                (↑D.support : Set ↥T.scheme) :=
            ⟨U, hxU,
              supp_subset_of_ideal_scheme_lem_14 T.schemesCurvesDef_52 c Z D S t htS hZU h_step_hyp_40914⟩
          refine ⟨B.domain, 1, h_step_hyp_54048, Or.inr rfl, ⟨fun _ => polynomialRingsDef_1086, fun _ => rfl⟩, ?_⟩
          show idealSchemeIdealDef_4 (D.comap π) B.domain =
            idealSchemeIdealDef_4 (idealIdealSchemeDef_4 π Z D) B.domain *
              idealSchemeIdealDef_4 (idealIdealSchemeDef_24 π Z) B.domain ^ 1
          rw [B.schemes_curves_eq_of_ideal_lem_356 D t htS primeSpectrumIdealPrimeDef h_step_hyp_40914,
            B.schemes_curves_eq_of_ideal_lem_92 Z D hs hZU t htS primeSpectrumIdealPrimeDef h_step_hyp_40914,
            B.schemes_curves_dvd_of_ideal_scheme_lem_2 Z hs hZU, pow_one]
      · refine ⟨B.domain, 0, h_step_hyp_54048, Or.inl rfl, ?_, ?_⟩
        · refine ⟨fun h0 => absurd h0 (by omega), fun hV' => ?_⟩
          exfalso
          obtain ⟨V, hxV, h_step_hyp_61544⟩ := hV'
          obtain ⟨W, hxW, h_le_hyp_9018⟩ :
              ∃ W : T.scheme.affineOpens, π x' ∈ W.1 ∧ W.1 ≤ U ⊓ V := by
            apply Scheme.schemes_curves_le_of_scheme_lem_50
            exact (⟨hxU, hxV⟩ : π x' ∈ U ⊓ V)
          have hWU : W.1 ≤ U := h_le_hyp_9018.trans inf_le_left
          have hWV : W.1 ≤ V := h_le_hyp_9018.trans inf_le_right
          have hZW := schemes_curves_eq_of_ideal_lem_314 hWU c Z S hZU
          have h_step_hyp_6494 := schemes_curves_eq_of_ideal_lem_314 hWU c D {t} h_step_hyp_40914
          refine supp_subset_of_ideal_lem_2 T.schemesCurvesDef_52 W.2
            (c.core_arithmetic_prop_of_inj_lem hWU) Z D S t htS hZW h_step_hyp_6494 (π x') hxW hx ?_
          intro w hw
          exact h_step_hyp_61544 ⟨hw.1, SetLike.coe_subset_coe.mpr hWV hw.2⟩
        · show idealSchemeIdealDef_4 (D.comap π) B.domain =
            idealSchemeIdealDef_4 (idealIdealSchemeDef_4 π Z D) B.domain *
              idealSchemeIdealDef_4 (idealIdealSchemeDef_24 π Z) B.domain ^ 0
          rw [B.schemes_curves_eq_of_ideal_lem_302 D t htS h_step_hyp_40914,
            B.schemes_curves_eq_of_ideal_lem_318 Z D hs hZU t htS h_step_hyp_40914, pow_zero, mul_one]
  · obtain ⟨V, hxV, h_step_hyp_53082⟩ := schemes_curves_mem_of_ideal_supp_lem_8 π Z D x' hx
    refine ⟨V, 1, hxV, Or.inr rfl, ?_, h_step_hyp_53082⟩
    refine ⟨fun _ => ⟨Z.support.compl, hx, ?_⟩, fun _ => rfl⟩
    intro y hy
    exact absurd hy.1 hy.2

end SchemesCurvesNs936

end
