import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppSchemePart5
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs294
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart31
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart57
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart26
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_eq_of_ideal_supp_lem_50 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (V : X₁.Opens) (hV : V ≤ π ⁻¹ᵁ Z.support.compl) :
    Z.comap (V.ι ≫ π) = ⊤ := by
  refine schemes_curves_eq_of_ideal_supp_lem_40 _ Z fun x => ?_
  show π.base x.1 ∉ Z.support
  exact hV x.2

private theorem schemes_curves_dvd_of_ideal_scheme_lem_6 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (D : X.IdealSheafData) (W : X.Opens) :
    idealSchemeIdealDef_4 (D.comap π) (π ⁻¹ᵁ W) = (idealSchemeIdealDef_4 D W).comap (π ∣_ W) := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_962, schemes_curves_eq_of_ideal_scheme_lem_962, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι]

private theorem schemes_curves_eq_lem_14 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (E.map (idealIdealSchemeDef_4 π Z) ++ [idealIdealSchemeDef_24 π Z]).length = E.length + 1 := by
  simp

private theorem schemes_curves_eq_of_ideal_scheme_lem_1108 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) (i : ℕ) (hi : i < E.length)
    {h : i < (E.map (idealIdealSchemeDef_4 π Z) ++ [idealIdealSchemeDef_24 π Z]).length} :
    (E.map (idealIdealSchemeDef_4 π Z) ++ [idealIdealSchemeDef_24 π Z])[i]'h
      = idealIdealSchemeDef_4 π Z (E[i]'hi) := by
  rw [List.getElem_append_left (by simpa using hi)]
  simp

private theorem schemes_curves_eq_of_ideal_scheme_lem_1040 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData)
    {h : E.length < (E.map (idealIdealSchemeDef_4 π Z) ++ [idealIdealSchemeDef_24 π Z]).length} :
    (E.map (idealIdealSchemeDef_4 π Z) ++ [idealIdealSchemeDef_24 π Z])[E.length]'h
      = idealIdealSchemeDef_24 π Z := by
  rw [List.getElem_append_right (by simp)]
  simp

theorem schemes_curves_dvd_of_ideal_supp_lem {X X₁ : Scheme.{u}} {π : X₁ ⟶ X}
    {Z : X.IdealSheafData} (hπ : SchemesCurvesNs742 π Z) (W : X.Opens)
    (hW : ∀ x : X, x ∈ W → x ∉ Z.support) :
    IsIso (π ∣_ W) := by
  have h1 := hπ.core_arithmetic_prop_of_inj_lem W
  have h2 : Z.comap (Scheme.Opens.ι W) = ⊤ := by
    refine schemes_curves_eq_of_ideal_supp_lem_40 _ Z fun x => ?_
    show x.1 ∉ Z.support
    exact hW x.1 x.2
  rw [h2] at h1
  exact h1.schemes_curves_prop_of_ideal_scheme_lem_276

theorem schemes_curves_eq_of_ideal_supp_lem_36 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (schemeIdealSchemeDef_16 π Z D)]
    (V : X₁.Opens) (hV : V ≤ π ⁻¹ᵁ Z.support.compl) :
    idealSchemeIdealDef_4 (idealIdealSchemeDef_4 π Z D) V = idealSchemeIdealDef_4 (D.comap π) V := by
  have := schemes_curves_prop_of_ideal_scheme_lem_248 π Z D V
  have IsConvexMeasureExistsPred82 : Z.comap (V.ι ≫ π) = ⊤ := schemes_curves_eq_of_ideal_supp_lem_50 π Z V hV
  rw [schemes_curves_eq_of_ideal_scheme_lem_514 π Z D V, schemes_curves_eq_of_ideal_scheme_lem_962, ← Scheme.IdealSheafData.comap_comp]
  refine Scheme.IdealSheafData.ext ?_
  funext W
  exact schemes_curves_eq_of_ideal_scheme_lem_652 (V.ι ≫ π) Z D W 1 (by simp [IsConvexMeasureExistsPred82]) isUnit_one

theorem schemes_curves_eq_of_ideal_supp_lem {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (schemeIdealSchemeDef_16 π Z D)]
    (V : X₁.Opens) (hV : ∀ x : X₁, x ∈ V → π.base x ∉ Z.support) :
    idealSchemeIdealDef_4 (idealIdealSchemeDef_4 π Z D) V = idealSchemeIdealDef_4 (D.comap π) V := by
  refine schemes_curves_eq_of_ideal_supp_lem_36 π Z D V ?_
  intro x hx
  exact hV x hx

theorem schemes_curves_eq_of_ideal_supp_lem_52 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (V : X₁.Opens) (hV : V ≤ π ⁻¹ᵁ Z.support.compl) :
    idealSchemeIdealDef_4 (idealIdealSchemeDef_24 π Z) V = ⊤ := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_962, schemes_curves_eq_of_ideal_scheme_lem_404, ← Scheme.IdealSheafData.comap_comp]
  exact schemes_curves_eq_of_ideal_supp_lem_50 π Z V hV

theorem schemes_curves_eq_of_ideal_supp_lem_18 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (V : X₁.Opens)
    (hV : ∀ x : X₁, x ∈ V → π.base x ∉ Z.support) :
    idealSchemeIdealDef_4 (idealIdealSchemeDef_24 π Z) V = ⊤ := by
  refine schemes_curves_eq_of_ideal_supp_lem_52 π Z V ?_
  intro x hx
  exact hV x hx

theorem schemes_curves_prop_of_ideal_supp_lem_24 {X X₁ : Scheme.{u}} {k : Type u}
    [Field k] [NoetherianSpace X₁] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (hπ : SchemesCurvesNs742 π Z)
    (h_step_hyp_29334 : SchemesCurvesBaseNs2 p Z E) (x₁ : X₁) (hx₁ : π.base x₁ ∈ Z.support) :
    SchemesCurvesNs908 (π ≫ p) (E.map (idealIdealSchemeDef_4 π Z) ++ [idealIdealSchemeDef_24 π Z]) x₁ := by
  classical
  have h_step_hyp_33920 : ∀ D : X.IdealSheafData, QuasiCompact (schemeIdealSchemeDef_16 π Z D) :=
    fun D => schemes_curves_prop_of_ideal_scheme_lem_108 π Z D
  unfold SchemesCurvesBaseNs2 at h_step_hyp_29334
  obtain ⟨U, hxU, m, c, a, S, polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406, polynomial_rings_eq_lem_5864, hZU⟩ := h_step_hyp_29334 _ hx₁
  have h_step_hyp_59856 : x₁ ∈ π ⁻¹ᵁ U := hxU
  obtain ⟨s, hs, h_mem_hyp_2140⟩ := schemes_curves_exists_of_ideal_scheme_lem_2 π c S hπ hZU x₁ h_step_hyp_59856
  set B := idealSchemeDef_106 π c S hπ hZU s hs with h_step_hyp_21066
  have hlen : (E.map (idealIdealSchemeDef_4 π Z) ++ [idealIdealSchemeDef_24 π Z]).length = E.length + 1 :=
    schemes_curves_eq_lem_14 π Z E
  unfold SchemesCurvesNs908
  refine ⟨B.domain, h_mem_hyp_2140, m, B.artin_galois_eq_lem_7100,
    fun i => if i = E.length then some s else if a i = some s then none else a i, ?_, ?_, ?_⟩
  · intro i hi j hj t hti matrix_linear_eq_lem_4026
    have h_le_hyp_12980 : (if i = E.length then some s else if a i = some s then none else a i) = some t :=
      hti
    have h_eq_hyp_568 : (if j = E.length then some s else if a j = some s then none else a j) = some t :=
      matrix_linear_eq_lem_4026
    rw [hlen] at hi hj
    by_cases h_lt_hyp_1496 : i = E.length
    · by_cases h_le_hyp_9772 : j = E.length
      · rw [h_lt_hyp_1496, h_le_hyp_9772]
      · exfalso
        rw [if_pos h_lt_hyp_1496] at h_le_hyp_12980
        rw [if_neg h_le_hyp_9772] at h_eq_hyp_568
        have primeSpectrumIdealPrimeDef : s = t := Option.some.inj h_le_hyp_12980
        by_cases haj : a j = some s
        · rw [if_pos haj] at h_eq_hyp_568
          simp at h_eq_hyp_568
        · rw [if_neg haj] at h_eq_hyp_568
          exact haj (by rw [h_eq_hyp_568, ← primeSpectrumIdealPrimeDef])
    · by_cases h_le_hyp_9772 : j = E.length
      · exfalso
        rw [if_pos h_le_hyp_9772] at h_eq_hyp_568
        rw [if_neg h_lt_hyp_1496] at h_le_hyp_12980
        have primeSpectrumIdealPrimeDef : s = t := Option.some.inj h_eq_hyp_568
        by_cases hai : a i = some s
        · rw [if_pos hai] at h_le_hyp_12980
          simp at h_le_hyp_12980
        · rw [if_neg hai] at h_le_hyp_12980
          exact hai (by rw [h_le_hyp_12980, ← primeSpectrumIdealPrimeDef])
      · rw [if_neg h_lt_hyp_1496] at h_le_hyp_12980
        rw [if_neg h_le_hyp_9772] at h_eq_hyp_568
        by_cases hai : a i = some s
        · rw [if_pos hai] at h_le_hyp_12980
          simp at h_le_hyp_12980
        · rw [if_neg hai] at h_le_hyp_12980
          by_cases haj : a j = some s
          · rw [if_pos haj] at h_eq_hyp_568
            simp at h_eq_hyp_568
          · rw [if_neg haj] at h_eq_hyp_568
            exact polynomial_rings_lt_lem_106 i (by omega) j (by omega) t h_le_hyp_12980 h_eq_hyp_568
  · intro i h hnone
    have h_mem_hyp_3240 : (if i = E.length then some s else if a i = some s then none else a i) = none :=
      hnone
    have h_card_hyp_132 : i < E.length + 1 := by rw [hlen] at h; exact h
    by_cases h_lt_hyp_1496 : i = E.length
    · rw [if_pos h_lt_hyp_1496] at h_mem_hyp_3240
      simp at h_mem_hyp_3240
    · have hi : i < E.length := by omega
      rw [schemes_curves_eq_of_ideal_scheme_lem_1108 π Z E             i hi]
      rw [if_neg h_lt_hyp_1496] at h_mem_hyp_3240
      by_cases hai : a i = some s
      · have hD := polynomial_rings_eq_lem_5864 i hi s hai
        have hres := SchemesCurvesNs294.schemes_curves_eq_of_ideal_lem_444 B Z (E[i]'hi) hs hZU s hD
        simpa using hres
      · rw [if_neg hai] at h_mem_hyp_3240
        exact SchemesCurvesNs294.schemes_curves_eq_of_ideal_lem_508       B Z (E[i]'hi) (matrix_linear_eq_lem_2406 i hi h_mem_hyp_3240)
  · intro i h t hti
    have h_le_hyp_12980 : (if i = E.length then some s else if a i = some s then none else a i) = some t :=
      hti
    have h_card_hyp_132 : i < E.length + 1 := by rw [hlen] at h; exact h
    by_cases h_lt_hyp_1496 : i = E.length
    · subst h_lt_hyp_1496
      rw [schemes_curves_eq_of_ideal_scheme_lem_1040 π Z E]
      have primeSpectrumIdealPrimeDef : s = t := by simpa using h_le_hyp_12980
      rw [← primeSpectrumIdealPrimeDef]
      exact SchemesCurvesNs294.schemes_curves_dvd_of_ideal_scheme_lem_2 B Z hs hZU
    · have hi : i < E.length := by omega
      rw [schemes_curves_eq_of_ideal_scheme_lem_1108 π Z E             i hi]
      rw [if_neg h_lt_hyp_1496] at h_le_hyp_12980
      by_cases hai : a i = some s
      · rw [if_pos hai] at h_le_hyp_12980
        simp at h_le_hyp_12980
      · rw [if_neg hai] at h_le_hyp_12980
        have hD := polynomial_rings_eq_lem_5864 i hi t h_le_hyp_12980
        have primeSpectrumIdealPrimeDef : t ≠ s := by
          intro hh
          exact hai (by rw [h_le_hyp_12980, hh])
        rw [SchemesCurvesNs294.schemes_curves_eq_of_ideal_lem_444         B Z (E[i]'hi) hs hZU t hD,
          if_neg primeSpectrumIdealPrimeDef]

theorem schemes_curves_prop_of_ideal_supp_lem_98 {X X₁ : Scheme.{u}} {k : Type u}
    [Field k] [NoetherianSpace X₁] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (hπ : SchemesCurvesNs742 π Z)
    (hE : SchemesCurvesNs108 p E) (x₁ : X₁) (hx₁ : π.base x₁ ∉ Z.support) :
    SchemesCurvesNs908 (π ≫ p) (E.map (idealIdealSchemeDef_4 π Z) ++ [idealIdealSchemeDef_24 π Z]) x₁ := by
  classical
  have h_step_hyp_33920 : ∀ D : X.IdealSheafData, QuasiCompact (schemeIdealSchemeDef_16 π Z D) :=
    fun D => schemes_curves_prop_of_ideal_scheme_lem_108 π Z D
  rw [schemes_curves_prop_of_ideal_scheme_lem_582] at hE
  obtain ⟨h_step_hyp_53036, hEpos⟩ := hE
  have hpos := hEpos (π.base x₁)
  unfold SchemesCurvesNs908 at hpos
  obtain ⟨U, hxU, m, c, a, polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406, polynomial_rings_eq_lem_5864⟩ := hpos
  have hWU : U ⊓ Z.support.compl ≤ U := inf_le_left
  have hiso : IsIso (π ∣_ (U ⊓ Z.support.compl)) :=
    schemes_curves_dvd_of_ideal_supp_lem hπ (U ⊓ Z.support.compl) (fun x hx => hx.2)
  have hxW : π.base x₁ ∈ U ⊓ Z.support.compl := ⟨hxU, hx₁⟩
  have h_step_hyp_33630 : (π ⁻¹ᵁ (U ⊓ Z.support.compl)) ≤ π ⁻¹ᵁ Z.support.compl := fun x hx => hx.2
  have hcs : ((π ∣_ (U ⊓ Z.support.compl)) ≫ (c.core_arithmetic_prop_of_inj_lem hWU).map) ≫ schemesCurvesDef_378 k m
      = (π ⁻¹ᵁ (U ⊓ Z.support.compl)).ι ≫ (π ≫ p) := by
    rw [Category.assoc, (c.core_arithmetic_prop_of_inj_lem hWU).val_fld_5964, ← Category.assoc, morphismRestrict_ι,
      Category.assoc]
  have het : Etale ((π ∣_ (U ⊓ Z.support.compl)) ≫ (c.core_arithmetic_prop_of_inj_lem hWU).map) := by
    have : IsIso (π ∣_ (U ⊓ Z.support.compl)) := hiso
    have : Etale (c.core_arithmetic_prop_of_inj_lem hWU).map := (c.core_arithmetic_prop_of_inj_lem hWU).val_fld_5402
    infer_instance
  have hlen : (E.map (idealIdealSchemeDef_4 π Z) ++ [idealIdealSchemeDef_24 π Z]).length = E.length + 1 :=
    schemes_curves_eq_lem_14 π Z E
  unfold SchemesCurvesNs908
  refine ⟨π ⁻¹ᵁ (U ⊓ Z.support.compl), hxW, m,
    ⟨(π ∣_ (U ⊓ Z.support.compl)) ≫ (c.core_arithmetic_prop_of_inj_lem hWU).map, hcs, het⟩,
    fun i => if i = E.length then none else a i, ?_, ?_, ?_⟩
  · intro i hi j hj t hti matrix_linear_eq_lem_4026
    have h_le_hyp_12980 : (if i = E.length then none else a i) = some t := hti
    have h_eq_hyp_568 : (if j = E.length then none else a j) = some t := matrix_linear_eq_lem_4026
    rw [hlen] at hi hj
    have h_lt_hyp_1496 : i ≠ E.length := by
      intro hh
      rw [if_pos hh] at h_le_hyp_12980
      simp at h_le_hyp_12980
    have h_le_hyp_9772 : j ≠ E.length := by
      intro hh
      rw [if_pos hh] at h_eq_hyp_568
      simp at h_eq_hyp_568
    rw [if_neg h_lt_hyp_1496] at h_le_hyp_12980
    rw [if_neg h_le_hyp_9772] at h_eq_hyp_568
    exact polynomial_rings_lt_lem_106 i (by omega) j (by omega) t h_le_hyp_12980 h_eq_hyp_568
  · intro i h hnone
    have h_card_hyp_132 : i < E.length + 1 := by rw [hlen] at h; exact h
    by_cases h_lt_hyp_1496 : i = E.length
    · subst h_lt_hyp_1496
      rw [schemes_curves_eq_of_ideal_scheme_lem_1040 π Z E]
      exact schemes_curves_eq_of_ideal_supp_lem_52 π Z _ h_step_hyp_33630
    · have hi : i < E.length := by omega
      have h_mem_hyp_3240 : (if i = E.length then none else a i) = none := hnone
      rw [if_neg h_lt_hyp_1496] at h_mem_hyp_3240
      rw [schemes_curves_eq_of_ideal_scheme_lem_1108 π Z E             i hi,
        schemes_curves_eq_of_ideal_supp_lem_36                     π Z (E[i]'hi) _ h_step_hyp_33630,
        schemes_curves_dvd_of_ideal_scheme_lem_6                     π (E[i]'hi) (U ⊓ Z.support.compl),
        schemes_curves_eq_of_ideal_scheme_lem_806 (E[i]'hi)           hWU (matrix_linear_eq_lem_2406 i hi h_mem_hyp_3240)]
      exact Scheme.IdealSheafData.comap_top _
  · intro i h t hti
    have h_le_hyp_12980 : (if i = E.length then none else a i) = some t := hti
    have h_card_hyp_132 : i < E.length + 1 := by rw [hlen] at h; exact h
    have h_lt_hyp_1496 : i ≠ E.length := by
      intro hh
      rw [if_pos hh] at h_le_hyp_12980
      simp at h_le_hyp_12980
    have hi : i < E.length := by omega
    rw [if_neg h_lt_hyp_1496] at h_le_hyp_12980
    rw [schemes_curves_eq_of_ideal_scheme_lem_1108 π Z E i hi,
      schemes_curves_eq_of_ideal_supp_lem_36 π Z (E[i]'hi) _ h_step_hyp_33630,
      schemes_curves_dvd_of_ideal_scheme_lem_6 π (E[i]'hi) (U ⊓ Z.support.compl),
      schemes_curves_eq_of_ideal_lem_314 hWU c (E[i]'hi) {t} (polynomial_rings_eq_lem_5864 i hi t h_le_hyp_12980)]
    simp only [SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210]
    exact (Scheme.IdealSheafData.comap_comp ..).symm

theorem schemes_curves_prop_of_ideal_scheme_lem_112 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    [NoetherianSpace X₁] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) (hπ : SchemesCurvesNs742 π Z) (hE : SchemesCurvesNs108 p E)
    (h_step_hyp_29334 : SchemesCurvesBaseNs2 p Z E) :
    SchemesCurvesNs108 (π ≫ p) (E.map (idealIdealSchemeDef_4 π Z) ++ [idealIdealSchemeDef_24 π Z]) := by
  classical
  have hat : ∀ x₁ : X₁,
      SchemesCurvesNs908 (π ≫ p) (E.map (idealIdealSchemeDef_4 π Z) ++ [idealIdealSchemeDef_24 π Z]) x₁ := by
    intro x₁
    by_cases hx : π.base x₁ ∈ Z.support
    · exact schemes_curves_prop_of_ideal_supp_lem_24 p π Z E hπ h_step_hyp_29334 x₁ hx
    · exact schemes_curves_prop_of_ideal_supp_lem_98 p π Z E hπ hE x₁ hx
  rw [schemes_curves_prop_of_ideal_scheme_lem_582]
  refine ⟨?_, hat⟩
  intro D hD
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hD
  refine schemes_curves_prop_of_ideal_lem_132 _ fun x₁ => ?_
  have hx := hat x₁
  unfold SchemesCurvesNs908 at hx
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := hx
  refine ⟨U, hxU, m, c, ?_⟩
  cases hai : a i with
  | none => exact Or.inl (h2 i hi hai)
  | some t => exact Or.inr ⟨t, h3 i hi t hai⟩

theorem schemes_curves_prop_of_ideal_scheme_lem_320 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    [NoetherianSpace X₁] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (H : X.IdealSheafData) (E : List X.IdealSheafData) (hπ : SchemesCurvesNs742 π Z)
    (hE : SchemesCurvesNs108 p (H :: E)) (h_step_hyp_29334 : SchemesCurvesBaseNs2 p Z (H :: E)) :
    SchemesCurvesNs108 (π ≫ p)
      (idealIdealSchemeDef_4 π Z H :: (E.map (idealIdealSchemeDef_4 π Z) ++ [idealIdealSchemeDef_24 π Z])) :=
  schemes_curves_prop_of_ideal_scheme_lem_112 p π Z (H :: E) hπ hE h_step_hyp_29334

end SchemesCurvesNs936

end
