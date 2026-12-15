import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart21
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SuppIffIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936Surj8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart73
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemeSchemesCurvesMem
import Reductions.SchemesCurves.IsOpenMapSchemesCurvesMem
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936CombinatoricsIdealIdeal14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSubset
import Reductions.SchemesCurves.SchemesCurvesNs936Closed12
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart14
import Reductions.SchemesCurves.SchemesCurvesNs936IrredSubset
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme92
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart27
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_eq_of_ideal_scheme_lem_180 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) (i : ℕ) (hi : i < L.length)
    (hi' : i < (L.map (idealIdealSchemeDef_4 π Z) ++ [idealIdealSchemeDef_24 π Z]).length) :
    (L.map (idealIdealSchemeDef_4 π Z) ++ [idealIdealSchemeDef_24 π Z])[i]'hi'
      = idealIdealSchemeDef_4 π Z (L[i]'hi) := by
  have h1 : i < (L.map (idealIdealSchemeDef_4 π Z)).length := by
    rw [List.length_map]; exact hi
  exact (List.getElem_append_left h1).trans (List.getElem_map _)

private theorem schemes_curves_eq_of_ideal_scheme_lem_22 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData)
    (hi' : L.length < (L.map (idealIdealSchemeDef_4 π Z) ++ [idealIdealSchemeDef_24 π Z]).length) :
    (L.map (idealIdealSchemeDef_4 π Z) ++ [idealIdealSchemeDef_24 π Z])[L.length]'hi'
      = idealIdealSchemeDef_24 π Z := by
  simp [List.getElem_append_right]

theorem schemes_curves_eq_of_ideal_scheme_lem_640 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) (j : Fin L.length) :
    (idealIdealSchemeDef_14 π Z L).get (idealSchemeDef_20 π Z L j) = idealIdealSchemeDef_4 π Z (L.get j) := by
  simp only [List.get_eq_getElem]
  exact schemes_curves_eq_of_ideal_scheme_lem_180 π Z L (j : ℕ) j.isLt _

theorem supp_iff_of_ideal_scheme_lem_36 {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (y : ↥Y) :
    y ∈ (idealIdealDef_14 L J).support ↔ ∀ j ∈ J, y ∈ (L.get j).support := by
  have hsup : ∀ A B : Y.IdealSheafData,
      y ∈ (A ⊔ B).support ↔ y ∈ A.support ∧ y ∈ B.support := by
    intro A B
    rw [Scheme.IdealSheafData.support_sup]
    exact Iff.rfl
  rw [schemes_curves_mem_of_ideal_lem_32]
  induction J using Finset.induction_on with
  | empty =>
      have hbot : (⨆ j ∈ (∅ : Finset (Fin L.length)), L.get j) = ⊥ := by simp
      rw [hbot]
      constructor
      · intro _ j hj
        exact absurd hj (Finset.notMem_empty j)
      · intro _
        rw [ideal_supp_iff_lem, ideal_eq_of_scheme_lem_90]
        exact bot_le
  | insert a s _ ih =>
      rw [Finset.iSup_insert, hsup, Finset.forall_mem_insert]
      exact and_congr_right fun _ => ih

theorem supp_iff_of_ideal_lem_10 {X X' : Scheme.{u}}
    [IsLocallyNoetherian X'] (π : X' ⟶ X) (Z D : X.IdealSheafData) (x' : ↥X')
    (hx' : π x' ∉ Z.support) :
    x' ∈ (idealIdealSchemeDef_4 π Z D).support ↔ π x' ∈ D.support := by
  have hsupp : ((idealIdealSchemeDef_4 π Z D).support : Set ↥X') =
      closure (⇑π.base ⁻¹' ((D.support : Set ↥X) \ (Z.support : Set ↥X))) :=
    supp_eq_of_ideal_scheme_lem_36 π Z D
  constructor
  · intro hx
    have h1 : x' ∈ closure (⇑π.base ⁻¹' ((D.support : Set ↥X) \ (Z.support : Set ↥X))) := by
      have h0 : x' ∈ ((idealIdealSchemeDef_4 π Z D).support : Set ↥X') := hx
      rw [hsupp] at h0
      exact h0
    have h2 : closure (⇑π.base ⁻¹' ((D.support : Set ↥X) \ (Z.support : Set ↥X)))
        ⊆ ⇑π.base ⁻¹' ((D.support : Set ↥X)) := by
      refine closure_minimal (fun y hy => hy.1) ?_
      exact (Scheme.IdealSheafData.support D).isClosed.preimage π.base.hom.continuous
    exact h2 h1
  · intro hx
    have h3 : x' ∈ ⇑π.base ⁻¹' ((D.support : Set ↥X) \ (Z.support : Set ↥X)) := ⟨hx, hx'⟩
    have h4 := subset_closure h3
    rw [← hsupp] at h4
    exact h4

theorem supp_iff_of_ideal_scheme_lem_34 (T : SchemesCurvesNs932.{u}) (X' : Scheme.{u})
    (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData)
    (J : Finset (Fin T.boundary.length)) (x' : ↥X') :
    x' ∈ (idealIdealDef_14 (idealIdealSchemeDef_14 π Z T.boundary)
            (Finset.image (idealSchemeDef_20 π Z T.boundary) J)).support ↔
      ∀ j ∈ J, x' ∈ (idealIdealSchemeDef_4 π Z (T.boundary.get j)).support := by
  rw [supp_iff_of_ideal_scheme_lem_36]
  constructor
  · intro h j hj
    have h1 := h (idealSchemeDef_20 π Z T.boundary j) (Finset.mem_image_of_mem _ hj)
    rwa [schemes_curves_eq_of_ideal_scheme_lem_640] at h1
  · intro h j' hj'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hj'
    rw [schemes_curves_eq_of_ideal_scheme_lem_640]
    exact h j hj

private theorem supp_iff_of_ideal_lem_6 {X X' : Scheme.{u}} [IsLocallyNoetherian X']
    (π : X' ⟶ X) (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (J : Finset (Fin L.length)) (x' : ↥X') (hx' : π x' ∉ Z.support) :
    x' ∈ (idealIdealDef_14 (idealIdealSchemeDef_14 π Z L) (J.image (idealSchemeDef_20 π Z L))).support ↔
      π x' ∈ (idealIdealDef_14 L J).support := by
  rw [supp_iff_of_ideal_scheme_lem_36, supp_iff_of_ideal_scheme_lem_36]
  constructor
  · intro h j hj
    have h1 := h (idealSchemeDef_20 π Z L j) (Finset.mem_image_of_mem _ hj)
    rw [schemes_curves_eq_of_ideal_scheme_lem_640] at h1
    exact (supp_iff_of_ideal_lem_10 π Z (L.get j) x' hx').mp h1
  · intro h j' hj'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hj'
    rw [schemes_curves_eq_of_ideal_scheme_lem_640]
    exact (supp_iff_of_ideal_lem_10 π Z (L.get j) x' hx').mpr (h j hj)

private theorem schemes_curves_prop_of_ideal_irred_lem_6
    (T : SchemesCurvesNs932.{u}) (Z : T.scheme.IdealSheafData)
    (h_step_hyp_48004 : SchemesCurvesBaseNs2 T.schemesCurvesDef_52 Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hπ : SchemesCurvesNs742 π Z)
    [IsLocallyNoetherian X'] [NoetherianSpace ↥X']
    (J : Finset (Fin T.boundary.length)) (C' : Set ↥X')
    (h_irred_hyp_46 : IsIrreducible C')
    (h_subset_hyp_64 : C' ⊆ (↑(idealIdealDef_14 (idealIdealSchemeDef_14 π Z T.boundary)
        (J.image (idealSchemeDef_20 π Z T.boundary))).support : Set ↥X'))
    (h_step_hyp_18444 : ∀ D : Set ↥X', IsIrreducible D → C' ⊆ D →
        D ⊆ (↑(idealIdealDef_14 (idealIdealSchemeDef_14 π Z T.boundary)
          (J.image (idealSchemeDef_20 π Z T.boundary))).support : Set ↥X') → D = C')
    (val_fld_48 : ↥X') (h_step_hyp_30254 : IsGenericPoint val_fld_48 C') :
    val_fld_48 ∉ (idealIdealSchemeDef_24 π Z).support := by
  intro hmem
  have h_supp_mem_hyp_30 : π val_fld_48 ∈ Z.support := by
    have h0 : val_fld_48 ∈ (↑(Z.comap π).support : Set ↥X') := hmem
    rw [supp_eq_of_ideal_scheme_lem_34 π Z] at h0
    exact h0
  have h_mem_hyp_1236 : val_fld_48 ∈ (idealIdealDef_14 (idealIdealSchemeDef_14 π Z T.boundary)
      (J.image (idealSchemeDef_20 π Z T.boundary))).support := h_subset_hyp_64 h_step_hyp_30254.mem
  have hpos := schemes_curves_prop_of_ideal_supp_lem_24
    T.schemesCurvesDef_52 π Z T.boundary hπ h_step_hyp_48004 val_fld_48 h_supp_mem_hyp_30
  obtain ⟨U, h_mem_hyp_1244, m, c, a, hinj, hnone, hsome⟩ := hpos
  have hlen : (T.boundary.map (idealIdealSchemeDef_4 π Z) ++ [idealIdealSchemeDef_24 π Z]).length
      = T.boundary.length + 1 := by simp
  have hnlt : T.boundary.length
      < (T.boundary.map (idealIdealSchemeDef_4 π Z) ++ [idealIdealSchemeDef_24 π Z]).length := by
    rw [hlen]; exact Nat.lt_succ_self _
  have h_step_hyp_9636 :
      (T.boundary.map (idealIdealSchemeDef_4 π Z) ++ [idealIdealSchemeDef_24 π Z])[T.boundary.length]'hnlt
        = idealIdealSchemeDef_24 π Z := schemes_curves_eq_of_ideal_scheme_lem_22 π Z T.boundary hnlt
  have hexists : ∃ t : Fin m, a T.boundary.length = some t := by
    cases hh : a T.boundary.length with
    | none =>
        exfalso
        have h0 := hnone T.boundary.length hnlt hh
        rw [h_step_hyp_9636] at h0
        exact supp_prop_of_ideal_scheme_lem_6 (idealIdealSchemeDef_24 π Z) U val_fld_48 h_mem_hyp_1244 h0 hmem
    | some t => exact ⟨t, rfl⟩
  obtain ⟨t₀, h_step_hyp_35900⟩ := hexists
  have h_log_sum_mem_hyp_12 : idealSchemeIdealDef_4 (idealIdealSchemeDef_24 π Z) U = c.mvpolyPolyIdealDef_54 {t₀} := by
    have h0 := hsome T.boundary.length hnlt t₀ h_step_hyp_35900
    rwa [h_step_hyp_9636] at h0
  have h_step_hyp_49644 : ∀ j : Fin T.boundary.length, ∃ t : Fin m,
      j ∈ J → (a (j : ℕ) = some t ∧
        idealSchemeIdealDef_4 (idealIdealSchemeDef_4 π Z (T.boundary.get j)) U = c.mvpolyPolyIdealDef_54 {t}) := by
    intro j
    by_cases hj : j ∈ J
    · have h_lt_hyp_788 : (j : ℕ)
          < (T.boundary.map (idealIdealSchemeDef_4 π Z) ++ [idealIdealSchemeDef_24 π Z]).length := by
        rw [hlen]; exact Nat.lt_succ_of_lt j.isLt
      have h_coeff_hyp_82 : (T.boundary.map (idealIdealSchemeDef_4 π Z)
            ++ [idealIdealSchemeDef_24 π Z])[(j : ℕ)]'h_lt_hyp_788
          = idealIdealSchemeDef_4 π Z (T.boundary.get j) := by
        rw [List.get_eq_getElem]
        exact schemes_curves_eq_of_ideal_scheme_lem_180 π Z T.boundary (j : ℕ) j.isLt h_lt_hyp_788
      have h_mem_hyp_2342 : val_fld_48 ∈ (idealIdealSchemeDef_4 π Z (T.boundary.get j)).support :=
        (supp_iff_of_ideal_scheme_lem_34 T X' π Z J val_fld_48).mp h_mem_hyp_1236 j hj
      cases hh : a (j : ℕ) with
      | none =>
          exfalso
          have h0 := hnone (j : ℕ) h_lt_hyp_788 hh
          rw [h_coeff_hyp_82] at h0
          exact supp_prop_of_ideal_scheme_lem_6 _ U val_fld_48 h_mem_hyp_1244 h0 h_mem_hyp_2342
      | some t =>
          refine ⟨t, fun _ => ⟨rfl, ?_⟩⟩
          have h0 := hsome (j : ℕ) h_lt_hyp_788 t hh
          rwa [h_coeff_hyp_82] at h0
    · exact ⟨t₀, fun h => absurd h hj⟩
  choose h_step_hyp_3128 h_step_hyp_13710 using h_step_hyp_49644
  have h_step_hyp_39900 : t₀ ∉ J.image h_step_hyp_3128 := by
    intro hcon
    obtain ⟨j, hj, h_step_hyp_17044⟩ := Finset.mem_image.mp hcon
    have h1 : a (j : ℕ) = some t₀ := by rw [(h_step_hyp_13710 j hj).1, h_step_hyp_17044]
    have h_lt_hyp_788 : (j : ℕ)
        < (T.boundary.map (idealIdealSchemeDef_4 π Z) ++ [idealIdealSchemeDef_24 π Z]).length := by
      rw [hlen]; exact Nat.lt_succ_of_lt j.isLt
    have h2 := hinj (j : ℕ) h_lt_hyp_788 T.boundary.length hnlt t₀ h1 h_step_hyp_35900
    exact absurd h2 (Nat.ne_of_lt j.isLt)
  have h_eq_hyp_5526 : idealSchemeIdealDef_4 (idealIdealDef_14 (idealIdealSchemeDef_14 π Z T.boundary)
        (J.image (idealSchemeDef_20 π Z T.boundary))) U
      = ⨆ j' ∈ J.image (idealSchemeDef_20 π Z T.boundary),
          idealSchemeIdealDef_4 ((idealIdealSchemeDef_14 π Z T.boundary).get j') U := by
    rw [schemes_curves_mem_of_ideal_lem_32]
    exact SchemesCurvesNs164.schemes_curves_mem_of_ideal_scheme_lem U
      (fun j' => (idealIdealSchemeDef_14 π Z T.boundary).get j') _
  have h_lt_hyp_2028 : (⨆ j' ∈ J.image (idealSchemeDef_20 π Z T.boundary),
          idealSchemeIdealDef_4 ((idealIdealSchemeDef_14 π Z T.boundary).get j') U)
      = ⨆ j ∈ J, idealSchemeIdealDef_4
          ((idealIdealSchemeDef_14 π Z T.boundary).get (idealSchemeDef_20 π Z T.boundary j)) U :=
    Finset.iSup_finset_image
  have h_norm_eq_hyp_12 : (⨆ j ∈ J, idealSchemeIdealDef_4
          ((idealIdealSchemeDef_14 π Z T.boundary).get (idealSchemeDef_20 π Z T.boundary j)) U)
      = ⨆ j ∈ J, c.mvpolyPolyIdealDef_54 {h_step_hyp_3128 j} := by
    refine iSup_congr fun j => iSup_congr fun hj => ?_
    rw [schemes_curves_eq_of_ideal_scheme_lem_640]
    exact (h_step_hyp_13710 j hj).2
  have h_mem_hyp_2938 : (⨆ j ∈ J, c.mvpolyPolyIdealDef_54 {h_step_hyp_3128 j}) = c.mvpolyPolyIdealDef_54 (J.image h_step_hyp_3128) := by
    rw [SchemesCurvesNs164.schemes_curves_mem_of_scheme_lem_8, Finset.iSup_finset_image]
  have hZU : idealSchemeIdealDef_4 (idealIdealDef_14 (idealIdealSchemeDef_14 π Z T.boundary)
        (J.image (idealSchemeDef_20 π Z T.boundary))) U = c.mvpolyPolyIdealDef_54 (J.image h_step_hyp_3128) :=
    h_eq_hyp_5526.trans (h_lt_hyp_2028.trans (h_norm_eq_hyp_12.trans h_mem_hyp_2938))
  obtain ⟨O, h_step_hyp_26792, h_step_hyp_19804, h_step_hyp_58366⟩ := schemes_curves_subset_of_closed_irred_lem
    ((↑(idealIdealDef_14 (idealIdealSchemeDef_14 π Z T.boundary)
        (J.image (idealSchemeDef_20 π Z T.boundary))).support : Set ↥X'))
    (Scheme.IdealSheafData.support (idealIdealDef_14 (idealIdealSchemeDef_14 π Z T.boundary)
      (J.image (idealSchemeDef_20 π Z T.boundary)))).isClosed C' h_irred_hyp_46 h_subset_hyp_64 h_step_hyp_18444
  have h_mem_hyp_2298 : val_fld_48 ∈ O := by
    obtain ⟨y, h_mem_hyp_2612, hyA⟩ := h_step_hyp_19804
    exact (h_step_hyp_30254.mem_open_set_iff h_step_hyp_26792).mpr ⟨y, h_step_hyp_58366 ⟨h_mem_hyp_2612, hyA⟩, h_mem_hyp_2612⟩
  obtain ⟨V, h_mem_hyp_2106, h_step_hyp_33630⟩ :=
    AlgebraicGeometry.Scheme.schemes_curves_le_of_scheme_lem_50 (X := X') (x := val_fld_48)
      (U := U ⊓ ⟨O, h_step_hyp_26792⟩) ⟨h_mem_hyp_1244, h_mem_hyp_2298⟩
  have hVU : (V : X'.Opens) ≤ U := le_trans h_step_hyp_33630 inf_le_left
  have h_step_hyp_16490 : idealSchemeIdealDef_4 (idealIdealDef_14 (idealIdealSchemeDef_14 π Z T.boundary)
        (J.image (idealSchemeDef_20 π Z T.boundary))) (V : X'.Opens)
      = (c.core_arithmetic_prop_of_inj_lem hVU).mvpolyPolyIdealDef_54 (J.image h_step_hyp_3128) :=
    schemes_curves_eq_of_ideal_lem_314 hVU c _ _ hZU
  have h_le_hyp_11556 : idealSchemeIdealDef_4 (idealIdealSchemeDef_24 π Z) (V : X'.Opens)
      = (c.core_arithmetic_prop_of_inj_lem hVU).mvpolyPolyIdealDef_54 {t₀} :=
    schemes_curves_eq_of_ideal_lem_314 hVU c _ _ h_log_sum_mem_hyp_12
  refine supp_subset_of_ideal_lem_2 (π ≫ T.schemesCurvesDef_52) V.2
    (c.core_arithmetic_prop_of_inj_lem hVU) _ _ (J.image h_step_hyp_3128) t₀ h_step_hyp_39900 h_step_hyp_16490 h_le_hyp_11556 val_fld_48 h_mem_hyp_2106 h_mem_hyp_1236 ?_
  rintro x ⟨hxA, hxV⟩
  have h_step_hyp_59856 := h_step_hyp_33630 hxV
  have h_eq_hyp_5250 : x ∈ O := h_step_hyp_59856.2
  have hCE : C' ⊆ (↑(idealIdealSchemeDef_24 π Z).support : Set ↥X') :=
    (h_step_hyp_30254.mem_closed_set_iff
      (Scheme.IdealSheafData.support (idealIdealSchemeDef_24 π Z)).isClosed).mp hmem
  exact hCE (h_step_hyp_58366 ⟨h_eq_hyp_5250, hxA⟩)

theorem scheme_mem_lem :
    ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
      ∀ (J₀ : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ mvpoly_poly_ideal_eq_lem_2 T.boundary J₀,
          ∀ (complex_analytic_eq_lem_858 : IsOpen (⇑(idealIdealDef_14 T.boundary J₀).subschemeι ⁻¹' ⋃₀ 𝒞)) (X' : Scheme.{u})
            (π : X' ⟶ T.scheme),
            SchemesCurvesNs742 π (idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858) →
              ∀ (J : Finset (Fin T.boundary.length)),
                ∀ C' ∈ mvpoly_poly_ideal_eq_lem_2
                      (idealIdealSchemeDef_14 π (idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858) T.boundary)
                      (Finset.image
                        (idealSchemeDef_20 π (idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858) T.boundary) J),
                  ∀ val_fld_48 : ↥X', IsGenericPoint val_fld_48 C' →
                    val_fld_48 ∉ (idealIdealSchemeDef_24 π (idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858)).support ∧
                      ∃ C ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary J,
                        C ∉ 𝒞 ∧
                          C' = closure (⇑π ⁻¹' C \
                              (↑(idealIdealSchemeDef_24 π
                                  (idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858)).support : Set ↥X')) ∧
                            ∀ ξ : ↥T.scheme, IsGenericPoint ξ C → π val_fld_48 = ξ := by
  intro T hT J₀ 𝒞 h𝒞 complex_analytic_eq_lem_858 X' π hπ J C' hC' val_fld_48 h_step_hyp_30254
  have : IsNoetherian T.scheme := hT.schemes_curves_eq_lem_40
  have : IsNoetherian X' := schemes_curves_prop_of_ideal_scheme_lem_56 hπ
  have : IsLocallyNoetherian X' := inferInstance
  have : NoetherianSpace ↥X' := inferInstance
  obtain ⟨h_irred_hyp_46, h_subset_hyp_64, h_step_hyp_18444⟩ := hC'
  have h_step_hyp_48004 : SchemesCurvesBaseNs2 T.schemesCurvesDef_52 (idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858) T.boundary :=
    SchemesCurvesNs620.schemes_curves_subset_lem T hT J₀ 𝒞 h𝒞 complex_analytic_eq_lem_858
  have h_step_hyp_33442 : val_fld_48 ∉ (idealIdealSchemeDef_24 π (idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858)).support :=
    schemes_curves_prop_of_ideal_irred_lem_6 T _ h_step_hyp_48004 X' π hπ J C' h_irred_hyp_46 h_subset_hyp_64 h_step_hyp_18444 val_fld_48 h_step_hyp_30254
  have h_step_hyp_53562 : π val_fld_48 ∉ (idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858).support := by
    intro hcon
    apply h_step_hyp_33442
    have h0 : val_fld_48 ∈ (↑((idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858).comap π).support : Set ↥X') := by
      rw [supp_eq_of_ideal_scheme_lem_34]
      exact hcon
    exact h0
  have h_mem_hyp_1236 : val_fld_48 ∈ (idealIdealDef_14
      (idealIdealSchemeDef_14 π (idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858) T.boundary)
      (J.image (idealSchemeDef_20 π (idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858) T.boundary))).support :=
    h_subset_hyp_64 h_step_hyp_30254.mem
  have h_mem_hyp_3902 : π val_fld_48 ∈ (idealIdealDef_14 T.boundary J).support :=
    (supp_iff_of_ideal_lem_6 π _ T.boundary J val_fld_48 h_step_hyp_53562).mp h_mem_hyp_1236
  have h_closed_hyp_110 : IsClosed ((idealIdealDef_14 T.boundary J).support : Set ↥T.scheme) :=
    (Scheme.IdealSheafData.support (idealIdealDef_14 T.boundary J)).isClosed
  have h_step_hyp_15882 : closure ({π val_fld_48} : Set ↥T.scheme)
      ⊆ ((idealIdealDef_14 T.boundary J).support : Set ↥T.scheme) :=
    closure_minimal (Set.singleton_subset_iff.mpr h_mem_hyp_3902) h_closed_hyp_110
  have hmax : ∀ D : Set ↥T.scheme, IsIrreducible D → closure ({π val_fld_48} : Set ↥T.scheme) ⊆ D →
      D ⊆ ((idealIdealDef_14 T.boundary J).support : Set ↥T.scheme) →
      D = closure ({π val_fld_48} : Set ↥T.scheme) := by
    intro D h_irred_hyp_2 hCD hDA
    obtain ⟨η, h_step_hyp_53876⟩ : ∃ η : ↥T.scheme, IsGenericPoint η (closure D) :=
      QuasiSober.sober (IsIrreducible.closure h_irred_hyp_2) isClosed_closure
    have h_mem_hyp_282 : π val_fld_48 ∈ closure D :=
      subset_closure (hCD (subset_closure (Set.mem_singleton _)))
    have h_step_hyp_18934 : η ∉ (idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858).support := by
      intro hcon
      apply h_step_hyp_53562
      have h1 : closure D
          ⊆ (↑(idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858).support : Set ↥T.scheme) := by
        rw [← h_step_hyp_53876]
        exact closure_minimal (Set.singleton_subset_iff.mpr hcon)
          (Scheme.IdealSheafData.support (idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858)).isClosed
      exact h1 h_mem_hyp_282
    have hs : π val_fld_48 ∈ closure ({η} : Set ↥T.scheme) := by
      rw [h_step_hyp_53876]; exact h_mem_hyp_282
    obtain ⟨x, h_le_hyp_5432, h_step_hyp_11226⟩ := schemes_curves_mem_of_ideal_supp_lem_12 π
      (idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858) hπ η h_step_hyp_18934 val_fld_48 h_step_hyp_53562 hs
    have h_step_hyp_9370 : π x ∉ (idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858).support := by
      rw [h_le_hyp_5432]; exact h_step_hyp_18934
    have h_mem_hyp_3418 : x ∈ (idealIdealDef_14
        (idealIdealSchemeDef_14 π (idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858) T.boundary)
        (J.image (idealSchemeDef_20 π (idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858) T.boundary))).support := by
      refine (supp_iff_of_ideal_lem_6 π _ T.boundary J x h_step_hyp_9370).mpr ?_
      have h1 : π x ∈ closure D := by
        rw [h_le_hyp_5432]; exact h_step_hyp_53876.mem
      exact (closure_minimal hDA h_closed_hyp_110) h1
    have h_step_hyp_56620 : closure ({x} : Set ↥X') ⊆ (↑(idealIdealDef_14
        (idealIdealSchemeDef_14 π (idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858) T.boundary)
        (J.image (idealSchemeDef_20 π (idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858) T.boundary))).support
          : Set ↥X') :=
      closure_minimal (Set.singleton_subset_iff.mpr h_mem_hyp_3418)
        (Scheme.IdealSheafData.support (idealIdealDef_14
          (idealIdealSchemeDef_14 π (idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858) T.boundary)
          (J.image (idealSchemeDef_20 π (idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858) T.boundary)))).isClosed
    have h_subset_hyp_22 : C' ⊆ closure ({x} : Set ↥X') :=
      (h_step_hyp_30254.mem_closed_set_iff isClosed_closure).mp h_step_hyp_11226
    have h_step_hyp_30372 : closure ({x} : Set ↥X') = C' :=
      h_step_hyp_18444 _ (IsIrreducible.closure isIrreducible_singleton) h_subset_hyp_22 h_step_hyp_56620
    have h_mem_hyp_1372 : x ∈ C' := by
      rw [← h_step_hyp_30372]; exact subset_closure (Set.mem_singleton x)
    have h_mem_hyp_3226 : x ∈ closure ({val_fld_48} : Set ↥X') := by
      rw [h_step_hyp_30254.def]
      exact h_mem_hyp_1372
    have h_mem_hyp_1654 : π x ∈ closure ({π val_fld_48} : Set ↥T.scheme) := by
      have hsub : closure ({val_fld_48} : Set ↥X')
          ⊆ ⇑π.base ⁻¹' closure ({π val_fld_48} : Set ↥T.scheme) := by
        refine closure_minimal (Set.singleton_subset_iff.mpr ?_) ?_
        · exact subset_closure (Set.mem_singleton _)
        · exact isClosed_closure.preimage π.base.hom.continuous
      exact hsub h_mem_hyp_3226
    refine Set.Subset.antisymm ?_ hCD
    have h2 : closure D ⊆ closure ({π val_fld_48} : Set ↥T.scheme) := by
      rw [← h_step_hyp_53876]
      refine closure_minimal (Set.singleton_subset_iff.mpr ?_) isClosed_closure
      rw [← h_le_hyp_5432]; exact h_mem_hyp_1654
    exact fun z hz => h2 (subset_closure hz)
  have h_step_hyp_61598 : closure ({π val_fld_48} : Set ↥T.scheme) ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary J :=
    ⟨IsIrreducible.closure isIrreducible_singleton, h_step_hyp_15882, hmax⟩
  have h_step_hyp_18798 : closure ({π val_fld_48} : Set ↥T.scheme) ∉ 𝒞 := by
    intro hcon
    apply h_step_hyp_53562
    have h1 : π val_fld_48 ∈ ⋃₀ 𝒞 := ⟨_, hcon, subset_closure (Set.mem_singleton _)⟩
    rw [← supp_eq_lem_42 T hT J₀ 𝒞 h𝒞 complex_analytic_eq_lem_858] at h1
    exact h1
  have h_step_hyp_50554 : C' = closure ((⇑π ⁻¹' closure ({π val_fld_48} : Set ↥T.scheme)) \
      (↑(idealIdealSchemeDef_24 π (idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858)).support : Set ↥X')) := by
    apply Set.Subset.antisymm
    · rw [← h_step_hyp_30254.def]
      refine closure_mono (Set.singleton_subset_iff.mpr ?_)
      exact ⟨subset_closure (Set.mem_singleton _), h_step_hyp_33442⟩
    · refine closure_minimal ?_ ?_
      · rintro x ⟨hx1, hx2⟩
        have h_step_hyp_9370 : π x ∉ (idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858).support := by
          intro hcon
          apply hx2
          have h0 : x ∈ (↑((idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858).comap π).support
              : Set ↥X') := by
            rw [supp_eq_of_ideal_scheme_lem_34]
            exact hcon
          exact h0
        obtain ⟨x₀, hx₀, hxx₀⟩ := schemes_curves_mem_of_ideal_supp_lem_12 π
          (idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858) hπ (π val_fld_48) h_step_hyp_53562 x h_step_hyp_9370 hx1
        have h_step_hyp_47660 : x₀ = val_fld_48 :=
          schemes_curves_eq_of_ideal_supp_lem_12 π (idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858) hπ x₀ val_fld_48
            (by rw [hx₀]; exact h_step_hyp_53562) h_step_hyp_53562 hx₀
        rw [h_step_hyp_47660] at hxx₀
        rw [← h_step_hyp_30254.def]
        exact hxx₀
      · rw [← h_step_hyp_30254.def]
        exact isClosed_closure
  refine ⟨h_step_hyp_33442, closure ({π val_fld_48} : Set ↥T.scheme), h_step_hyp_61598, h_step_hyp_18798, h_step_hyp_50554, ?_⟩
  intro ξ hgen
  have h0 : IsGenericPoint (π val_fld_48) (closure ({π val_fld_48} : Set ↥T.scheme)) := rfl
  exact IsGenericPoint.eq h0 hgen

end SchemesCurvesNs936

end
