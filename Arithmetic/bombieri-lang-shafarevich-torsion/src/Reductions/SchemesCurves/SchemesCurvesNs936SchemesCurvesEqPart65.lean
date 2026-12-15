import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppSchemePart5
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves532
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart73
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart5
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves760
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIffPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct20
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart68
import Reductions.SchemesCurves.SchemesCurvesNs936AbsExists108
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeEqPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart48
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart85
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs70

namespace SchemesCurvesNs760

private theorem schemes_curves_eq_lem_814 {α β : Type*} (f : α → β) (L : List α) (MatrixLinearNs618 : List β)
    (L' : List β) (hL : L' = L.map f ++ MatrixLinearNs618) (i : ℕ) (hi : i < L.length) (hi' : i < L'.length) :
    L'[i]'hi' = f (L[i]'hi) := by
  subst hL
  have h1 : i < (L.map f).length := by simpa using hi
  rw [List.getElem_append_left h1, List.getElem_map]

theorem computable_eq_lem_30 {hres : SchemesCurvesNs810.{u}}
    {hno : IsIdealSchemeEqPred10.{u}} {T : SchemesCurvesNs932.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.schemesCurvesDef_52]
    [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56}
    {hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred}
    {U₀ : (s.toSchemesCurvesNs174.IsAbsEqPred4 0).Opens} {t : ℕ}
    (hinv : SchemesCurvesNs760 hres hno T j hj I₀ E₀ s hpr U₀ t)
    (h_step_hyp_48842 : SchemesCurvesNs350 T.base T.schemesCurvesDef_52 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (idealDef_18 T j hj I₀ E₀).CoreArithmeticModelNs) (hlift : IdealSchemeStruct20.{u})
    (hU : IsClosed ((U₀ : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0))) ⊆
      (U₀ : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0)))
    (ht : t < s.length) :
    SchemesCurvesNs760 hres hno T j hj I₀ E₀ s hpr U₀ (t + 1) := by
  have h_step_hyp_51266 : AlgebraicGeometry.Smooth (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t) :=
    hinv.schemes_curves_prop_lem_534
  have h_step_hyp_47464 : AlgebraicGeometry.IsNoetherian ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).obj t) :=
    schemes_curves_prop_of_ideal_lem_52 hres hno T j hj I₀ E₀ s hpr t (by omega)
  have h_step_hyp_47474 : AlgebraicGeometry.IsNoetherian ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) :=
    schemes_curves_prop_of_ideal_lem_52 hres hno T j hj I₀ E₀ s hpr (t + 1) (by omega)
  have h_step_hyp_63326 : AlgebraicGeometry.IsNoetherian (s.toSchemesCurvesNs174.IsAbsEqPred4 (t + 1)) :=
    SchemesCurvesNs590.schemes_curves_prop_lem_112 ideal_scheme_eq_lem_54 hV s (t + 1) (by omega)
  have h_supp_mem_hyp_60 : AlgebraicGeometry.IsNoetherian (s.toSchemesCurvesNs174.IsAbsEqPred4 t) :=
    SchemesCurvesNs590.schemes_curves_prop_lem_112 ideal_scheme_eq_lem_54 hV s t (by omega)
  have hci : AlgebraicGeometry.IsClosedImmersion
      (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t) :=
    closed_prop_lem_36 T j hj I₀ E₀ s hres hno hpr U₀ hU t
  have h_closed_hyp_126 : AlgebraicGeometry.IsClosedImmersion
      (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ (t + 1)) :=
    closed_prop_lem_36 T j hj I₀ E₀ s hres hno hpr U₀ hU (t + 1)
  have htd : t < (idealDef_220 hres hno T j hj I₀ E₀ s hpr).length := by
    rw [schemes_curves_eq_of_ideal_lem_212]; exact ht
  have hπ := (idealDef_220 hres hno T j hj I₀ E₀ s hpr).prop_fld_1030 t htd
  have h_mem_hyp_2262 := schemes_curves_prop_of_ideal_closed_lem_34 hres hno T j hj I₀ E₀ s hpr U₀ hU hm hsupp t ht
  have h_eq_hyp_826 := hinv.schemes_curves_prop_of_ideal_lem_160 hlift hm hV hU hsupp ht
  have h_step_hyp_48004 := hinv.schemes_curves_prop_of_ideal_lem_80 hlift hm hV hU hsupp ht
  have h_step_hyp_48466 : AlgebraicGeometry.Smooth
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t ≫
        schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t) :=
    schemes_curves_prop_lem_546 h_eq_hyp_826 hπ
  have hps : schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr (t + 1) =
      (idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t ≫
        schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t :=
    schemes_curves_eq_of_ideal_lem_46 hres hno T j hj I₀ E₀ s hpr t
  have h_step_hyp_11152 : Scheme.Hom.ker (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ (t + 1)) =
      idealIdealSchemeDef_4 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t)
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t)
        (Scheme.Hom.ker (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t)) :=
    scheme_eq_of_closed_lem_20 T j hj I₀ E₀ s hres hno hpr U₀ hU t ht
  have hidx : j < ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ (t + 1)).length := by
    have h := hinv.prop_fld_948
    rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_240] at h ⊢
    omega
  refine ⟨?_, hidx, ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl i hi
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | h
    · exact hinv.prop_fld_694 l hl i h
    · subst h
      exact hinv.schemes_curves_prop_of_ideal_lem_86 h_step_hyp_48842 hm hV hlift hU hsupp ht l hl
  · intro h_step_hyp_33328 n hn
    have hest : ∀ m, m < T.mult →
        idealAbsDef_28 T.base (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t) m
            (idealDef_296 hres hno T j hj I₀ E₀ s hpr 0 t) ≤
          ⨆ l, ⨆ _ : l ≤ m, idealAbsDef_16 T.base
            (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
            (Scheme.Hom.ker (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t)) (m - l)
            (idealDef_296 hres hno T j hj I₀ E₀ s hpr l t) := by
      intro m h_lt_hyp_2150
      rw [schemes_curves_prop_of_ideal_lem_292]
      exact hinv.val_le_of_poly_coeff_lem m h_lt_hyp_2150
    have hK : ∀ l, l ≤ T.mult →
        idealDef_296 hres hno T j hj I₀ E₀ s hpr l t ≤
          (idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t ^ (T.mult - l) := fun l hl =>
      hinv.schemes_curves_prop_of_ideal_lem_386 h_step_hyp_48842 hm hV hlift hU hsupp ht l hl
    have hK' : ∀ l, l ≤ T.mult →
        idealIdealSchemeDef_24 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t)
              ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t) ^ (T.mult - l) *
            idealDef_296 hres hno T j hj I₀ E₀ s hpr l (t + 1) =
          (idealDef_296 hres hno T j hj I₀ E₀ s hpr l t).comap
            ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t) := by
      intro l hl
      exact SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_278 _ _ _ _
        (hinv.schemes_curves_prop_of_ideal_lem_86 h_step_hyp_48842 hm hV hlift hU hsupp ht l hl)
    have hqc : AlgebraicGeometry.QuasiCompact
        (schemeIdealSchemeDef_16 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t)
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t)
          (Scheme.Hom.ker (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t))) :=
      SchemesCurvesNs936.schemes_curves_prop_of_ideal_scheme_lem_256 _ _ _
    have key := schemes_curves_prop_of_ideal_scheme_lem_408
      T.base (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t)
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t)
      (Scheme.Hom.ker (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t))
      (((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t).eraseIdx j) h_eq_hyp_826 h_mem_hyp_2262 hπ T.mult
      (fun l => idealDef_296 hres hno T j hj I₀ E₀ s hpr l t) hK hest
      (fun l => idealDef_296 hres hno T j hj I₀ E₀ s hpr l (t + 1)) hK' n hn
    have e1 : idealAbsDef_28 T.base (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr (t + 1)) n
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult (t + 1)) =
        idealAbsDef_28 T.base
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t ≫
            schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t) n
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult (t + 1)) :=
      schemes_curves_eq_of_ideal_scheme_lem_1106 _ _ hps _ _
    have e2 : ∀ l : ℕ,
        idealAbsDef_16 T.base (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr (t + 1))
            (Scheme.Hom.ker (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ (t + 1))) (n - l)
            (idealDef_296 hres hno T j hj I₀ E₀ s hpr l (t + 1)) =
          idealAbsDef_16 T.base
            ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t ≫
              schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
            (idealIdealSchemeDef_4 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t)
              ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t)
              (Scheme.Hom.ker (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t))) (n - l)
            (idealDef_296 hres hno T j hj I₀ E₀ s hpr l (t + 1)) := by
      intro l
      rw [h_step_hyp_11152]
      exact schemes_curves_eq_of_ideal_scheme_lem_506 _ _ hps _ _ _
    rw [e1]
    simp only [e2]
    have h0 : (idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult (t + 1) =
        idealDef_296 hres hno T j hj I₀ E₀ s hpr 0 (t + 1) :=
      (schemes_curves_prop_of_ideal_lem_292 hres hno T j hj I₀ E₀ s hpr (t + 1)).symm
    rw [h0]
    exact key
  · have hbs := SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_144 (idealDef_220 hres hno T j hj I₀ E₀ s hpr) E₀ t
    have hlen : j < (List.map (idealIdealSchemeDef_4 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t)
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t))
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t)).length := by
      simpa using hinv.prop_fld_948
    have h_step_hyp_53092 : ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t).comap
        (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t) =
        (s.center t).comap (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι := by
      rw [schemes_curves_eq_of_closed_supp_lem_14 T j hj I₀ E₀ s hres hno hpr U₀ hU hm hsupp t ht]
      exact schemes_curves_eq_of_ideal_closed_lem_22 _ _
    rw [hbs, List.eraseIdx_append_of_lt_length hlen _, List.eraseIdx_map,
      schemes_curves_prop_of_ideal_closed_lem_18 (schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t)
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t)
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t)
        (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t)
        (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ (t + 1))
        (schemeDef_168 T j hj I₀ E₀ s U₀ t)
        (schemes_curves_eq_lem_218 T j hj I₀ E₀ s hres hno hpr U₀ t) h_step_hyp_11152
        (((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t).eraseIdx j) h_eq_hyp_826 h_mem_hyp_2262 hπ,
      schemes_curves_eq_lem_1482 T j hj I₀ E₀ s U₀ hV t ht, h_step_hyp_53092]
    refine schemes_curves_eq_of_ideal_scheme_lem_400 _ ?_ _ _ _ hinv.val_fld_3246
    exact SchemesCurvesNs936.ideal_eq_of_scheme_lem_102 _ _
  · rw [hps, SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_144]
    exact schemes_curves_prop_of_ideal_scheme_lem_112 _ _ _ _ hπ hinv.val_fld_2922 h_step_hyp_48004
  · rw [h_step_hyp_11152, ← hinv.val_fld_6688]
    exact schemes_curves_eq_lem_814
      (idealIdealSchemeDef_4 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t)
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t))
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ t)
      [idealIdealSchemeDef_24 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t)
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t)]
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_24 E₀ (t + 1))
      (SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_144 _ E₀ t) j hinv.prop_fld_948 hidx
  · rw [hps]
    exact h_step_hyp_48466

end SchemesCurvesNs760

end SchemesCurvesNs70

end SchemesCurvesNs936

end
