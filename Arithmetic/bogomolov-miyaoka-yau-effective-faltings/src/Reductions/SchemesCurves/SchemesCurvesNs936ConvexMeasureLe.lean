import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves760
import Reductions.SchemesCurves.SchemesCurvesNs936Ideal126
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealExistsPrime
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct20
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart68
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEqIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeEqPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart50
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs430

theorem SchemesCurvesNs808.convex_measure_le_lem_14 {k : Type u} [Field k] {X : Scheme.{u}}
    {d : SchemesCurvesNs430 X} {p : X ⟶ Spec (CommRingCat.of k)} {m : ℕ}
    {I I' : X.IdealSheafData} {E E' : List X.IdealSheafData}
    (hI : I.comap d.isoZero.hom = I'.comap d.isoZero.hom)
    (hE : List.map (fun D => D.comap d.isoZero.hom) E =
      List.map (fun D => D.comap d.isoZero.hom) E')
    (h : d.SchemesCurvesNs808 p I m E) : d.SchemesCurvesNs808 p I' m E' := by
  have hIc : ∀ t : ℕ, d.idealAbsDef_8 I m t = d.idealAbsDef_8 I' m t := fun t =>
    d.schemes_curves_eq_of_ideal_scheme_lem_1128 I I' (by rw [d.schemes_curves_eq_lem_10]; exact hI) m t
  have h_closed_hyp_24 : ∀ t : ℕ, d.idealAbsDef_24 E t = d.idealAbsDef_24 E' t := fun t =>
    d.schemes_curves_eq_of_ideal_scheme_lem_1082 E E' (by simp only [d.schemes_curves_eq_lem_10]; exact hE) t
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [← hIc i]
    exact h.schemes_curves_exists_lem_46 i hi
  · intro i hi
    rw [← hIc i]
    exact h.prop_fld_1038 i hi
  · exact h.schemes_curves_subset_lem_8
  · intro i hi
    rw [← h_closed_hyp_24 i]
    exact h.schemes_curves_subset_lem i hi

end SchemesCurvesNs430

namespace SchemesCurvesNs70

theorem schemes_curves_prop_of_ideal_lem_104 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.schemesCurvesDef_52]
    [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (h_step_hyp_48842 : SchemesCurvesNs350 T.base T.schemesCurvesDef_52 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (idealDef_18 T j hj I₀ E₀).CoreArithmeticModelNs) (hlift : IdealSchemeStruct20.{u})
    (h_step_hyp_40588 : SchemesCurvesNs108 T.schemesCurvesDef_52 E₀) (h_le_hyp_9772 : j < E₀.length)
    (h_eq_hyp_5016 : E₀[j] = T.boundary[j])
    (h_step_hyp_56414 : List.take (T.boundary.length - 1) (E₀.eraseIdx j) = E₀.eraseIdx j)
    (t : ℕ) (ht : t ≤ s.length) :
    SchemesCurvesNs102 hres hno T j hj I₀ E₀ s hpr t := by
  induction t with
  | zero => exact schemes_curves_prop_of_ideal_lem_50 hres hno T j hj I₀ E₀ s hpr h_step_hyp_40588 h_le_hyp_9772 h_eq_hyp_5016 h_step_hyp_56414
  | succ n ih =>
      exact SchemesCurvesNs102.computable_eq_lem_30 (ih (Nat.le_of_succ_le ht)) h_step_hyp_48842 hm hV hlift (Nat.lt_of_succ_le ht)

theorem schemes_curves_prop_of_ideal_lem_140 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.schemesCurvesDef_52]
    [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (h_step_hyp_48842 : SchemesCurvesNs350 T.base T.schemesCurvesDef_52 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (idealDef_18 T j hj I₀ E₀).CoreArithmeticModelNs) (hlift : IdealSchemeStruct20.{u})
    (h_step_hyp_40588 : SchemesCurvesNs108 T.schemesCurvesDef_52 E₀) (h_le_hyp_9772 : j < E₀.length)
    (h_eq_hyp_5016 : E₀[j] = T.boundary[j])
    (h_step_hyp_56414 : List.take (T.boundary.length - 1) (E₀.eraseIdx j) = E₀.eraseIdx j) :
    (idealDef_220 hres hno T j hj I₀ E₀ s hpr).SchemesCurvesNs808 T.schemesCurvesDef_52 I₀ T.mult E₀ := by
  have hlen : (idealDef_220 hres hno T j hj I₀ E₀ s hpr).length = s.length :=
    schemes_curves_eq_of_ideal_lem_212 hres hno T j hj I₀ E₀ s hpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hlen] at hi
    exact (schemes_curves_prop_of_ideal_lem_104 hres hno T j hj I₀ E₀ s hpr h_step_hyp_48842 hm hV hlift h_step_hyp_40588 h_le_hyp_9772 h_eq_hyp_5016 h_step_hyp_56414
      (i + 1) hi).schemes_curves_prop_of_ideal_lem_354 i (Nat.lt_succ_self i)
  · intro i hi
    rw [hlen] at hi
    exact (schemes_curves_prop_of_ideal_lem_104 hres hno T j hj I₀ E₀ s hpr h_step_hyp_48842 hm hV hlift h_step_hyp_40588 h_le_hyp_9772 h_eq_hyp_5016 h_step_hyp_56414
      i (le_of_lt hi)).schemes_curves_prop_of_ideal_lem_322 h_step_hyp_48842 hm hV hi
  · intro i hi
    rw [hlen] at hi
    exact schemes_curves_prop_of_ideal_lem_348 hres hno T j hj I₀ E₀ s hpr i hi
  · intro i hi
    rw [hlen] at hi
    exact (schemes_curves_prop_of_ideal_lem_104 hres hno T j hj I₀ E₀ s hpr h_step_hyp_48842 hm hV hlift h_step_hyp_40588 h_le_hyp_9772 h_eq_hyp_5016 h_step_hyp_56414
      i (le_of_lt hi)).schemes_curves_prop_of_ideal_lem_80 hlift hi

theorem schemes_curves_prop_of_ideal_lem_184 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.schemesCurvesDef_52]
    [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (h_step_hyp_48842 : SchemesCurvesNs350 T.base T.schemesCurvesDef_52 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (idealDef_18 T j hj I₀ E₀).CoreArithmeticModelNs) (hlift : IdealSchemeStruct20.{u})
    (h_step_hyp_40588 : SchemesCurvesNs108 T.schemesCurvesDef_52 E₀) (h_le_hyp_9772 : j < E₀.length)
    (h_eq_hyp_5016 : E₀[j] = T.boundary[j])
    (h_step_hyp_56414 : List.take (T.boundary.length - 1) (E₀.eraseIdx j) = E₀.eraseIdx j)
    (t : ℕ) (ht : t ≤ s.length) :
    ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult t).comap
        (idealDef_80 hres hno T j hj I₀ E₀ s hpr t) = s.ideal t :=
  (schemes_curves_prop_of_ideal_lem_104 hres hno T j hj I₀ E₀ s hpr h_step_hyp_48842 hm hV hlift h_step_hyp_40588 h_le_hyp_9772 h_eq_hyp_5016 h_step_hyp_56414
    t ht).schemes_curves_prop_of_ideal_lem_36 ht

private theorem schemes_curves_eq_lem_1122 (T : SchemesCurvesNs932.{u}) :
    idealDef_126 T = T.ideal :=
  Scheme.IdealSheafData.comap_id T.ideal

theorem schemes_curves_prop_lem_662
    (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (hlift : IdealSchemeStruct20.{u})
    (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) [AlgebraicGeometry.IsNoetherian T.scheme]
    (h_step_hyp_42294 : ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞))
    (h_step_hyp_48842 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52],
      SchemesCurvesNs350 T.base T.schemesCurvesDef_52 T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (h_ne_hyp_400 : idealDef_124 T j hj = ⊤)
    (h_step_hyp_21460 : (schemesCurvesDef_760 T j hj).CoreArithmeticModelNs)
    (s : (schemesCurvesDef_760 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) :
    (idealDef_220 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr).SchemesCurvesNs808
      T.schemesCurvesDef_52 T.ideal T.mult T.boundary := by
  have := hV.charZero
  have := hV.val_fld_6262
  have := hV.smooth
  have h_step_hyp_21574 : idealDef_74 T = T.boundary := ideal_lt_lem_2 T
  have h_ideal_norm_ideal_le_hyp_10 : idealDef_126 T = T.ideal := schemes_curves_eq_lem_1122 T
  have h_le_hyp_9772 : j < (idealDef_74 T).length := by rw [h_step_hyp_21574]; exact hj
  have h_step_hyp_40588 : SchemesCurvesNs108 T.schemesCurvesDef_52 (idealDef_74 T) := by rw [h_step_hyp_21574]; exact hV.val_fld_1686
  have h_step_hyp_26340 : ∀ h : j < (idealDef_74 T).length,
      (idealDef_74 T)[j]'h = T.boundary[j] := by
    rw [h_step_hyp_21574]
    intro _
    rfl
  have h_eq_hyp_296 : (T.boundary.eraseIdx j).length = T.boundary.length - 1 := by
    simp [List.length_eraseIdx, hj]
  have h_step_hyp_56414 : List.take (T.boundary.length - 1) ((idealDef_74 T).eraseIdx j)
      = (idealDef_74 T).eraseIdx j := by
    rw [h_step_hyp_21574, ← h_eq_hyp_296, List.take_length]
  have h_step_hyp_11822 : SchemesCurvesNs350 T.base T.schemesCurvesDef_52 (idealDef_126 T) T.mult := by
    rw [h_ideal_norm_ideal_le_hyp_10]; exact h_step_hyp_48842
  have main := schemes_curves_prop_of_ideal_lem_140 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr
    h_step_hyp_11822 hV.one_le_mult h_step_hyp_21460 hlift h_step_hyp_40588 h_le_hyp_9772 (h_step_hyp_26340 h_le_hyp_9772) h_step_hyp_56414
  exact SchemesCurvesNs430.SchemesCurvesNs808.convex_measure_le_lem_14 (by simp only [h_ideal_norm_ideal_le_hyp_10]) (by simp only [h_step_hyp_21574]) main

theorem schemes_curves_prop_lem_1640
    (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (hlift : IdealSchemeStruct20.{u})
    (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) [AlgebraicGeometry.IsNoetherian T.scheme]
    (h_step_hyp_42294 : ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞))
    (h_step_hyp_48842 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52],
      SchemesCurvesNs350 T.base T.schemesCurvesDef_52 T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (h_ne_hyp_400 : idealDef_124 T j hj = ⊤)
    (h_step_hyp_21460 : (schemesCurvesDef_760 T j hj).CoreArithmeticModelNs)
    (s : (schemesCurvesDef_760 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (t : ℕ) (ht : t ≤ s.length) :
    ((idealDef_220 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr).idealAbsDef_8
        T.ideal T.mult t).comap
      (idealDef_80 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr t) = s.ideal t := by
  have := hV.charZero
  have := hV.val_fld_6262
  have := hV.smooth
  have h_step_hyp_21574 : idealDef_74 T = T.boundary := ideal_lt_lem_2 T
  have h_ideal_norm_ideal_le_hyp_10 : idealDef_126 T = T.ideal := schemes_curves_eq_lem_1122 T
  have h_le_hyp_9772 : j < (idealDef_74 T).length := by rw [h_step_hyp_21574]; exact hj
  have h_step_hyp_40588 : SchemesCurvesNs108 T.schemesCurvesDef_52 (idealDef_74 T) := by rw [h_step_hyp_21574]; exact hV.val_fld_1686
  have h_step_hyp_26340 : ∀ h : j < (idealDef_74 T).length,
      (idealDef_74 T)[j]'h = T.boundary[j] := by
    rw [h_step_hyp_21574]
    intro _
    rfl
  have h_eq_hyp_296 : (T.boundary.eraseIdx j).length = T.boundary.length - 1 := by
    simp [List.length_eraseIdx, hj]
  have h_step_hyp_56414 : List.take (T.boundary.length - 1) ((idealDef_74 T).eraseIdx j)
      = (idealDef_74 T).eraseIdx j := by
    rw [h_step_hyp_21574, ← h_eq_hyp_296, List.take_length]
  have h_step_hyp_11822 : SchemesCurvesNs350 T.base T.schemesCurvesDef_52 (idealDef_126 T) T.mult := by
    rw [h_ideal_norm_ideal_le_hyp_10]; exact h_step_hyp_48842
  have main := schemes_curves_prop_of_ideal_lem_184 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr
    h_step_hyp_11822 hV.one_le_mult h_step_hyp_21460 hlift h_step_hyp_40588 h_le_hyp_9772 (h_step_hyp_26340 h_le_hyp_9772) h_step_hyp_56414 t ht
  have hc := SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_1128
    (idealDef_220 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr)
    (idealDef_126 T) T.ideal (by simp only [h_ideal_norm_ideal_le_hyp_10]) T.mult t
  rw [← hc]
  exact main

end SchemesCurvesNs70

end SchemesCurvesNs936

end
