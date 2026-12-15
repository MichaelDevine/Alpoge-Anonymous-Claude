import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart42
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart7
import Reductions.SchemesCurves.SchemesCurvesNs936AppendIdealIdealLe
import Reductions.SchemesCurves.SchemesCurvesNs936DataSchemesCurvesNs506
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

theorem schemes_curves_eq_of_ideal_surj_lem_12 {A B : Scheme.{u}} (f : A ⟶ B)
    [AlgebraicGeometry.Surjective f] (J : B.IdealSheafData) (μ : ℕ)
    (h : IsIdealAbsIdealIffPred2 (J.comap f) μ = ∅) : IsIdealAbsIdealIffPred2 J μ = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨y, rfl⟩ := f.surjective x
  have hmem : y ∈ IsIdealAbsIdealIffPred2 (J.comap f) μ := by
    rw [schemes_curves_iff_of_ideal_lem_38]
    exact le_trans ((schemes_curves_iff_of_ideal_lem_38 J μ (f.base y)).mp hx)
      (schemes_curves_le_of_ideal_scheme_lem_180 f J y)
  rw [h] at hmem
  simp at hmem

theorem schemes_curves_ne_of_ideal_scheme_lem_20 {A B : Scheme.{u}} (f : A ⟶ B) (J : B.IdealSheafData)
    (h : J.comap f ≠ ⊤) : J ≠ ⊤ := by
  intro matrix_eq_zero_lem_168
  apply h
  subst matrix_eq_zero_lem_168
  simp

namespace SchemesCurvesNs308

theorem MatrixLinearNs104.schemesCurvesDef_4 {P : ℕ → Prop} {T : SchemesCurvesNs932.{u}} (h : MatrixLinearNs104 P T)
    {hinv : IdealSchemeStruct56.{u}} {A : ℕ → SchemesCurvesNs54.{u}} {B : SchemesCurvesNs54.{u}}
    (hd : SchemesCurvesStruct248 hinv P A B) : MatrixLinearNs104 P (SchemesCurvesNs346.schemesCurvesDef_4 T) := by
  refine ⟨?_, ?_, ?_, hd.prop_fld_614 T h.valid⟩
  · have hdim := h.val_fld_4430
    rwa [← SchemesCurvesNs346.schemes_curves_ne_lem_22 T] at hdim
  · intro x
    exact h.schemes_curves_prop_of_ideal_scheme_lem_544 x
  · exact h.val_fld_3588

section

variable (hinv : IdealSchemeStruct56.{u}) (P : ℕ → Prop) (A : ℕ → SchemesCurvesNs54.{u})
  (B : SchemesCurvesNs54.{u})

theorem schemes_curves_iff_lem_92 (hd : SchemesCurvesStruct248 hinv P A B) (T : SchemesCurvesNs932.{u}) (h : MatrixLinearNs104 P T)
    (d : SchemesCurvesNs430 T.scheme) :
    (d.SchemesCurvesNs808 T.schemesCurvesDef_52 T.ideal T.mult T.boundary ↔
      d.SchemesCurvesNs808 T.schemesCurvesDef_52 (SchemesCurvesNs504.IsIdealIdealLePred T h.valid)
        (SchemesCurvesNs504.schemesCurvesDef_746 T) T.boundary) ∧
    (d.SchemesCurvesNs808 T.schemesCurvesDef_52 T.ideal T.mult T.boundary →
      ∀ i ≤ d.length,
        IsIdealAbsIdealIffPred2 (d.idealAbsDef_8 (SchemesCurvesNs504.IsIdealIdealLePred T h.valid)
            (SchemesCurvesNs504.schemesCurvesDef_746 T) i) (SchemesCurvesNs504.schemesCurvesDef_746 T) =
          IsIdealAbsIdealIffPred2 (d.idealAbsDef_8 T.ideal T.mult i) T.mult) := by
  have := h.valid.charZero
  have := h.valid.smooth
  have := h.valid.val_fld_6262
  have h2 := hd.val_fld_6468
  unfold IdealSchemeStruct12 at h2
  have key := h2 T.base T.scheme T.schemesCurvesDef_52 T.ideal T.mult h.valid.one_le_mult
    ⟨(schemes_curves_le_of_ideal_lem_22 T.ideal T.mult).mpr h.schemes_curves_prop_of_ideal_scheme_lem_544, h.val_fld_3588⟩ T.boundary d
  exact ⟨key.1, key.2.1⟩

theorem schemes_curves_exists_lem_98 (h_eq_hyp_2502 : SchemesCurvesNs356 hinv P A)
    (hd : SchemesCurvesStruct248 hinv P A B) (T : SchemesCurvesNs932.{u}) (h : MatrixLinearNs104 P T) :
    ∃ (d : SchemesCurvesNs430 T.scheme)
      (hm : d.SchemesCurvesNs808 T.schemesCurvesDef_52 T.ideal T.mult T.boundary),
      SchemesCurvesNs138
          (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) (h.schemesCurvesDef_4 hd).valid)
          (SchemesCurvesNs504.schemesCurvesDef_376 (SchemesCurvesNs346.schemesCurvesDef_4 T) (h.schemesCurvesDef_4 hd).valid hinv
            (IsSchemesCurvesLePred2 A (SchemesCurvesNs346.schemesCurvesDef_4 T))).toSchemesCurvesNs430.schemesCurvesDef_28
          d.schemesCurvesDef_28 ∧
        schemesCurvesDef_776 hinv A T =
          (d.idealSchemeDef_92 T.schemesCurvesDef_52 T.ideal T.mult T.boundary hm).schemesCurvesDef_138 := by
  obtain ⟨d0, h_ne_zero_hyp_2064⟩ := h_eq_hyp_2502.core_arithmetic_eq_lem_21702 (SchemesCurvesNs346.schemesCurvesDef_4 T) (h.schemesCurvesDef_4 hd)
  obtain ⟨d, hdesc⟩ :
      ∃ e : SchemesCurvesNs430 (SchemesCurvesNs346.schemesCurvesDef_4 T).scheme,
        SchemesCurvesNs346.core_arithmetic_prop_lem_28 (SchemesCurvesNs346.schemesCurvesDef_4 T)
            (SchemesCurvesNs504.schemesCurvesDef_618 (SchemesCurvesNs346.schemesCurvesDef_4 T) (h.schemesCurvesDef_4 hd).valid)
            (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) (h.schemesCurvesDef_4 hd).valid)
            (SchemesCurvesNs504.schemesCurvesDef_376 (SchemesCurvesNs346.schemesCurvesDef_4 T) (h.schemesCurvesDef_4 hd).valid hinv
              (IsSchemesCurvesLePred2 A (SchemesCurvesNs346.schemesCurvesDef_4 T))) = some e :=
    SchemesCurvesNs504.schemes_curves_eq_lem_2192 _ _ ⟨d0, h_ne_zero_hyp_2064⟩
  have hpb : SchemesCurvesNs138
      (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) (h.schemesCurvesDef_4 hd).valid)
      (SchemesCurvesNs504.schemesCurvesDef_376 (SchemesCurvesNs346.schemesCurvesDef_4 T) (h.schemesCurvesDef_4 hd).valid hinv
        (IsSchemesCurvesLePred2 A (SchemesCurvesNs346.schemesCurvesDef_4 T))).toSchemesCurvesNs430.schemesCurvesDef_28 d.schemesCurvesDef_28 :=
    SchemesCurvesNs504.schemes_curves_prop_lem_1510 _ _ hdesc
  have hm0 : d.SchemesCurvesNs808 (SchemesCurvesNs346.schemesCurvesDef_4 T).schemesCurvesDef_52
      (SchemesCurvesNs504.IsIdealIdealLePred (SchemesCurvesNs346.schemesCurvesDef_4 T) (h.schemesCurvesDef_4 hd).valid)
      (SchemesCurvesNs504.schemesCurvesDef_746 (SchemesCurvesNs346.schemesCurvesDef_4 T))
      (SchemesCurvesNs346.schemesCurvesDef_4 T).boundary :=
    hd.schemes_curves_eq_lem_3018 (SchemesCurvesNs346.schemesCurvesDef_4 T) (h.schemesCurvesDef_4 hd) d hpb
  have hm1 : d.SchemesCurvesNs808 T.schemesCurvesDef_52 T.ideal T.mult (SchemesCurvesNs346.schemesCurvesDef_4 T).boundary :=
    ((schemes_curves_iff_lem_92 hinv P A B hd (SchemesCurvesNs346.schemesCurvesDef_4 T) (h.schemesCurvesDef_4 hd) d).1).mpr hm0
  have hm : d.SchemesCurvesNs808 T.schemesCurvesDef_52 T.ideal T.mult T.boundary :=
    hd.prop_fld_1404 T h.valid d T.ideal T.mult hm1
  refine ⟨d, hm, hpb, ?_⟩
  exact SchemesCurvesNs504.schemes_curves_prop_lem_1590 hinv T (IsSchemesCurvesLePred2 A T) h.valid
    h.schemes_curves_ne_lem_32 (h.schemesCurvesDef_4 hd).valid d hdesc hm

theorem schemes_curves_eq_zero_lem_160 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) (h_le_hyp_2000 : P T.dim)
    (h_step_hyp_42294 : ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞))
    (hemp : IsIdealAbsIdealIffPred2 T.ideal T.mult = ∅) :
    (schemesCurvesDef_776 hinv A T).length = 0 := by
  have h1 : SchemesCurvesNs346.IsAbsLePred4 hinv T (IsSchemesCurvesLePred2 A T) = SchemesCurvesNs346.idealSchemeDef_66 T :=
    SchemesCurvesNs346.schemes_curves_eq_lem_1894 hinv T (IsSchemesCurvesLePred2 A T) core_arithmetic_eq_lem_15176 hemp
  rw [schemes_curves_eq_lem_990, h1, SchemesCurvesNs504.schemes_curves_eq_zero_lem_96]

theorem supp_nonempty_lem_2 (h_eq_hyp_2502 : SchemesCurvesNs356 hinv P A) (hd : SchemesCurvesStruct248 hinv P A B)
    (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) (hdim : P T.dim)
    (h_step_hyp_30152 : ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞))
    (i : ℕ) (hi : i < (schemesCurvesDef_776 hinv A T).length) :
    (↑((schemesCurvesDef_776 hinv A T).center i).support :
      Set ↥((schemesCurvesDef_776 hinv A T).IsAbsEqPred4 i)).Nonempty := by
  by_cases hemp : IsIdealAbsIdealIffPred2 T.ideal T.mult = ∅
  · exfalso
    have hb : schemesCurvesDef_776 hinv A T = SchemesCurvesNs346.idealSchemeDef_66 T :=
      SchemesCurvesNs346.schemes_curves_eq_lem_1894 hinv T (IsSchemesCurvesLePred2 A T) core_arithmetic_eq_lem_15176 hemp
    rw [hb, SchemesCurvesNs504.schemes_curves_eq_zero_lem_96] at hi
    exact Nat.not_lt_zero i hi
  · have h : MatrixLinearNs104 P T := ⟨hdim, h_step_hyp_30152, Set.nonempty_iff_ne_empty.mpr hemp, core_arithmetic_eq_lem_15176⟩
    obtain ⟨d, hm, hpb, heq⟩ := schemes_curves_exists_lem_98 hinv P A B h_eq_hyp_2502 hd T h
    have h_step_hyp_23738 : ∀ j : ℕ,
        j < (SchemesCurvesNs504.schemesCurvesDef_376 (SchemesCurvesNs346.schemesCurvesDef_4 T) (h.schemesCurvesDef_4 hd).valid hinv
              (IsSchemesCurvesLePred2 A (SchemesCurvesNs346.schemesCurvesDef_4 T))).toSchemesCurvesNs430.schemesCurvesDef_28.length →
        (SchemesCurvesNs504.schemesCurvesDef_376 (SchemesCurvesNs346.schemesCurvesDef_4 T) (h.schemesCurvesDef_4 hd).valid hinv
              (IsSchemesCurvesLePred2 A (SchemesCurvesNs346.schemesCurvesDef_4 T))).toSchemesCurvesNs430.schemesCurvesDef_28.center j ≠ ⊤ := by
      intro j hj
      rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652] at hj
      exact h_eq_hyp_2502.schemes_curves_ne_of_scheme_lem_2 (SchemesCurvesNs346.schemesCurvesDef_4 T) (h.schemesCurvesDef_4 hd) j hj
    have h_eq_hyp_2790 := hpb.schemes_curves_ne_of_scheme_lem_6 h_step_hyp_23738
    rw [heq] at hi ⊢
    rw [SchemesCurvesNs430.schemes_curves_eq_lem_274] at hi ⊢
    exact (Scheme.IdealSheafData.supp_iff_of_ideal_scheme_lem_28 _).mpr (h_eq_hyp_2790 i hi)

private theorem schemes_curves_prop_of_ideal_surj_lem_4 {k : Type u} [Field k] {X' X : Scheme.{u}}
    {q : X' ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X}
    (matrix_linear_exists_of_mvpoly_poly_lem_80 : AlgebraicGeometry.Flat g) (hsurj : AlgebraicGeometry.Surjective g)
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {d : SchemesCurvesNs430 X}
    (t : SchemesCurvesDataNs q (I.comap g) m (List.map (fun Z => Z.comap g) E))
    (D : SchemesCurvesNs506 g t.schemesCurvesDef_138.toSchemesCurvesNs174 d.schemesCurvesDef_28)
    (log_height_le_lem_26 : ∀ i < d.length, ∃ matrixDetMatrixDef_18,
      idealIdealSchemeDef_24 (d.map i) (d.center i) ^ m * matrixDetMatrixDef_18 = (d.idealAbsDef_8 I m i).comap (d.map i))
    (hres : IsIdealAbsIdealIffPred2 (t.ideal t.length) m = ∅) :
    IsIdealAbsIdealIffPred2 (d.idealAbsDef_8 I m d.length) m = ∅ := by
  have := matrix_linear_exists_of_mvpoly_poly_lem_80
  have := hsurj
  have : AlgebraicGeometry.Surjective (t.schemesCurvesDef_724 D t.length le_rfl) :=
    SchemesCurvesDataNs.surj_prop_lem_32 t D t.length le_rfl
  have coreArithmeticDef_2274 : t.ideal t.length
      = (d.idealAbsDef_8 I m t.length).comap (t.schemesCurvesDef_724 D t.length le_rfl) :=
    SchemesCurvesDataNs.schemes_curves_eq_of_ideal_lem_170 t D log_height_le_lem_26 t.length le_rfl
  have hlen : t.length = d.length := SchemesCurvesDataNs.schemes_curves_eq_lem_4058 t D
  have h0 : IsIdealAbsIdealIffPred2 ((d.idealAbsDef_8 I m t.length).comap (t.schemesCurvesDef_724 D t.length le_rfl)) m = ∅ := by
    rw [← coreArithmeticDef_2274]
    exact hres
  have h1 := schemes_curves_eq_of_ideal_surj_lem_12 (t.schemesCurvesDef_724 D t.length le_rfl)
    (d.idealAbsDef_8 I m t.length) m h0
  rwa [hlen] at h1

theorem schemes_curves_prop_lem_318 (h_eq_hyp_2502 : SchemesCurvesNs356 hinv P A) (hd : SchemesCurvesStruct248 hinv P A B)
    (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) (hdim : P T.dim)
    (h_step_hyp_30152 : ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞)) :
    (schemesCurvesDef_776 hinv A T).IsSchemesCurvesIffPred30 := by
  rw [SchemesCurvesNs590.schemes_curves_iff_lem_168, SchemesCurvesNs590.schemes_curves_eq_lem_1822]
  by_cases hemp : IsIdealAbsIdealIffPred2 T.ideal T.mult = ∅
  · have h1 : SchemesCurvesNs346.IsAbsLePred4 hinv T (IsSchemesCurvesLePred2 A T) = SchemesCurvesNs346.idealSchemeDef_66 T :=
      SchemesCurvesNs346.schemes_curves_eq_lem_1894 hinv T (IsSchemesCurvesLePred2 A T) core_arithmetic_eq_lem_15176 hemp
    rw [schemes_curves_eq_lem_990, h1, SchemesCurvesNs504.schemes_curves_eq_zero_lem_96, SchemesCurvesNs590.matrix_linear_eq_zero_of_mvpoly_poly_lem_48,
      hinv.schemes_curves_eq_of_ideal_scheme_lem_246, hemp, Set.preimage_empty]
  · have h : MatrixLinearNs104 P T := ⟨hdim, h_step_hyp_30152, Set.nonempty_iff_ne_empty.mpr hemp, core_arithmetic_eq_lem_15176⟩
    have h' : MatrixLinearNs104 P (SchemesCurvesNs346.schemesCurvesDef_4 T) := h.schemesCurvesDef_4 hd
    obtain ⟨d, hm, hpb, heq⟩ := schemes_curves_exists_lem_98 hinv P A B h_eq_hyp_2502 hd T h
    rw [heq]
    simp only [SchemesCurvesDataNs.schemes_curves_eq_lem_2166, SchemesCurvesDataNs.schemes_curves_eq_lem_2562,
      SchemesCurvesNs430.schemes_curves_eq_lem_3498, SchemesCurvesNs430.schemes_curves_eq_lem_3320]
    have hm0 : d.SchemesCurvesNs808 (SchemesCurvesNs346.schemesCurvesDef_4 T).schemesCurvesDef_52
        (SchemesCurvesNs504.IsIdealIdealLePred (SchemesCurvesNs346.schemesCurvesDef_4 T) h'.valid)
        (SchemesCurvesNs504.schemesCurvesDef_746 (SchemesCurvesNs346.schemesCurvesDef_4 T))
        (SchemesCurvesNs346.schemesCurvesDef_4 T).boundary :=
      hd.schemes_curves_eq_lem_3018 (SchemesCurvesNs346.schemesCurvesDef_4 T) h' d hpb
    have htc := (schemes_curves_iff_lem_92 hinv P A B hd (SchemesCurvesNs346.schemesCurvesDef_4 T) h' d).2
      ((schemes_curves_iff_lem_92 hinv P A B hd (SchemesCurvesNs346.schemesCurvesDef_4 T) h' d).1.mpr hm0) d.length le_rfl
    have D : SchemesCurvesNs506 (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h'.valid)
        (SchemesCurvesNs504.schemesCurvesDef_376 (SchemesCurvesNs346.schemesCurvesDef_4 T) h'.valid hinv
          (IsSchemesCurvesLePred2 A (SchemesCurvesNs346.schemesCurvesDef_4 T))).schemesCurvesDef_138.toSchemesCurvesNs174 d.schemesCurvesDef_28 := by
      rw [SchemesCurvesDataNs.schemes_curves_eq_lem_406]
      exact hpb.schemeDef_22
    have key : IsIdealAbsIdealIffPred2 (d.idealAbsDef_8
        (SchemesCurvesNs504.IsIdealIdealLePred (SchemesCurvesNs346.schemesCurvesDef_4 T) h'.valid)
        (SchemesCurvesNs504.schemesCurvesDef_746 (SchemesCurvesNs346.schemesCurvesDef_4 T)) d.length)
        (SchemesCurvesNs504.schemesCurvesDef_746 (SchemesCurvesNs346.schemesCurvesDef_4 T)) = ∅ :=
      schemes_curves_prop_of_ideal_surj_lem_4 (hd.prop_fld_1158 (SchemesCurvesNs346.schemesCurvesDef_4 T) h')
        (hd.surj_prop_lem_26 (SchemesCurvesNs346.schemesCurvesDef_4 T) h')
        (I := SchemesCurvesNs504.IsIdealIdealLePred (SchemesCurvesNs346.schemesCurvesDef_4 T) h'.valid)
        (m := SchemesCurvesNs504.schemesCurvesDef_746 (SchemesCurvesNs346.schemesCurvesDef_4 T))
        (E := (SchemesCurvesNs346.schemesCurvesDef_4 T).boundary) (d := d)
        (SchemesCurvesNs504.schemesCurvesDef_376 (SchemesCurvesNs346.schemesCurvesDef_4 T) h'.valid hinv
          (IsSchemesCurvesLePred2 A (SchemesCurvesNs346.schemesCurvesDef_4 T)))
        D hm0.schemes_curves_exists_lem_46 (h_eq_hyp_2502.schemes_curves_prop_of_ideal_scheme_lem_80 (SchemesCurvesNs346.schemesCurvesDef_4 T) h')
    exact htc.symm.trans key

theorem schemes_curves_le_lem_18 (hd : SchemesCurvesStruct248 hinv P A B) (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (h_le_hyp_2000 : P T.dim) (h_step_hyp_30152 : ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞))
    (i : ℕ) (hi : i ≤ (schemesCurvesDef_776 hinv A T).length)
    (x : ↥((schemesCurvesDef_776 hinv A T).IsAbsEqPred4 i)) :
    idealIdealDef_62 ((schemesCurvesDef_776 hinv A T).ideal i) x ≤ (T.mult : ℕ∞) :=
  hd.order_le T core_arithmetic_eq_lem_15176 h_step_hyp_30152 (schemesCurvesDef_776 hinv A T) i hi x

end

end SchemesCurvesNs308

end SchemesCurvesNs936
