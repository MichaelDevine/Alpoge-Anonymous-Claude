import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart42
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppExists
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs542
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart86
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart7
import Reductions.SchemesCurves.SchemesCurvesNs936AppendIdealIdealLe
import Reductions.SchemesCurves.SchemesCurvesNs936DataSchemesCurvesNs506
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

private theorem schemes_curves_prop_of_ideal_scheme_lem_452 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ μ' : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : μ = μ')
    (c : SchemesCurvesNs130 W p N μ Mem Z) : SchemesCurvesNs130 W p N μ' Mem Z := by
  subst h
  exact c

private theorem schemes_curves_prop_of_ideal_scheme_lem_456 {k : Type u} [Field k] {W : Scheme.{u}}
    {p p' : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : p = p')
    (c : SchemesCurvesNs130 W p N μ Mem Z) : SchemesCurvesNs130 W p' N μ Mem Z := by
  subst h
  exact c

private theorem supp_mem_of_ideal_scheme_lem_8 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : SchemesCurvesNs590 p I m E) (t : ℕ) :
    SchemesCurvesNs590.IsSuppIffPred s t
      = ⋃ D ∈ s.boundary t, (↑D.support : Set ↥(s.IsAbsEqPred4 t)) := by
  ext x
  rw [SchemesCurvesNs590.supp_iff_lem_58]
  constructor
  · rintro ⟨D, hD, hx⟩
    exact Set.mem_iUnion₂.2 ⟨D, hD, hx⟩
  · intro hx
    obtain ⟨D, hD, hx⟩ := Set.mem_iUnion₂.1 hx
    exact ⟨D, hD, hx⟩

private theorem schemes_curves_prop_of_ideal_scheme_lem_470 {k : Type u} [Field k] {X' X : Scheme.{u}}
    {q : X' ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {d : SchemesCurvesNs430 X}
    (hf : AlgebraicGeometry.Flat g)
    (s : SchemesCurvesDataNs q (I.comap g) m (List.map (fun A => A.comap g) E))
    (D : SchemesCurvesNs506 g s.schemesCurvesDef_138.toSchemesCurvesNs174 d.schemesCurvesDef_28)
    (h_tot_deg_le_hyp_6 : ∀ i ≤ d.length, AlgebraicGeometry.IsLocallyNoetherian (d.obj i))
    (h_step_hyp_47464 : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (i : ℕ) (hi : i ≤ s.length) :
    s.boundary i = List.map (fun A => A.comap (s.schemesCurvesDef_724 D i hi)) (d.idealAbsDef_24 E i) := by
  have := hf
  exact SchemesCurvesDataNs.schemes_curves_eq_lem_1220 s D h_tot_deg_le_hyp_6 h_step_hyp_47464 i hi

private theorem surj_prop_of_ideal_lem_4 {k : Type u} [Field k] {X' X : Scheme.{u}}
    {q : X' ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {d : SchemesCurvesNs430 X}
    (hf : AlgebraicGeometry.Flat g) (hs : AlgebraicGeometry.Surjective g)
    (s : SchemesCurvesDataNs q (I.comap g) m (List.map (fun A => A.comap g) E))
    (D : SchemesCurvesNs506 g s.schemesCurvesDef_138.toSchemesCurvesNs174 d.schemesCurvesDef_28)
    (i : ℕ) (hi : i ≤ s.length) :
    AlgebraicGeometry.Surjective (s.schemesCurvesDef_724 D i hi) := by
  have := hf
  have := hs
  exact SchemesCurvesDataNs.surj_prop_lem_32 s D i hi

theorem supp_mem_of_ideal_scheme_lem_6 {X Y : Scheme.{u}} (f : X ⟶ Y)
    (l : List Y.IdealSheafData) :
    (⋃ J ∈ l.map (fun D => D.comap f), (↑J.support : Set ↥X)) =
      (⇑f) ⁻¹' (⋃ J ∈ l, (↑J.support : Set ↥Y)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨J, matrix_eq_zero_lem_168, hx⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨D, hD, rfl⟩ := List.mem_map.1 matrix_eq_zero_lem_168
    exact Set.mem_preimage.2 (Set.mem_iUnion₂.2
      ⟨D, hD, (AlgebraicGeometry.Scheme.IdealSheafData.supp_mem_of_ideal_lem_30 ..).mp hx⟩)
  · intro hx
    obtain ⟨D, hD, hx⟩ := Set.mem_iUnion₂.1 (Set.mem_preimage.1 hx)
    exact Set.mem_iUnion₂.2
      ⟨D.comap f, List.mem_map.2 ⟨D, hD, rfl⟩,
        (AlgebraicGeometry.Scheme.IdealSheafData.supp_mem_of_ideal_lem_30 ..).mpr hx⟩

namespace SchemesCurvesNs308

private theorem ideal_mem_of_scheme_lem_14 {X : Scheme.{u}} (d : SchemesCurvesNs430 X)
    (E E' : List X.IdealSheafData) (h_step_hyp_336 : ∀ D ∈ E, D ∈ E') :
    ∀ (t : ℕ) (D : (d.obj t).IdealSheafData), D ∈ d.idealAbsDef_24 E t → D ∈ d.idealAbsDef_24 E' t := by
  intro t
  induction t with
  | zero =>
      intro D hD
      rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_462] at hD ⊢
      obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hD
      exact List.mem_map.2 ⟨A, h_step_hyp_336 A hA, rfl⟩
  | succ t ih =>
      intro D hD
      rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_144] at hD ⊢
      rcases List.mem_append.1 hD with hmem | hmem
      · obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hmem
        exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨A, ih A hA, rfl⟩))
      · exact List.mem_append.2 (Or.inr hmem)

theorem schemes_curves_mem_of_ideal_lem_24 (T : SchemesCurvesNs932.{u}) (d : SchemesCurvesNs430 T.scheme) (t : ℕ)
    (D : (d.obj t).IdealSheafData)
    (hD : D ∈ d.idealAbsDef_24 (SchemesCurvesNs346.schemesCurvesDef_4 T).boundary t) :
    D ∈ d.idealAbsDef_24 T.boundary t := by
  refine ideal_mem_of_scheme_lem_14 d _ _ ?_ t D hD
  intro A hA
  rw [SchemesCurvesNs346.schemes_curves_ne_lem_8] at hA
  exact (List.mem_filter.1 hA).1

section

variable (hinv : IdealSchemeStruct56.{u}) (P : ℕ → Prop) (A : ℕ → SchemesCurvesNs54.{u})
  (B : SchemesCurvesNs54.{u})

theorem schemes_curves_prop_lem_1206 (h_eq_hyp_2502 : SchemesCurvesNs356 hinv P A) (hd : SchemesCurvesStruct248 hinv P A B)
    (T : SchemesCurvesNs932.{u}) (h : MatrixLinearNs104 P T) (matrix_linear_le_lem_796 : T.mult = 1)
    (d : SchemesCurvesNs430 T.scheme)
    (artin_galois_eq_lem_782 : d.SchemesCurvesNs808 T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (hpb : SchemesCurvesNs138 (SchemesCurvesNs504.schemesCurvesDef_756 T h.valid)
      (SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (IsSchemesCurvesLePred2 A T)).schemesCurvesDef_28 d.schemesCurvesDef_28)
    (t : ℕ) (ht : t < d.length) :
    SchemesCurvesNs130 ((d.idealSchemeDef_92 T.schemesCurvesDef_52 T.ideal T.mult T.boundary artin_galois_eq_lem_782).schemesCurvesDef_138.IsAbsEqPred4 t)
      (SchemesCurvesNs590.schemesCurvesDef_454
        (d.idealSchemeDef_92 T.schemesCurvesDef_52 T.ideal T.mult T.boundary artin_galois_eq_lem_782).schemesCurvesDef_138 t)
      ((d.idealSchemeDef_92 T.schemesCurvesDef_52 T.ideal T.mult T.boundary artin_galois_eq_lem_782).schemesCurvesDef_138.ideal t)
      T.mult
      (SchemesCurvesNs590.IsSuppIffPred
        (d.idealSchemeDef_92 T.schemesCurvesDef_52 T.ideal T.mult T.boundary artin_galois_eq_lem_782).schemesCurvesDef_138 t)
      ((d.idealSchemeDef_92 T.schemesCurvesDef_52 T.ideal T.mult T.boundary artin_galois_eq_lem_782).schemesCurvesDef_138.center t) := by
  classical
  have matrix_linear_exists_of_mvpoly_poly_lem_80 := hd.prop_fld_1158 T h
  have h_eq_hyp_6076 := hd.surj_prop_lem_26 T h
  have h_step_hyp_40818 : SchemesCurvesNs504.IsIdealIdealLePred T h.valid = T.ideal :=
    hd.prop_fld_1560 T h.valid matrix_linear_le_lem_796
  have hmul : SchemesCurvesNs504.schemesCurvesDef_746 T = T.mult := by
    show IsSchemesCurvesLePred40 T.mult = T.mult
    rw [matrix_linear_le_lem_796]
    exact ideal_scheme_eq_lem_50
  have h_mem_hyp_750 : SchemesCurvesNs506 (SchemesCurvesNs504.schemesCurvesDef_756 T h.valid)
      (SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (IsSchemesCurvesLePred2 A T)).schemesCurvesDef_138.toSchemesCurvesNs174
      d.schemesCurvesDef_28 := hpb.schemeDef_22
  have hlen : (SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (IsSchemesCurvesLePred2 A T)).length = d.length :=
    SchemesCurvesDataNs.schemes_curves_eq_lem_4058 _ h_mem_hyp_750
  have htu : t ≤ (SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (IsSchemesCurvesLePred2 A T)).length := by omega
  have h_lt_hyp_1672 : t < (SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (IsSchemesCurvesLePred2 A T)).length := by omega
  have hN := hd.prop_fld_2250 T h d hpb
  have log_height_le_lem_26 : ∀ i < d.length, ∃ B',
      idealIdealSchemeDef_24 (d.map i) (d.center i) ^ (SchemesCurvesNs504.schemesCurvesDef_746 T) * B' =
        (d.idealAbsDef_8 (SchemesCurvesNs504.IsIdealIdealLePred T h.valid) (SchemesCurvesNs504.schemesCurvesDef_746 T) i).comap
          (d.map i) := by
    rw [h_step_hyp_40818, hmul]
    exact artin_galois_eq_lem_782.1
  have coreArithmeticDef_2274 := SchemesCurvesDataNs.schemes_curves_eq_of_ideal_lem_170
    (SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (IsSchemesCurvesLePred2 A T)) h_mem_hyp_750 log_height_le_lem_26 t htu
  have h_mem_hyp_3636 := SchemesCurvesDataNs.schemes_curves_eq_lem_1042
    (SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (IsSchemesCurvesLePred2 A T)) h_mem_hyp_750 t h_lt_hyp_1672
  have supp_coeff_le_of_mvpoly_poly_lem_80 := schemes_curves_prop_of_ideal_scheme_lem_470 matrix_linear_exists_of_mvpoly_poly_lem_80
    (SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (IsSchemesCurvesLePred2 A T)) h_mem_hyp_750 hN.1 hN.2 t htu
  have h_eq_hyp_5870 := schemes_curves_le_of_scheme_lem_22 (SchemesCurvesNs504.schemesCurvesDef_756 T h.valid)
    (SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (IsSchemesCurvesLePred2 A T)).schemesCurvesDef_138.toSchemesCurvesNs174 d.schemesCurvesDef_28
    (SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (IsSchemesCurvesLePred2 A T)).schemesCurvesDef_138.toSchemesCurvesNs174.length
    (fun i hi => h_mem_hyp_750.comp i hi) h_mem_hyp_750.comp_zero (fun i hi => h_mem_hyp_750.pullback i hi) t
    (SchemesCurvesDataNs.schemes_curves_le_of_ideal_scheme_lem_50 _ htu)
  have hw : (SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (IsSchemesCurvesLePred2 A T)).schemesCurvesDef_138.schemesCurvesDef_52 t ≫
      SchemesCurvesNs504.schemesCurvesDef_756 T h.valid =
      h_mem_hyp_750.comp t (SchemesCurvesDataNs.schemes_curves_le_of_ideal_scheme_lem_50 _ htu) ≫ d.proj t := by
    rw [← SchemesCurvesNs430.abs_eq_lem_860]
    exact h_eq_hyp_5870.w.symm
  have hw' : (SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (IsSchemesCurvesLePred2 A T)).schemesCurvesDef_138.schemesCurvesDef_52 t ≫
      SchemesCurvesNs504.schemesCurvesDef_756 T h.valid =
      ((SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (IsSchemesCurvesLePred2 A T)).schemesCurvesDef_724 h_mem_hyp_750 t htu) ≫
        d.proj t := hw
  have hcs := SchemesCurvesNs504.schemes_curves_eq_lem_124 T h.valid
  have e1 : (SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (IsSchemesCurvesLePred2 A T)).schemesCurvesDef_138.schemesCurvesDef_52 t ≫
      (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 =
      ((SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (IsSchemesCurvesLePred2 A T)).schemesCurvesDef_724 h_mem_hyp_750 t htu) ≫
        (d.proj t ≫ T.schemesCurvesDef_52) :=
    (congrArg (fun φ =>
        (SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (IsSchemesCurvesLePred2 A T)).schemesCurvesDef_138.schemesCurvesDef_52 t ≫ φ)
        hcs).trans
      (((Category.assoc _ _ _).symm).trans
        ((congrArg (fun φ => φ ≫ T.schemesCurvesDef_52) hw').trans (Category.assoc _ _ _)))
  have hci : d.idealAbsDef_8 (SchemesCurvesNs504.IsIdealIdealLePred T h.valid)
      (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).mult t = d.idealAbsDef_8 T.ideal T.mult t := by
    rw [h_step_hyp_40818, SchemesCurvesNs504.schemes_curves_eq_lem_1834, hmul]
  have e2 : (SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (IsSchemesCurvesLePred2 A T)).schemesCurvesDef_138.ideal t =
      (((d.idealSchemeDef_92 T.schemesCurvesDef_52 T.ideal T.mult T.boundary artin_galois_eq_lem_782).schemesCurvesDef_138.ideal t).comap
        ((SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (IsSchemesCurvesLePred2 A T)).schemesCurvesDef_724 h_mem_hyp_750 t htu)) := by
    simp only [SchemesCurvesDataNs.schemes_curves_eq_lem_2166, SchemesCurvesNs430.schemes_curves_eq_lem_3498]
    exact coreArithmeticDef_2274.trans (congrArg (fun J => J.comap
      ((SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (IsSchemesCurvesLePred2 A T)).schemesCurvesDef_724 h_mem_hyp_750 t htu)) hci)
  have matrix_linear_eq_lem_9940 : (SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (IsSchemesCurvesLePred2 A T)).schemesCurvesDef_138.center t =
      (((d.idealSchemeDef_92 T.schemesCurvesDef_52 T.ideal T.mult T.boundary artin_galois_eq_lem_782).schemesCurvesDef_138.center t).comap
        ((SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (IsSchemesCurvesLePred2 A T)).schemesCurvesDef_724 h_mem_hyp_750 t htu)) := by
    simp only [SchemesCurvesDataNs.schemes_curves_eq_lem_2120, SchemesCurvesNs430.schemes_curves_eq_lem_3296]
    exact h_mem_hyp_3636
  have matrix_linear_eq_lem_662 : SchemesCurvesNs590.IsSuppIffPred
      (SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (IsSchemesCurvesLePred2 A T)).schemesCurvesDef_138 t =
      ((SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (IsSchemesCurvesLePred2 A T)).schemesCurvesDef_724 h_mem_hyp_750 t htu) ⁻¹'
        SchemesCurvesNs590.IsSuppIffPred
          (d.idealSchemeDef_92 T.schemesCurvesDef_52 T.ideal T.mult T.boundary artin_galois_eq_lem_782).schemesCurvesDef_138 t := by
    simp only [supp_mem_of_ideal_scheme_lem_8, SchemesCurvesDataNs.schemes_curves_eq_lem_314,
      SchemesCurvesNs430.schemes_curves_eq_lem_2720]
    rw [supp_coeff_le_of_mvpoly_poly_lem_80]
    exact supp_mem_of_ideal_scheme_lem_6 _ _
  have hp : SchemesCurvesNs590.schemesCurvesDef_454
      (d.idealSchemeDef_92 T.schemesCurvesDef_52 T.ideal T.mult T.boundary artin_galois_eq_lem_782).schemesCurvesDef_138 t
      = d.proj t ≫ T.schemesCurvesDef_52 := by
    simp only [SchemesCurvesNs590.schemes_curves_eq_lem_2644, SchemesCurvesDataNs.schemes_curves_eq_lem_2364,
      SchemesCurvesNs430.schemes_curves_eq_lem_1316]
    rfl
  refine schemes_curves_prop_of_ideal_scheme_lem_456 hp.symm ?_
  refine hd.prop_fld_2288 T.base
      ((SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (IsSchemesCurvesLePred2 A T)).obj t) _ _
      ((SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (IsSchemesCurvesLePred2 A T)).schemesCurvesDef_724 h_mem_hyp_750 t htu) ?_ ?_
      _ _ _ _ ?_
  · exact hd.prop_fld_394 T h d h_mem_hyp_750 t htu
  · exact surj_prop_of_ideal_lem_4 matrix_linear_exists_of_mvpoly_poly_lem_80 h_eq_hyp_6076
      (SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (IsSchemesCurvesLePred2 A T)) h_mem_hyp_750 t htu
  · have hc : SchemesCurvesNs130
        ((SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (IsSchemesCurvesLePred2 A T)).schemesCurvesDef_138.IsAbsEqPred4 t)
        ((SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (IsSchemesCurvesLePred2 A T)).schemesCurvesDef_138.schemesCurvesDef_52 t ≫
          (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).schemesCurvesDef_52)
        ((SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (IsSchemesCurvesLePred2 A T)).schemesCurvesDef_138.ideal t) 1
        (SchemesCurvesNs590.IsSuppIffPred
          (SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (IsSchemesCurvesLePred2 A T)).schemesCurvesDef_138 t)
        ((SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (IsSchemesCurvesLePred2 A T)).schemesCurvesDef_138.center t) :=
      h_eq_hyp_2502.cert T h matrix_linear_le_lem_796 t h_lt_hyp_1672
    rw [e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662] at hc
    exact schemes_curves_prop_of_ideal_scheme_lem_452 matrix_linear_le_lem_796.symm hc

theorem schemes_curves_prop_lem_48 (h_eq_hyp_2502 : SchemesCurvesNs356 hinv P A) (hd : SchemesCurvesStruct248 hinv P A B)
    (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) (hdim : P T.dim)
    (h_step_hyp_30152 : ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞))
    (t : ℕ) (ht : t < (schemesCurvesDef_776 hinv A T).length) :
    SchemesCurvesNs130 ((schemesCurvesDef_776 hinv A T).IsAbsEqPred4 t)
      (SchemesCurvesNs590.schemesCurvesDef_454 (schemesCurvesDef_776 hinv A T) t)
      ((schemesCurvesDef_776 hinv A T).ideal t)
      T.mult
      (SchemesCurvesNs590.IsSuppIffPred (schemesCurvesDef_776 hinv A T) t)
      ((schemesCurvesDef_776 hinv A T).center t) := by
  classical
  rcases Nat.lt_or_ge T.mult 2 with matrix_linear_eq_zero_lem_508 | matrix_linear_eq_zero_lem_508
  · have matrix_linear_le_lem_796 : T.mult = 1 := le_antisymm (by omega) core_arithmetic_eq_lem_15176.one_le_mult
    by_cases hemp : IsIdealAbsIdealIffPred2 T.ideal T.mult = ∅
    · have h0 := schemes_curves_eq_zero_lem_160 hinv P A T core_arithmetic_eq_lem_15176 hdim h_step_hyp_30152 hemp
      omega
    · have hyp : MatrixLinearNs104 P T := ⟨hdim, h_step_hyp_30152, Set.nonempty_iff_ne_empty.2 hemp, core_arithmetic_eq_lem_15176⟩
      obtain ⟨d, hm', h_step_hyp_62988, heq⟩ := schemes_curves_exists_lem_98 hinv P A B h_eq_hyp_2502 hd T hyp
      have h_eq_hyp_5194 : (SchemesCurvesNs346.schemesCurvesDef_4 T).mult = 1 := by
        rw [SchemesCurvesNs346.schemes_curves_eq_lem_896]; exact matrix_linear_le_lem_796
      have h_step_hyp_33068 : MatrixLinearNs104 P (SchemesCurvesNs346.schemesCurvesDef_4 T) := hyp.schemesCurvesDef_4 hd
      have h_eq_hyp_7102 := hd.schemes_curves_eq_lem_3018 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_step_hyp_33068 d h_step_hyp_62988
      have h_step_hyp_40818 : SchemesCurvesNs504.IsIdealIdealLePred (SchemesCurvesNs346.schemesCurvesDef_4 T) h_step_hyp_33068.valid =
          (SchemesCurvesNs346.schemesCurvesDef_4 T).ideal :=
        hd.prop_fld_1560 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_step_hyp_33068.valid h_eq_hyp_5194
      have hmul : SchemesCurvesNs504.schemesCurvesDef_746 (SchemesCurvesNs346.schemesCurvesDef_4 T)
          = (SchemesCurvesNs346.schemesCurvesDef_4 T).mult := by
        show IsSchemesCurvesLePred40 (SchemesCurvesNs346.schemesCurvesDef_4 T).mult = (SchemesCurvesNs346.schemesCurvesDef_4 T).mult
        rw [h_eq_hyp_5194]
        exact ideal_scheme_eq_lem_50
      rw [h_step_hyp_40818, hmul] at h_eq_hyp_7102
      have h_le_hyp_1820 : t < d.length := by
        rw [heq] at ht
        rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2562, SchemesCurvesNs430.schemes_curves_eq_lem_3320] at ht
        exact ht
      have h_eq_hyp_6184 := schemes_curves_prop_lem_1206 hinv P A B h_eq_hyp_2502 hd (SchemesCurvesNs346.schemesCurvesDef_4 T) h_step_hyp_33068 h_eq_hyp_5194 d
        h_eq_hyp_7102 h_step_hyp_62988 t h_le_hyp_1820
      have hsub : SchemesCurvesNs590.IsSuppIffPred
          (d.idealSchemeDef_92 (SchemesCurvesNs346.schemesCurvesDef_4 T).schemesCurvesDef_52 (SchemesCurvesNs346.schemesCurvesDef_4 T).ideal
            (SchemesCurvesNs346.schemesCurvesDef_4 T).mult (SchemesCurvesNs346.schemesCurvesDef_4 T).boundary h_eq_hyp_7102).schemesCurvesDef_138 t ⊆
          SchemesCurvesNs590.IsSuppIffPred
            (d.idealSchemeDef_92 T.schemesCurvesDef_52 T.ideal T.mult T.boundary hm').schemesCurvesDef_138 t := by
        simp only [supp_mem_of_ideal_scheme_lem_8, SchemesCurvesDataNs.schemes_curves_eq_lem_314,
          SchemesCurvesNs430.schemes_curves_eq_lem_2720]
        intro x hx
        obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.1 hx
        exact Set.mem_iUnion₂.2 ⟨D, schemes_curves_mem_of_ideal_lem_24 T d t D hD, hxD⟩
      have hfin := schemes_curves_prop_of_ideal_scheme_lem_240 hsub h_eq_hyp_6184
      rw [heq]
      exact schemes_curves_prop_of_ideal_scheme_lem_452 (SchemesCurvesNs346.schemes_curves_eq_lem_896 T) hfin
  · exact SchemesCurvesNs130.schemes_curves_prop_of_ideal_scheme_lem_570 _ _ _ _ _ _ matrix_linear_eq_zero_lem_508

end

end SchemesCurvesNs308

end SchemesCurvesNs936
