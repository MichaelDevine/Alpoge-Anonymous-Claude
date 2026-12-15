import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeSchemePart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme10
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs542
import Reductions.SchemesCurves.SchemesCurvesNs936SplittingIdealIdeal52
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs634
import Reductions.SchemesCurves.SchemesCurvesNs936SuppAbsIff
import Reductions.SchemesCurves.SchemesCurvesNs936BaseSuppSubsetIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart10
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesPred78
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart7
import Reductions.SchemesCurves.SchemesCurvesNs936AppendIdealIdealLe
import Reductions.SchemesCurves.SchemesCurvesNs936SuppEqIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs356
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart27
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart85
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

def IsSchemesCurvesEqPred296 {k : Type u} [Field k] (D : SchemesCurvesNs634.{u} k) : Prop :=
  SchemesCurvesNs130 D.matrix_linear_exists_of_lin_indep_matrix_lem D.schemesCurvesDef_52 D.ideal 1 D.IsSuppAbsIffPred D.center

theorem schemes_curves_eq_lem_1484 (k : Type u) [Field k] :
    IsIdealSchemeEqPred2 (fun D : SchemesCurvesNs634.{u} k => IsSchemesCurvesEqPred296 D) := by
  intro D A e hD
  show SchemesCurvesNs130 (D.convex_measure_le_lem_14 e).matrix_linear_exists_of_lin_indep_matrix_lem (D.convex_measure_le_lem_14 e).schemesCurvesDef_52 (D.convex_measure_le_lem_14 e).ideal 1
      (D.convex_measure_le_lem_14 e).IsSuppAbsIffPred (D.convex_measure_le_lem_14 e).center
  rw [SchemesCurvesNs634.schemes_curves_eq_of_scheme_lem_728, SchemesCurvesNs634.schemes_curves_eq_of_scheme_lem_1084, SchemesCurvesNs634.schemes_curves_eq_of_scheme_lem_302,
    SchemesCurvesNs634.schemes_curves_eq_of_scheme_lem_842]
  exact SchemesCurvesNs130.schemes_curves_prop_of_ideal_scheme_lem_316 e hD

namespace SchemesCurvesNs246

def IsSchemesCurvesPropPred104 (hinv : IdealSchemeStruct56.{u}) (A : ℕ → SchemesCurvesNs54.{u}) (P : ℕ → Prop)
    (T : SchemesCurvesNs932.{u}) (h : SchemesCurvesNs308.MatrixLinearNs104 P T) : Prop :=
  ∀ hft : AlgebraicGeometry.LocallyOfFiniteType
      ((schemesCurvesDef_316 T h.valid hinv A).proj (schemesCurvesDef_316 T h.valid hinv A).length ≫
        (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).schemesCurvesDef_52),
    ∀ artin_galois_eq_lem_782 : (SchemesCurvesNs430.schemesCurvesDef_538 (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).toSchemesCurvesNs174).SchemesCurvesNs808
        ((schemesCurvesDef_316 T h.valid hinv A).proj (schemesCurvesDef_316 T h.valid hinv A).length ≫
          (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).schemesCurvesDef_52)
        ((schemesCurvesDef_316 T h.valid hinv A).ideal (schemesCurvesDef_316 T h.valid hinv A).length)
        (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).mult
        ((schemesCurvesDef_316 T h.valid hinv A).boundary (schemesCurvesDef_316 T h.valid hinv A).length),
      ∀ i < (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).length,
        IsSchemesCurvesEqPred296
          ((idealDef_96 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid)
              (schemesCurvesDef_316 T h.valid hinv A) hft
              [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
                (SchemesCurvesNs504.idealDef_108 T h.valid)]
              (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length
              (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)) artin_galois_eq_lem_782).log_exp_le_of_norm_lem_12 i)

private theorem schemes_curves_mem_of_ideal_scheme_lem_48 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (u : SchemesCurvesDataNs p I m E) (D : (u.obj 0).IdealSheafData) (C : X.IdealSheafData)
    (hC : C ∈ E) (hD : D = C.comap u.toSchemesCurvesNs430.isoZero.hom) :
    D ∈ u.boundary 0 := by
  subst hD
  rw [u.boundary_zero]
  exact List.mem_map.2 ⟨C, hC, rfl⟩

private theorem supp_exists_of_ideal_lem {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (u : SchemesCurvesDataNs p I m E)
    (hN : ∀ i ≤ u.length, AlgebraicGeometry.IsLocallyNoetherian (u.obj i))
    {t : ℕ} (ht : t < u.length) (x : ↥(u.obj (t + 1)))
    (hx : ∃ J ∈ u.boundary t, (u.map t) x ∈ (J.support : Set ↥(u.obj t))) :
    ∃ J ∈ u.boundary (t + 1), x ∈ (J.support : Set ↥(u.obj (t + 1))) := by
  obtain ⟨J, matrix_eq_zero_lem_168, hJx⟩ := hx
  have h1 : x ∈ ⇑(u.map t) ⁻¹' (⋃ C ∈ u.boundary t, (C.support : Set ↥(u.obj t))) := by
    simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop]
    exact ⟨J, matrix_eq_zero_lem_168, hJx⟩
  have h2 := u.supp_mem_lem_46 hN ht h1
  simp only [Set.mem_iUnion, exists_prop] at h2
  exact h2

private theorem schemes_curves_prop_of_ideal_supp_lem_74 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (u : SchemesCurvesDataNs p I m E)
    (hN : ∀ i ≤ u.length, AlgebraicGeometry.IsLocallyNoetherian (u.obj i))
    (D : ∀ t : ℕ, (u.obj t).IdealSheafData)
    (hD0 : D 0 ∈ u.boundary 0)
    (core_arithmetic_exists_lem_630 : ∀ t, t < u.length → ∀ x : ↥(u.obj (t + 1)),
      x ∈ ((D (t + 1)).support : Set ↥(u.obj (t + 1))) →
        (u.map t) x ∈ ((D t).support : Set ↥(u.obj t))) :
    ∀ t, t ≤ u.length → ∀ x : ↥(u.obj t), x ∈ ((D t).support : Set ↥(u.obj t)) →
      ∃ J ∈ u.boundary t, x ∈ (J.support : Set ↥(u.obj t)) := by
  intro t
  induction t with
  | zero =>
      intro _ x hx
      exact ⟨D 0, hD0, hx⟩
  | succ n ih =>
      intro hn x hx
      have hn' : n < u.length := hn
      exact supp_exists_of_ideal_lem u hN hn' x (ih (le_of_lt hn') _ (core_arithmetic_exists_lem_630 n hn' x hx))

private theorem schemes_curves_prop_of_ideal_supp_lem_100 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (u : SchemesCurvesDataNs p I m E)
    (hN : ∀ i ≤ u.length, AlgebraicGeometry.IsLocallyNoetherian (u.obj i))
    (D : ∀ t : ℕ, (u.obj t).IdealSheafData)
    (hD0 : D 0 ∈ u.boundary 0)
    (core_arithmetic_exists_lem_630 : ∀ t, t < u.length → ∀ x : ↥(u.obj (t + 1)),
      x ∈ ((D (t + 1)).support : Set ↥(u.obj (t + 1))) →
        (u.map t) x ∈ ((D t).support : Set ↥(u.obj t)))
    (prop_fld_860 : ∀ t, t < u.length →
      ((u.center t).support : Set ↥(u.obj t)) ⊆ ((D t).support : Set ↥(u.obj t))) :
    ∀ i < u.length, IsSchemesCurvesEqPred296 (u.log_exp_le_of_norm_lem_12 i) := by
  intro i hi
  refine SchemesCurvesNs130.val_fld_2724 ?_
  intro x hx
  have hx' : x ∈ ((u.center i).support : Set ↥(u.obj i)) := hx
  obtain ⟨J, matrix_eq_zero_lem_168, hJx⟩ := schemes_curves_prop_of_ideal_supp_lem_74 u hN D hD0 core_arithmetic_exists_lem_630 i (le_of_lt hi) x (prop_fld_860 i hi hx')
  exact (SchemesCurvesNs634.supp_iff_lem_68 (u.log_exp_le_of_norm_lem_12 i) x).2 ⟨J, matrix_eq_zero_lem_168, hJx⟩

private theorem schemes_curves_lt_lem_80 (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (hinv : IdealSchemeStruct56.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → SchemesCurvesNs54.{u})
    (B : SchemesCurvesNs54.{u}) (j : ℕ) (hspec : SchemesCurvesNs880 P j (A j) B)
    (T S : SchemesCurvesNs932.{u}) (hV : S.CoreArithmeticModelNs) (hdim : S.dim ≤ T.dim) (h_step_hyp_50318 : P T.dim)
    (hO : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ (S.mult : ℕ∞))
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (hj : j < S.boundary.length)
    (hs : ∀ i < s.length, IsSchemesCurvesEqPred296 (s.log_exp_le_of_norm_lem_12 i)) :
    ∀ i < (SchemesCurvesNs346.idealDef_188 hinv T (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T) S s [] 0 j).length,
      IsSchemesCurvesEqPred296
        ((SchemesCurvesNs346.idealDef_188 hinv T (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T) S s [] 0
          j).log_exp_le_of_norm_lem_12 i) := by
  have hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52) :=
    schemes_curves_finite_lem_52 h_eq_hyp_2502 S hV s s.length le_rfl
  have h_step_hyp_47574 : SchemesCurvesNs108 (s.proj s.length ≫ S.schemesCurvesDef_52) (s.boundary s.length) := by
    have h0 := (h_eq_hyp_2502.val_fld_2082 S hV s.schemesCurvesDef_138 s.length le_rfl).val_fld_1686
    rw [SchemesCurvesNs932.schemes_curves_eq_lem_1128, SchemesCurvesNs932.schemes_curves_eq_lem_776,
      SchemesCurvesDataNs.schemes_curves_eq_lem_432, SchemesCurvesDataNs.schemes_curves_eq_lem_314] at h0
    exact h0
  have h_step_hyp_59650 : SchemesCurvesNs108 (s.proj s.length ≫ S.schemesCurvesDef_52)
      ([] ++ (s.boundary s.length).drop 0) := by
    rw [List.nil_append, List.drop_zero]
    exact h_step_hyp_47574
  have hVc : (SchemesCurvesNs504.idealDef_54 S s hft [] 0).CoreArithmeticModelNs :=
    schemes_curves_prop_of_ideal_lem_18 h_eq_hyp_2502 S hV s hft [] 0 h_step_hyp_59650
  have h_le_hyp_13746 : (SchemesCurvesNs504.idealDef_54 S s hft [] 0).dim ≤ T.dim :=
    h_eq_hyp_2502.schemes_curves_le_of_ideal_lem_74 hV s hft [] 0 hdim
  have h_step_hyp_33864 : P (SchemesCurvesNs504.idealDef_54 S s hft [] 0).dim := hmono _ _ h_le_hyp_13746 h_step_hyp_50318
  have hbl : (s.boundary s.length).length = S.boundary.length + s.length :=
    SchemesCurvesDataNs.schemes_curves_eq_lem_14 s s.length le_rfl
  have h_step_hyp_21996 : j < ([] ++ (s.boundary s.length).drop 0).length := by
    simp only [List.nil_append, List.drop_zero, hbl]
    omega
  have hsep : ∀ C ∈ (s.boundary s.length).take 0,
      IsIdealAbsIdealIffPred2 (s.ideal s.length) S.mult ∩ (C.support : Set ↥(s.obj s.length)) = ∅ := by
    intro C hC
    simp at hC
  have h_mem_hyp_3058 := SchemesCurvesNs182.schemes_curves_prop_of_ideal_lem_58 h_eq_hyp_2502 S hV hV.one_le_mult hO s hft [] 0 hVc
  have h_step_hyp_40508 := SchemesCurvesNs182.schemes_curves_prop_of_ideal_lem_244 h_eq_hyp_2502 S hV hV.one_le_mult hO s hft [] 0 hVc
  have h_mem_hyp_3684 : j < (SchemesCurvesNs504.idealDef_54 S s hft [] 0).boundary.length := by
    rw [SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_4]
    exact h_step_hyp_21996
  obtain ⟨CoreArithmeticNs1746, bv, -, hD0, prop_fld_860, hbt, h_step_hyp_58206, -, -⟩ :=
    hspec.shape (SchemesCurvesNs504.idealDef_54 S s hft [] 0) hVc h_step_hyp_33864 h_mem_hyp_3058 h_step_hyp_40508 h_mem_hyp_3684
  obtain ⟨artin_galois_eq_lem_782, heq, -⟩ :=
    SchemesCurvesNs182.schemes_curves_prop_lem_126 h_eq_hyp_2502 hinv T P A B j hspec
      (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T) (fun _ _ _ => rfl) S hV hV.one_le_mult hO s [] 0 hft
      h_le_hyp_13746 h_step_hyp_33864 hVc h_step_hyp_21996 hsep
  rw [heq]
  intro i hi
  refine SchemesCurvesDataNs.schemes_curves_prop_lem_182 s _ hinv (fun complexAnalyticDef_62 => IsSchemesCurvesEqPred296 complexAnalyticDef_62)
    (schemes_curves_eq_lem_1484 S.base) hs ?_ i hi
  have h_step_hyp_9888 : (SchemesCurvesNs504.idealDef_54 S s hft [] 0).boundary = s.boundary s.length := by
    rw [SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_4]
    simp
  have h_step_hyp_30336 : (SchemesCurvesNs504.idealDef_54 S s hft [] 0).boundary.get ⟨j, h_mem_hyp_3684⟩ ∈
      s.boundary s.length := by
    rw [← h_step_hyp_9888]
    exact List.getElem_mem h_mem_hyp_3684
  refine schemes_curves_prop_of_ideal_supp_lem_100 _ ?_ CoreArithmeticNs1746 ?_ ?_ ?_
  · intro n hn
    exact schemes_curves_prop_of_ideal_lem_208 h_eq_hyp_2502 S hV s hft [] 0 hVc
      (A j (SchemesCurvesNs504.idealDef_54 S s hft [] 0)) n hn
  · exact schemes_curves_mem_of_ideal_scheme_lem_48
      ((SchemesCurvesNs430.schemesCurvesDef_538 (A j (SchemesCurvesNs504.idealDef_54 S s hft [] 0)).toSchemesCurvesNs174).idealSchemeDef_92
        (s.proj s.length ≫ S.schemesCurvesDef_52) (s.ideal s.length) S.mult (s.boundary s.length) artin_galois_eq_lem_782)
      (CoreArithmeticNs1746 0) ((SchemesCurvesNs504.idealDef_54 S s hft [] 0).boundary.get ⟨j, h_mem_hyp_3684⟩) h_step_hyp_30336 hD0
  · intro n hn x hx
    by_cases polynomial_rings_eq_lem_496 : bv = true ∧ n = 0
    · have h_le_hyp_4920 : CoreArithmeticNs1746 (n + 1) = (CoreArithmeticNs1746 n).comap
          ((A j (SchemesCurvesNs504.idealDef_54 S s hft [] 0)).schemesCurvesDef_78 n) := by
        obtain ⟨h_step_hyp_51748, rfl⟩ := polynomial_rings_eq_lem_496
        exact (hbt h_step_hyp_51748).2.2
      rw [h_le_hyp_4920] at hx
      have hx2 : x ∈ ((CoreArithmeticNs1746 n).comap
          ((A j (SchemesCurvesNs504.idealDef_54 S s hft [] 0)).schemesCurvesDef_78 n)).support := hx
      exact (supp_iff_of_ideal_scheme_lem_14 _ _ x).1 hx2
    · rw [h_step_hyp_58206 n hn polynomial_rings_eq_lem_496] at hx
      exact supp_subset_of_ideal_scheme_lem_30 _ _ _ hx
  · exact prop_fld_860

theorem schemes_curves_prop_lem_290 (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (hinv : IdealSchemeStruct56.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → SchemesCurvesNs54.{u})
    (B : SchemesCurvesNs54.{u}) (hspec : ∀ j : ℕ, SchemesCurvesNs880 P j (A j) B)
    (T : SchemesCurvesNs932.{u}) (h : SchemesCurvesNs308.MatrixLinearNs104 P T)
    (h_eq_hyp_6184 : IsSchemesCurvesPropPred104 hinv A P T h) (h_step_hyp_736 : T.mult = 1) (t : ℕ)
    (ht : t <
      (SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T)).length) :
    SchemesCurvesNs130
      ((SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv
        (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T)).schemesCurvesDef_138.IsAbsEqPred4 t)
      ((SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv
          (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T)).schemesCurvesDef_138.schemesCurvesDef_52 t ≫
        (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).schemesCurvesDef_52)
      ((SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv
        (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T)).schemesCurvesDef_138.ideal t) 1
      ((SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv
        (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T)).schemesCurvesDef_138.IsSuppIffPred t)
      ((SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv
        (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T)).schemesCurvesDef_138.center t) := by
  have hV : (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).CoreArithmeticModelNs := schemes_curves_prop_lem_782 h_eq_hyp_2502 P T h
  have hO := schemes_curves_le_lem_210 h_eq_hyp_2502 P T h
  have h_step_hyp_34806 : (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).dim ≤ T.dim :=
    h_eq_hyp_2502.schemes_curves_le_lem_278 T h.valid
  have main : ∀ j : ℕ, j ≤ (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length →
      ∀ i < (SchemesCurvesNs346.idealAbsDef_2 hinv T (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T)
          (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid) j).length,
        IsSchemesCurvesEqPred296 ((SchemesCurvesNs346.idealAbsDef_2 hinv T (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T)
          (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid) j).log_exp_le_of_norm_lem_12 i) := by
    intro j
    induction j with
    | zero =>
        intro _ i hi
        rw [SchemesCurvesNs504.schemes_curves_eq_lem_340] at hi
        exact absurd hi (Nat.not_lt_zero i)
    | succ n ih =>
        intro hn
        have hnlt : n < (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length := hn
        rw [SchemesCurvesNs504.schemes_curves_eq_lem_2236]
        exact schemes_curves_lt_lem_80 h_eq_hyp_2502 hinv P hmono A B n (hspec n) T
          (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid) hV h_step_hyp_34806 h.val_fld_4430 hO _ hnlt
          (ih (le_of_lt hnlt))
  obtain ⟨hft, -, -, artin_galois_eq_lem_782, heq, -⟩ := schemes_curves_prop_lem_784 h_eq_hyp_2502 hinv P hmono A B hspec T h
  have key : ∀ i < (SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv
      (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T)).length,
      IsSchemesCurvesEqPred296 ((SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv
        (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T)).log_exp_le_of_norm_lem_12 i) := by
    rw [heq]
    intro i hi
    exact SchemesCurvesDataNs.schemes_curves_prop_lem_182 _ _ hinv (fun complexAnalyticDef_62 => IsSchemesCurvesEqPred296 complexAnalyticDef_62)
      (schemes_curves_eq_lem_1484 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).base)
      (main _ le_rfl) (h_eq_hyp_6184 hft artin_galois_eq_lem_782) i hi
  have hk := key t ht
  unfold IsSchemesCurvesEqPred296 at hk
  rw [SchemesCurvesDataNs.schemes_curves_eq_lem_3286] at hk
  rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2364]
  exact hk

end SchemesCurvesNs246

end SchemesCurvesNs936

end
