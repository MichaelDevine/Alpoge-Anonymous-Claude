import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SplittingIdealIdeal52
import Reductions.SchemesCurves.SchemesCurvesNs936TailSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeEq
import Reductions.SchemesCurves.SchemesCurvesNs936ProdEqIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart53
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesPred78
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart7
import Reductions.SchemesCurves.SchemesCurvesNs936AppendIdealIdealLe
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs356
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart63
import Reductions.SchemesCurves.SchemesCurvesNs936ApplyCongr
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart54
import Reductions.SchemesCurves.SchemesCurvesNs936ListsIdealEq482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesListsNs2

theorem schemes_curves_prop_of_scheme_lem_472
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → SchemesCurvesNs54.{u}) (IsCoreArithmeticEqPred2670 : SchemesCurvesNs54.{u})
    (hspec : ∀ i : ℕ, SchemesCurvesNs880 P i (A i) IsCoreArithmeticEqPred2670)
    (hshift : SchemesCurvesNs544 P A)
    (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (hinv : IdealSchemeStruct56.{u})
    (T : SchemesCurvesNs932.{u}) (h_step_hyp_50318 : P T.dim)
    (S : SchemesCurvesNs932.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (hV : S.CoreArithmeticModelNs)
    (hO : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ (S.mult : ℕ∞))
    (h_step_hyp_34806 : S.dim ≤ T.dim)
    (hV' : (SchemesCurvesListsNs2.schemeDef_16 S q).CoreArithmeticModelNs)
    (h_le_hyp_68 : (SchemesCurvesListsNs2.schemeDef_16 S q).dim ≤ T.dim)
    (j : ℕ) (hj : j ≤ S.boundary.length) :
    Nonempty (SchemesCurvesNs654 q
      (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A (SchemesCurvesListsNs2.schemeDef_16 S q)
        (SchemesCurvesListsNs2.schemeDef_142 S q j)).schemesCurvesDef_138.toSchemesCurvesNs174
      (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A S j).schemesCurvesDef_138.toSchemesCurvesNs174) := by
  classical
  have : AlgebraicGeometry.Flat q := inferInstance
  revert hj
  induction j with
  | zero =>
    intro _
    have h_step_hyp_33400 : SchemesCurvesNs384.schemesCurvesDef_800 hinv T A S 0
        = SchemesCurvesNs936.idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary :=
      SchemesCurvesNs504.schemes_curves_eq_lem_340 hinv T (fun S₀ _ i => A i S₀) S
    have h_step_hyp_55764 : SchemesCurvesNs384.schemesCurvesDef_800 hinv T A (SchemesCurvesListsNs2.schemeDef_16 S q)
          (SchemesCurvesListsNs2.schemeDef_142 S q 0)
        = SchemesCurvesNs936.idealSchemeDef_94 (SchemesCurvesListsNs2.schemeDef_16 S q).schemesCurvesDef_52
            (SchemesCurvesListsNs2.schemeDef_16 S q).ideal (SchemesCurvesListsNs2.schemeDef_16 S q).mult
            (SchemesCurvesListsNs2.schemeDef_16 S q).boundary := by
      rw [SchemesCurvesListsNs2.schemes_curves_eq_zero_of_scheme_lem_22]
      exact SchemesCurvesNs504.schemes_curves_eq_lem_340 hinv T (fun S₀ _ i => A i S₀)
        (SchemesCurvesListsNs2.schemeDef_16 S q)
    rw [h_step_hyp_33400, h_step_hyp_55764]
    simp only [SchemesCurvesNs936.SchemesCurvesDataNs.schemes_curves_eq_lem_406]
    refine ⟨SchemesCurvesNs654.suppSchemeDef_4 q _ ?_ _ ?_⟩
    · intro i hi
      simp at hi
    · simp
  | succ j ih =>
    intro hj1
    have h_mem_hyp_3684 : j < S.boundary.length := Nat.lt_of_succ_le hj1
    obtain ⟨D⟩ := ih (Nat.le_of_succ_le hj1)
    have h_finite_hyp_148 : AlgebraicGeometry.LocallyOfFiniteType
        ((SchemesCurvesNs384.schemesCurvesDef_800 hinv T A S j).proj
            (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A S j).length ≫ S.schemesCurvesDef_52) :=
      SchemesCurvesNs246.schemes_curves_finite_lem_52 h_eq_hyp_2502 S hV _ _ le_rfl
    have h_finite_hyp_58 : AlgebraicGeometry.LocallyOfFiniteType
        ((SchemesCurvesNs384.schemesCurvesDef_800 hinv T A (SchemesCurvesListsNs2.schemeDef_16 S q)
              (SchemesCurvesListsNs2.schemeDef_142 S q j)).proj
            (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A (SchemesCurvesListsNs2.schemeDef_16 S q)
              (SchemesCurvesListsNs2.schemeDef_142 S q j)).length
          ≫ (SchemesCurvesListsNs2.schemeDef_16 S q).schemesCurvesDef_52) :=
      SchemesCurvesNs246.schemes_curves_finite_lem_52 h_eq_hyp_2502 (SchemesCurvesListsNs2.schemeDef_16 S q) hV'
        _ _ le_rfl
    have hm : 1 ≤ S.mult := hV.one_le_mult
    have h_step_hyp_48006 : (SchemesCurvesNs504.idealDef_54 S
          (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A S j) h_finite_hyp_148 [] 0).dim ≤ T.dim :=
      h_eq_hyp_2502.schemes_curves_le_of_ideal_lem_74 (T := T) hV (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A S j) h_finite_hyp_148 [] 0 h_step_hyp_34806
    have h_eq_hyp_6392 :
        P (SchemesCurvesNs504.idealDef_54 S (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A S j) h_finite_hyp_148 [] 0).dim :=
      hmono _ _ h_step_hyp_48006 h_step_hyp_50318
    have hVU := SchemesCurvesNs384.ideal_prop_lem_78 h_eq_hyp_2502 S hV
      (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A S j) h_finite_hyp_148
    have h_step_hyp_31118 : (SchemesCurvesNs504.idealDef_54 (SchemesCurvesListsNs2.schemeDef_16 S q)
          (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A (SchemesCurvesListsNs2.schemeDef_16 S q)
            (SchemesCurvesListsNs2.schemeDef_142 S q j)) h_finite_hyp_58 [] 0).dim ≤ T.dim :=
      h_eq_hyp_2502.schemes_curves_le_of_ideal_lem_74 (T := T) hV'
        (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A (SchemesCurvesListsNs2.schemeDef_16 S q)
          (SchemesCurvesListsNs2.schemeDef_142 S q j))
        h_finite_hyp_58 [] 0 h_le_hyp_68
    have h_step_hyp_38140 : P (SchemesCurvesNs504.idealDef_54 (SchemesCurvesListsNs2.schemeDef_16 S q)
          (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A (SchemesCurvesListsNs2.schemeDef_16 S q)
            (SchemesCurvesListsNs2.schemeDef_142 S q j)) h_finite_hyp_58 [] 0).dim :=
      hmono _ _ h_step_hyp_31118 h_step_hyp_50318
    have hVU' := SchemesCurvesNs384.ideal_prop_lem_78 h_eq_hyp_2502 (SchemesCurvesListsNs2.schemeDef_16 S q) hV'
      (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A (SchemesCurvesListsNs2.schemeDef_16 S q)
        (SchemesCurvesListsNs2.schemeDef_142 S q j))
      h_finite_hyp_58
    have h_eq_hyp_4800 : ∀ x : ↥(SchemesCurvesListsNs2.schemeDef_16 S q).scheme,
        idealIdealDef_62 (SchemesCurvesListsNs2.schemeDef_16 S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞) :=
      fun x => SchemesCurvesNs384.schemes_curves_le_of_scheme_lem_44 S q hV hO x
    have h_step_hyp_8786 : SchemesCurvesNs384.schemesCurvesDef_800 hinv T A S (j + 1)
        = SchemesCurvesNs346.idealDef_188 hinv T (fun S₀ _ i => A i S₀) S
            (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A S j) [] 0 j :=
      SchemesCurvesNs504.schemes_curves_eq_lem_2236 hinv T (fun S₀ _ i => A i S₀) S j
    by_cases h_step_hyp_23722 : (S.boundary[j]'h_mem_hyp_3684).comap q = ⊤
    · have h_step_hyp_58484 : SchemesCurvesListsNs2.schemeDef_142 S q (j + 1) = SchemesCurvesListsNs2.schemeDef_142 S q j :=
        SchemesCurvesListsNs2.schemes_curves_eq_of_scheme_lem_636 S q j h_mem_hyp_3684 h_step_hyp_23722
      rw [h_step_hyp_8786, h_step_hyp_58484]
      have h_lt_hyp_2288 : j < ((SchemesCurvesNs384.schemesCurvesDef_800 hinv T A S j).boundary
          (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A S j).length).length :=
        lt_of_lt_of_le h_mem_hyp_3684
          (SchemesCurvesListsNs2.schemes_curves_le_lem_82 S (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A S j))
      have h_step_hyp_16236 : (((SchemesCurvesNs384.schemesCurvesDef_800 hinv T A S j).boundary
              (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A S j).length).get ⟨j, h_lt_hyp_2288⟩).comap D.schemesCurvesDef_12
          = ⊤ := by
        rw [List.get_eq_getElem]
        exact SchemesCurvesListsNs2.schemes_curves_eq_lem_3356 S q
          (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A S j)
          (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A (SchemesCurvesListsNs2.schemeDef_16 S q)
            (SchemesCurvesListsNs2.schemeDef_142 S q j)) D h_eq_hyp_2502 hV hV' j h_mem_hyp_3684 h_step_hyp_23722
      exact SchemesCurvesNs556.schemes_curves_prop_of_scheme_lem_332 P A IsCoreArithmeticEqPred2670 j S q
        (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A S j)
        (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A (SchemesCurvesListsNs2.schemeDef_16 S q)
          (SchemesCurvesListsNs2.schemeDef_142 S q j))
        D h_finite_hyp_148 h_eq_hyp_2502 (hspec j) hV hm hO h_eq_hyp_6392 hVU h_lt_hyp_2288 h_step_hyp_16236 hinv T h_step_hyp_48006
    · have h_step_hyp_58484 : SchemesCurvesNs384.schemesCurvesDef_800 hinv T A (SchemesCurvesListsNs2.schemeDef_16 S q)
            (SchemesCurvesListsNs2.schemeDef_142 S q (j + 1))
          = SchemesCurvesNs346.idealDef_188 hinv T (fun S₀ _ i => A i S₀) (SchemesCurvesListsNs2.schemeDef_16 S q)
              (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A (SchemesCurvesListsNs2.schemeDef_16 S q)
                (SchemesCurvesListsNs2.schemeDef_142 S q j)) [] 0 (SchemesCurvesListsNs2.schemeDef_142 S q j) := by
        rw [SchemesCurvesListsNs2.schemes_curves_eq_of_scheme_lem_282 S q j h_mem_hyp_3684 h_step_hyp_23722]
        exact SchemesCurvesNs504.schemes_curves_eq_lem_2236 hinv T (fun S₀ _ i => A i S₀)
          (SchemesCurvesListsNs2.schemeDef_16 S q) (SchemesCurvesListsNs2.schemeDef_142 S q j)
      rw [h_step_hyp_8786, h_step_hyp_58484]
      exact ⟨SchemesCurvesNs76.schemesCurvesDef_150 (P := P) (A := A) (IsCoreArithmeticEqPred2670 := IsCoreArithmeticEqPred2670) (j := j) (S := S)
        (q := q) (s := SchemesCurvesNs384.schemesCurvesDef_800 hinv T A S j)
        (s' := SchemesCurvesNs384.schemesCurvesDef_800 hinv T A (SchemesCurvesListsNs2.schemeDef_16 S q)
          (SchemesCurvesListsNs2.schemeDef_142 S q j))
        (PolynomialRingsNs280 := D) (h_finite_hyp_148 := h_finite_hyp_148) (h_finite_hyp_58 := h_finite_hyp_58) (hinv := hinv) (T := T)
        (h_eq_hyp_2502 := h_eq_hyp_2502) (hspec := hspec j) (h_step_hyp_30448 := hspec (SchemesCurvesListsNs2.schemeDef_142 S q j))
        (hshift := hshift) (hV := hV) (hV' := hV') (hm := hm) (hO := hO) (h_eq_hyp_4800 := h_eq_hyp_4800)
        (hj := h_mem_hyp_3684) (h_step_hyp_23722 := h_step_hyp_23722) (h_eq_hyp_6392 := h_eq_hyp_6392) (hVU := hVU) (h_step_hyp_38140 := h_step_hyp_38140) (hVU' := hVU')
        (h_step_hyp_48006 := h_step_hyp_48006) (h_step_hyp_31118 := h_step_hyp_31118)⟩

def schemeDef_88
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → SchemesCurvesNs54.{u}) (IsCoreArithmeticEqPred2670 : SchemesCurvesNs54.{u})
    (hspec : ∀ i : ℕ, SchemesCurvesNs880 P i (A i) IsCoreArithmeticEqPred2670)
    (hshift : SchemesCurvesNs544 P A)
    (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (hinv : IdealSchemeStruct56.{u})
    (T : SchemesCurvesNs932.{u}) (h_step_hyp_50318 : P T.dim)
    (S : SchemesCurvesNs932.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (hV : S.CoreArithmeticModelNs)
    (hO : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ (S.mult : ℕ∞))
    (h_step_hyp_34806 : S.dim ≤ T.dim)
    (hV' : (SchemesCurvesListsNs2.schemeDef_16 S q).CoreArithmeticModelNs)
    (h_le_hyp_68 : (SchemesCurvesListsNs2.schemeDef_16 S q).dim ≤ T.dim)
    (j : ℕ) (hj : j ≤ S.boundary.length) :
    SchemesCurvesNs654 q
      (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A (SchemesCurvesListsNs2.schemeDef_16 S q)
        (SchemesCurvesListsNs2.schemeDef_142 S q j)).schemesCurvesDef_138.toSchemesCurvesNs174
      (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A S j).schemesCurvesDef_138.toSchemesCurvesNs174 :=
  (schemes_curves_prop_of_scheme_lem_472 P hmono A IsCoreArithmeticEqPred2670 hspec hshift h_eq_hyp_2502 hinv T h_step_hyp_50318 S q hV hO h_step_hyp_34806 hV' h_le_hyp_68
    j hj).some

end SchemesCurvesListsNs2

end SchemesCurvesNs936

end
