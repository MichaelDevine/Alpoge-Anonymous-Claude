import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs542
import Reductions.SchemesCurves.SchemesCurvesNs936CombinatoricsIdealIdeal14
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedIdealScheme
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme92
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransportPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs462
import Reductions.SchemesCurves.SchemesCurvesNs936ProdEqIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves772
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves284
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

def schemesCurvesDef_166 (T : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) : SchemesCurvesNs932.{u} :=
  @SchemesCurvesNs932.mk T.base T.instField (s.obj s.length)
    (s.proj s.length ≫ T.schemesCurvesDef_52) (s.ideal s.length) T.mult (s.boundary s.length)

@[simp]
theorem schemes_curves_eq_lem_2152 (T : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    (schemesCurvesDef_166 T s).base = T.base := rfl

@[simp]
theorem schemes_curves_eq_lem_1300 (T : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    (schemesCurvesDef_166 T s).scheme = s.obj s.length := rfl

@[simp]
theorem schemes_curves_eq_lem_3696 (T : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    (schemesCurvesDef_166 T s).schemesCurvesDef_52 = s.proj s.length ≫ T.schemesCurvesDef_52 := rfl

@[simp]
theorem schemes_curves_eq_lem_1738 (T : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    (schemesCurvesDef_166 T s).ideal = s.ideal s.length := rfl

@[simp]
theorem schemes_curves_eq_lem_3630 (T : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    (schemesCurvesDef_166 T s).mult = T.mult := rfl

@[simp]
theorem schemes_curves_eq_lem_1630 (T : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    (schemesCurvesDef_166 T s).boundary = s.boundary s.length := rfl

noncomputable abbrev schemesCurvesDef_102 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u}) (n : ℕ) :
    SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary :=
  SchemesCurvesDataNs.absDef_390 hinv
    (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) n

noncomputable abbrev schemesCurvesDef_818 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u}) : ℕ :=
  idealDef_200 hinv T.schemesCurvesDef_52 T.ideal T.mult T.boundary

theorem schemes_curves_ne_zero_lem_68 (T : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (h : SchemesCurvesDataNs.IsIdealSuppExistsPred s) :
    IsIdealAbsIdealExistsPred12 (schemesCurvesDef_166 T s).ideal (schemesCurvesDef_166 T s).mult
      (schemesCurvesDef_166 T s).boundary ≠ 0 := by
  intro h0
  have hc : idealSchemeIdealDef_12 (s.ideal s.length) T.mult (s.boundary s.length) = ⊤ :=
    schemes_curves_eq_of_ideal_scheme_lem_74 (s.ideal s.length) T.mult (s.boundary s.length) h0
  exact h.1 hc

theorem schemes_curves_prop_lem_344 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    (T : SchemesCurvesNs932.{u}) (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (hs : SchemesCurvesNs122.SchemesCurvesNs50 (schemesCurvesDef_166 T s))
    (h : IsIdealAbsIdealExistsPred12 (schemesCurvesDef_166 T s).ideal (schemesCurvesDef_166 T s).mult
      (schemesCurvesDef_166 T s).boundary ≠ 0) :
    SchemesCurvesDataNs.IsIdealSuppExistsPred s :=
  supp_exists_lem_30 h_step_hyp_854 hs h

private theorem schemes_curves_eq_lem_3146 (T : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) (n : ℕ) (hn : s.length = n) :
    schemesCurvesDef_166 T s =
      @SchemesCurvesNs932.mk T.base T.instField (s.obj n) (s.proj n ≫ T.schemesCurvesDef_52) (s.ideal n) T.mult
        (s.boundary n) := by
  subst hn
  rfl

private theorem schemes_curves_eq_of_ideal_scheme_lem_298 {k : Type u} [h_step_hyp_15118 : Field k] {A B : Scheme.{u}}
    (hAB : A = B) (q : B ⟶ Spec (CommRingCat.of k)) (J : B.IdealSheafData) (m : ℕ)
    (E : List B.IdealSheafData) :
    @SchemesCurvesNs932.mk k h_step_hyp_15118 A (eqToHom hAB ≫ q) (J.comap (eqToHom hAB)) m
        (List.map (fun D => D.comap (eqToHom hAB)) E) =
      @SchemesCurvesNs932.mk k h_step_hyp_15118 B q J m E := by
  subst hAB
  refine SchemesCurvesNs932.tendsto_abs_iff_lem _ _ ?_ ?_ ?_ <;> simp

private theorem schemes_curves_eq_of_ideal_scheme_lem_976 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (hinv : IdealSchemeStruct56.{u}) (s : SchemesCurvesDataNs p I m E)
    (h : ¬ SchemesCurvesDataNs.IsIdealSuppExistsPred s) :
    SchemesCurvesDataNs.schemesCurvesDef_224 hinv s = s := by
  unfold SchemesCurvesDataNs.schemesCurvesDef_224
  rw [dif_neg h]

private theorem schemes_curves_prop_lem_1168
    (h_step_hyp_854 : SchemesCurvesNs584.{u}) (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (hs : SchemesCurvesNs122.SchemesCurvesNs50 (schemesCurvesDef_166 T s)) :
    SchemesCurvesNs122.SchemesCurvesNs50
      (schemesCurvesDef_166 T (SchemesCurvesDataNs.schemesCurvesDef_224 hinv s)) := by
  by_cases core_arithmetic_exists_lem_630 : SchemesCurvesDataNs.IsIdealSuppExistsPred s
  · have hlen := SchemesCurvesDataNs.schemes_curves_eq_lem_256 hinv s core_arithmetic_exists_lem_630
    have hobj := SchemesCurvesDataNs.schemes_curves_eq_lem_2798 hinv s core_arithmetic_exists_lem_630
    have h_ideal_norm_ideal_le_hyp_10 := SchemesCurvesDataNs.schemes_curves_eq_lem_1792 hinv s core_arithmetic_exists_lem_630
    have h_step_hyp_21574 := SchemesCurvesDataNs.schemes_curves_eq_lem_1410 hinv s core_arithmetic_exists_lem_630
    have h_step_hyp_27034 := SchemesCurvesDataNs.schemes_curves_eq_lem_3060 hinv s core_arithmetic_exists_lem_630
    have artin_galois_exists_of_submodule_matrix_lem := schemes_curves_ne_zero_lem_68 T s core_arithmetic_exists_lem_630
    have key : schemesCurvesDef_166 T (SchemesCurvesDataNs.schemesCurvesDef_224 hinv s) =
        schemesCurvesDef_284 (schemesCurvesDef_166 T s) := by
      rw [schemes_curves_eq_lem_3146 T (SchemesCurvesDataNs.schemesCurvesDef_224 hinv s) (s.length + 1)
          hlen, h_step_hyp_27034, h_ideal_norm_ideal_le_hyp_10, h_step_hyp_21574]
      simp only [Category.assoc]
      exact schemes_curves_eq_of_ideal_scheme_lem_298 hobj _ _ _ _
    rw [key]
    exact schemes_curves_prop_lem_1328 h_step_hyp_854 hs artin_galois_exists_of_submodule_matrix_lem
  · rw [schemes_curves_eq_of_ideal_scheme_lem_976 hinv s core_arithmetic_exists_lem_630]
    exact hs

theorem schemes_curves_prop_lem_594
    (h_step_hyp_854 : SchemesCurvesNs584.{u}) (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (hT : SchemesCurvesNs122.SchemesCurvesNs50 T) (n : ℕ) :
    SchemesCurvesNs122.SchemesCurvesNs50 (schemesCurvesDef_166 T (schemesCurvesDef_102 hinv T n)) := by
  induction n with
  | zero =>
    have h0 : schemesCurvesDef_102 hinv T 0 =
        idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary :=
      SchemesCurvesDataNs.schemes_curves_eq_lem_2918 hinv _
    rw [h0]
    have val_fld_2864 : schemesCurvesDef_166 T (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) = T := by
      rw [schemes_curves_eq_lem_3146 T (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) 0
        (schemes_curves_eq_zero_of_ideal_scheme_lem_2 T.schemesCurvesDef_52 T.ideal T.mult T.boundary)]
      exact SchemesCurvesNs932.tendsto_abs_iff_lem T.scheme T.mult (Category.id_comp T.schemesCurvesDef_52)
        (schemes_curves_eq_of_ideal_scheme_lem_376 T.schemesCurvesDef_52 T.ideal T.mult T.boundary 0)
        (schemes_curves_eq_of_ideal_scheme_lem_444 T.schemesCurvesDef_52 T.ideal T.mult T.boundary 0)
    rw [val_fld_2864]
    exact hT
  | succ n ih =>
    have core_arithmetic_exists_lem_630 : schemesCurvesDef_102 hinv T (n + 1) =
        SchemesCurvesDataNs.schemesCurvesDef_224 hinv (schemesCurvesDef_102 hinv T n) :=
      SchemesCurvesDataNs.schemes_curves_eq_lem_3658 hinv _ n
    rw [core_arithmetic_exists_lem_630]
    exact schemes_curves_prop_lem_1168 h_step_hyp_854 hinv T
      (schemesCurvesDef_102 hinv T n) ih

theorem schemes_curves_ne_zero_lem_174 (hinv : IdealSchemeStruct56.{u})
    (T : SchemesCurvesNs932.{u}) (n : ℕ) (hn : n < schemesCurvesDef_818 hinv T) :
    IsIdealAbsIdealExistsPred12 (schemesCurvesDef_166 T (schemesCurvesDef_102 hinv T n)).ideal
        (schemesCurvesDef_166 T (schemesCurvesDef_102 hinv T n)).mult
        (schemesCurvesDef_166 T (schemesCurvesDef_102 hinv T n)).boundary ≠ 0 := by
  refine schemes_curves_ne_zero_lem_68 T (schemesCurvesDef_102 hinv T n) ?_
  exact schemes_curves_prop_of_ideal_lem_186 hinv T.schemesCurvesDef_52 T.ideal T.mult T.boundary n hn

private theorem schemes_curves_eq_lem_496 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (core_arithmetic_exists_lem_630 : SchemesCurvesDataNs.IsIdealSuppExistsPred s) :
    schemesCurvesDef_166 T (SchemesCurvesDataNs.schemesCurvesDef_224 hinv s) =
      schemesCurvesDef_284 (schemesCurvesDef_166 T s) := by
  have hlen := SchemesCurvesDataNs.schemes_curves_eq_lem_256 hinv s core_arithmetic_exists_lem_630
  have hobj := SchemesCurvesDataNs.schemes_curves_eq_lem_2798 hinv s core_arithmetic_exists_lem_630
  have h_ideal_norm_ideal_le_hyp_10 := SchemesCurvesDataNs.schemes_curves_eq_lem_1792 hinv s core_arithmetic_exists_lem_630
  have h_step_hyp_21574 := SchemesCurvesDataNs.schemes_curves_eq_lem_1410 hinv s core_arithmetic_exists_lem_630
  have h_step_hyp_27034 := SchemesCurvesDataNs.schemes_curves_eq_lem_3060 hinv s core_arithmetic_exists_lem_630
  simp only [schemesCurvesDef_166]
  rw [hlen, h_ideal_norm_ideal_le_hyp_10, h_step_hyp_21574, h_step_hyp_27034]
  simp only [Category.assoc]
  exact @schemes_curves_eq_of_ideal_scheme_lem_298 T.base T.instField _ _ hobj _ _ _ _

private theorem schemes_curves_prop_lem_396 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (hT : SchemesCurvesNs122.SchemesCurvesNs50 T) :
    ∃ n : ℕ, SchemesCurvesDataNs.IsIdealSchemeEqPred4 hinv
      (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) n := by
  by_contra hcon
  have h_step_hyp_36396 : ∀ n : ℕ, SchemesCurvesDataNs.IsIdealSuppExistsPred (schemesCurvesDef_102 hinv T n) := by
    intro n
    by_contra hn
    exact hcon ⟨n, (SchemesCurvesDataNs.schemes_curves_iff_lem_44 hinv
      (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) n).mpr hn⟩
  have hloc : ∀ n : ℕ, SchemesCurvesNs122.SchemesCurvesNs50
      (schemesCurvesDef_166 T (schemesCurvesDef_102 hinv T n)) :=
    fun n => schemes_curves_prop_lem_594 h_step_hyp_854 hinv T hT n
  have artin_galois_exists_of_submodule_matrix_lem : ∀ n : ℕ,
      IsIdealAbsIdealExistsPred12 (schemesCurvesDef_166 T (schemesCurvesDef_102 hinv T n)).ideal
        (schemesCurvesDef_166 T (schemesCurvesDef_102 hinv T n)).mult
        (schemesCurvesDef_166 T (schemesCurvesDef_102 hinv T n)).boundary ≠ 0 :=
    fun n => schemes_curves_ne_zero_lem_68 T (schemesCurvesDef_102 hinv T n) (h_step_hyp_36396 n)
  have hmono : ∀ n : ℕ, schemesCurvesDef_166 T (schemesCurvesDef_102 hinv T (n + 1)) =
      schemesCurvesDef_284 (schemesCurvesDef_166 T (schemesCurvesDef_102 hinv T n)) := by
    intro n
    have core_arithmetic_le_of_exp_norm_lem : schemesCurvesDef_102 hinv T (n + 1) =
        SchemesCurvesDataNs.schemesCurvesDef_224 hinv (schemesCurvesDef_102 hinv T n) :=
      SchemesCurvesDataNs.schemes_curves_eq_lem_3658 hinv
        (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) n
    rw [core_arithmetic_le_of_exp_norm_lem]
    exact schemes_curves_eq_lem_496 hinv T (schemesCurvesDef_102 hinv T n) (h_step_hyp_36396 n)
  have hdim : ∀ n : ℕ,
      schemeSchemeDef_8 (schemesCurvesDef_166 T (schemesCurvesDef_102 hinv T n)).scheme ≤ T.dim := by
    intro n
    induction n with
    | zero =>
      have h0 : schemesCurvesDef_102 hinv T 0 = idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary :=
        SchemesCurvesDataNs.schemes_curves_eq_lem_2918 hinv
          (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
      have mvpoly_poly_supp_mem_lem_114 : (schemesCurvesDef_166 T (schemesCurvesDef_102 hinv T 0)).scheme = T.scheme := by
        rw [schemes_curves_eq_lem_1300, h0, schemes_curves_eq_of_ideal_scheme_lem_802]
      exact le_of_eq (congrArg schemeSchemeDef_8 mvpoly_poly_supp_mem_lem_114)
    | succ n ih =>
      rw [hmono n]
      exact le_trans (schemes_curves_le_lem_152 h_step_hyp_854 (hloc n) (artin_galois_exists_of_submodule_matrix_lem n)) ih
  have h_exists_hyp_268 : ∀ n : ℕ,
      schemesCurvesDef_100 T.dim (schemesCurvesDef_166 T (schemesCurvesDef_102 hinv T (n + 1))) <
        schemesCurvesDef_100 T.dim (schemesCurvesDef_166 T (schemesCurvesDef_102 hinv T n)) := by
    intro n
    have h' : IsIdealAbsIdealExistsPred12 (schemesCurvesDef_284 (schemesCurvesDef_166 T (schemesCurvesDef_102 hinv T n))).ideal
        (schemesCurvesDef_284 (schemesCurvesDef_166 T (schemesCurvesDef_102 hinv T n))).mult
        (schemesCurvesDef_284 (schemesCurvesDef_166 T (schemesCurvesDef_102 hinv T n))).boundary ≠ 0 := by
      rw [← hmono n]
      exact artin_galois_exists_of_submodule_matrix_lem (n + 1)
    rw [hmono n]
    exact schemes_curves_lt_lem_56 h_step_hyp_854 (hloc n) (artin_galois_exists_of_submodule_matrix_lem n) (hdim n) h'
  have main : ∀ a : Lex (ℕ × Lex (ℕ × ℕ)), Acc (· < ·) a → ∀ n : ℕ,
      schemesCurvesDef_100 T.dim (schemesCurvesDef_166 T (schemesCurvesDef_102 hinv T n)) = a → False := by
    intro a ha
    induction ha with
    | intro x hx ih =>
      intro n hn
      refine ih (schemesCurvesDef_100 T.dim
        (schemesCurvesDef_166 T (schemesCurvesDef_102 hinv T (n + 1)))) ?_ (n + 1) rfl
      rw [← hn]
      exact h_exists_hyp_268 n
  exact main (schemesCurvesDef_100 T.dim (schemesCurvesDef_166 T (schemesCurvesDef_102 hinv T 0)))
    (wellFounded_lt.apply _) 0 rfl

theorem schemes_curves_eq_zero_lem_144 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (hT : SchemesCurvesNs122.SchemesCurvesNs50 T) :
    IsIdealAbsIdealExistsPred12 (schemesCurvesDef_166 T (schemesCurvesDef_102 hinv T (schemesCurvesDef_818 hinv T))).ideal
        (schemesCurvesDef_166 T (schemesCurvesDef_102 hinv T (schemesCurvesDef_818 hinv T))).mult
        (schemesCurvesDef_166 T (schemesCurvesDef_102 hinv T (schemesCurvesDef_818 hinv T))).boundary = 0 := by
  by_contra coeff_ne_zero_of_val_lem
  have h_not_hyp_66 := schemes_curves_prop_of_ideal_lem_344 hinv T.schemesCurvesDef_52 T.ideal T.mult T.boundary
    (schemes_curves_prop_lem_396 h_step_hyp_854 hinv T hT)
  have hnot := (SchemesCurvesDataNs.schemes_curves_iff_lem_44 hinv
    (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) (schemesCurvesDef_818 hinv T)).mp h_not_hyp_66
  exact hnot (schemes_curves_prop_lem_344 h_step_hyp_854 T
    (schemesCurvesDef_102 hinv T (schemesCurvesDef_818 hinv T))
    (schemes_curves_prop_lem_594 h_step_hyp_854 hinv T hT
      (schemesCurvesDef_818 hinv T)) coeff_ne_zero_of_val_lem)

theorem schemes_curves_not_lem_4 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (hT : SchemesCurvesNs122.SchemesCurvesNs50 T) :
    ¬ SchemesCurvesDataNs.IsIdealSuppExistsPred (schemesCurvesDef_102 hinv T (schemesCurvesDef_818 hinv T)) := by
  intro h
  have h0 : IsIdealAbsIdealExistsPred12 (schemesCurvesDef_166 T (schemesCurvesDef_102 hinv T (schemesCurvesDef_818 hinv T))).ideal
      (schemesCurvesDef_166 T (schemesCurvesDef_102 hinv T (schemesCurvesDef_818 hinv T))).mult
      (schemesCurvesDef_166 T (schemesCurvesDef_102 hinv T (schemesCurvesDef_818 hinv T))).boundary = 0 :=
    schemes_curves_eq_zero_lem_144 h_step_hyp_854 hinv T hT
  exact schemes_curves_ne_zero_lem_68 T
    (schemesCurvesDef_102 hinv T (schemesCurvesDef_818 hinv T)) h h0

theorem schemes_curves_prop_lem_512 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (hT : SchemesCurvesNs122.SchemesCurvesNs50 T) :
    SchemesCurvesDataNs.IsIdealSchemeEqPred4 hinv
      (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) (schemesCurvesDef_818 hinv T) := by
  refine (SchemesCurvesDataNs.schemes_curves_iff_lem_44 hinv
      (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) (schemesCurvesDef_818 hinv T)).mpr ?_
  exact schemes_curves_not_lem_4 h_step_hyp_854 hinv T hT

theorem schemes_curves_prop_lem_216 (h_step_hyp_854 : SchemesCurvesNs584.{u}) (hinv : IdealSchemeStruct56.{u})
    (T : SchemesCurvesNs932.{u}) (hT : SchemesCurvesNs122.SchemesCurvesNs50 T) :
    ∃ n : ℕ, SchemesCurvesDataNs.IsIdealSchemeEqPred4 hinv
      (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) n :=
  ⟨schemesCurvesDef_818 hinv T, schemes_curves_prop_lem_512 h_step_hyp_854 hinv T hT⟩

theorem schemes_curves_eq_lem_1488 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u}) :
    (schemesCurvesDef_546 hinv T).length = schemesCurvesDef_818 hinv T := by
  rw [schemes_curves_eq_lem_742, SchemesCurvesDataNs.schemes_curves_eq_lem_2562, schemes_curves_eq_of_ideal_lem_400]

theorem schemes_curves_eq_zero_lem_92 (hinv : IdealSchemeStruct56.{u}) :
    ∀ T : SchemesCurvesNs932.{u}, SchemesCurvesNs122.SchemesCurvesNs50 T →
      IsIdealAbsIdealIffPred2 T.ideal T.mult = ∅ → (schemesCurvesDef_546 hinv T).length = 0 := by
  intro T hT hcs
  have artin_galois_exists_of_submodule_matrix_lem : IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary = 0 :=
    schemes_curves_eq_zero_lem_158 hT.valid hcs
  have val_fld_2864 : schemesCurvesDef_166 T (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) = T := by
    rw [schemes_curves_eq_lem_3146 T (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) 0
      (schemes_curves_eq_zero_of_ideal_scheme_lem_2 T.schemesCurvesDef_52 T.ideal T.mult T.boundary)]
    exact SchemesCurvesNs932.tendsto_abs_iff_lem T.scheme T.mult (Category.id_comp T.schemesCurvesDef_52)
      (schemes_curves_eq_of_ideal_scheme_lem_376 T.schemesCurvesDef_52 T.ideal T.mult T.boundary 0)
      (schemes_curves_eq_of_ideal_scheme_lem_444 T.schemesCurvesDef_52 T.ideal T.mult T.boundary 0)
  have hns : ¬ SchemesCurvesDataNs.IsIdealSuppExistsPred
      (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) := by
    intro core_arithmetic_exists_lem_630
    have h := schemes_curves_ne_zero_lem_68 T
      (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) core_arithmetic_exists_lem_630
    rw [val_fld_2864] at h
    exact h artin_galois_exists_of_submodule_matrix_lem
  have witt_subspace_eq_zero_lem_174 : SchemesCurvesDataNs.absDef_308 hinv
      (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) = 0 :=
    SchemesCurvesDataNs.schemes_curves_eq_zero_lem_14 hinv
      (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) hns
  rw [schemes_curves_eq_lem_1488]
  exact (schemes_curves_eq_of_ideal_lem_32 hinv T.schemesCurvesDef_52 T.ideal T.mult T.boundary).trans witt_subspace_eq_zero_lem_174

theorem schemes_curves_prop_lem_894 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    (hinv : IdealSchemeStruct56.{u}) :
    ∀ T : SchemesCurvesNs932.{u}, SchemesCurvesNs122.SchemesCurvesNs50 T →
      SchemesCurvesNs590.IsSchemesCurvesIffPred30 (schemesCurvesDef_546 hinv T) := by
  intro T hT
  have h_step_hyp_18768 : SchemesCurvesNs122.SchemesCurvesNs50
      (schemesCurvesDef_166 T (schemesCurvesDef_102 hinv T (schemesCurvesDef_818 hinv T))) :=
    schemes_curves_prop_lem_594 h_step_hyp_854 hinv T hT (schemesCurvesDef_818 hinv T)
  have witt_subspace_eq_zero_lem_174 := schemes_curves_eq_zero_lem_144 h_step_hyp_854 hinv T hT
  have hcs := schemes_curves_eq_lem_386 h_step_hyp_854 h_step_hyp_18768 witt_subspace_eq_zero_lem_174
  refine (SchemesCurvesNs590.schemes_curves_iff_lem_168 _).mpr ?_
  rw [schemes_curves_eq_lem_742, SchemesCurvesDataNs.schemes_curves_eq_lem_2936]
  exact hcs

private theorem supp_nonempty_of_ideal_lem {A B : Scheme.{u}} (h : A = B)
    (J : B.IdealSheafData) (matrix_eq_zero_lem_168 : (J.support : Set ↥B).Nonempty) :
    ((J.comap (eqToHom h)).support : Set ↥A).Nonempty := by
  subst h
  obtain ⟨x, hx⟩ := matrix_eq_zero_lem_168
  exact ⟨x, Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mpr (by simpa using hx)⟩

theorem supp_lt_lem_2 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    (hinv : IdealSchemeStruct56.{u}) :
    ∀ T : SchemesCurvesNs932.{u}, SchemesCurvesNs122.SchemesCurvesNs50 T →
      ∀ i < (schemesCurvesDef_546 hinv T).length,
        (((schemesCurvesDef_546 hinv T).center i).support :
          Set ↥((schemesCurvesDef_546 hinv T).IsAbsEqPred4 i)).Nonempty := by
  intro T hT i hi
  rw [schemes_curves_eq_lem_1488] at hi
  have hlen : i < idealDef_200 hinv T.schemesCurvesDef_52 T.ideal T.mult T.boundary := hi
  have hs := schemes_curves_prop_lem_594 h_step_hyp_854 hinv T hT i
  have artin_galois_exists_of_submodule_matrix_lem := schemes_curves_ne_zero_lem_174 hinv T i hlen
  have coeff_ne_zero_of_val_lem : ((idealSchemeIdealDef_12 (schemesCurvesDef_166 T (schemesCurvesDef_102 hinv T i)).ideal
      (schemesCurvesDef_166 T (schemesCurvesDef_102 hinv T i)).mult
      (schemesCurvesDef_166 T (schemesCurvesDef_102 hinv T i)).boundary).support :
      Set ↥(schemesCurvesDef_166 T (schemesCurvesDef_102 hinv T i)).scheme).Nonempty := by
    rw [supp_eq_lem_66 h_step_hyp_854 hs artin_galois_exists_of_submodule_matrix_lem]
    exact schemes_curves_nonempty_lem_10 h_step_hyp_854 hs artin_galois_exists_of_submodule_matrix_lem
  have hsupp : ((SchemesCurvesDataNs.idealDef_252 (schemesCurvesDef_102 hinv T i)).support :
      Set ↥((schemesCurvesDef_102 hinv T i).obj (schemesCurvesDef_102 hinv T i).length)).Nonempty := coeff_ne_zero_of_val_lem
  rw [schemes_curves_eq_lem_742, SchemesCurvesDataNs.schemes_curves_eq_lem_2120,
    schemes_curves_eq_of_ideal_lem_454 hinv T.schemesCurvesDef_52 T.ideal T.mult T.boundary i hlen]
  exact supp_nonempty_of_ideal_lem
    (schemes_curves_eq_of_ideal_lem_126 hinv T.schemesCurvesDef_52 T.ideal T.mult T.boundary i (Nat.le_of_lt hlen))
    (SchemesCurvesDataNs.idealDef_252 (schemesCurvesDef_102 hinv T i)) hsupp

private theorem supp_mem_lem_62 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (hT : SchemesCurvesNs122.SchemesCurvesNs50 T) (i : ℕ) (hi : i < schemesCurvesDef_818 hinv T) :
    ((SchemesCurvesDataNs.idealDef_252 (schemesCurvesDef_102 hinv T i)).support :
        Set ↥((schemesCurvesDef_102 hinv T i).obj (schemesCurvesDef_102 hinv T i).length)) ⊆
      ⋃ D ∈ (schemesCurvesDef_102 hinv T i).boundary (schemesCurvesDef_102 hinv T i).length,
        ((D.support : Set ↥((schemesCurvesDef_102 hinv T i).obj (schemesCurvesDef_102 hinv T i).length))) :=
  supp_mem_lem_24 h_step_hyp_854
    (schemes_curves_prop_lem_594 h_step_hyp_854 hinv T hT i)
    (schemes_curves_ne_zero_lem_174 hinv T i hi)

theorem supp_lt_lem (h_step_hyp_854 : SchemesCurvesNs584.{u})
    (hinv : IdealSchemeStruct56.{u}) :
    ∀ T : SchemesCurvesNs932.{u}, SchemesCurvesNs122.SchemesCurvesNs50 T →
      ∀ i < (schemesCurvesDef_546 hinv T).length,
        ↑((schemesCurvesDef_546 hinv T).center i).support ⊆
          SchemesCurvesNs590.IsSuppIffPred (schemesCurvesDef_546 hinv T) i := by
  intro T hT i hi
  have convexMeasureDef_912 : i < schemesCurvesDef_818 hinv T := by
    rwa [schemes_curves_eq_lem_1488] at hi
  have h_step_hyp_60468 := schemes_curves_eq_of_ideal_lem_454 hinv T.schemesCurvesDef_52 T.ideal T.mult T.boundary i convexMeasureDef_912
  have supp_coeff_le_of_mvpoly_poly_lem_80 := schemes_curves_eq_of_ideal_lem_430 hinv T.schemesCurvesDef_52 T.ideal T.mult T.boundary i (Nat.le_of_lt convexMeasureDef_912)
  rw [schemes_curves_eq_lem_742]
  intro x hx
  rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2120, h_step_hyp_60468] at hx
  refine (SchemesCurvesNs590.supp_iff_lem_58 _ _ _).mpr ?_
  rw [SchemesCurvesDataNs.schemes_curves_eq_lem_314, supp_coeff_le_of_mvpoly_poly_lem_80]
  obtain ⟨D, hD, hxD⟩ :=
    Set.mem_iUnion₂.mp
      (supp_mem_lem_62 h_step_hyp_854 hinv T hT i convexMeasureDef_912
        (Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mp hx))
  exact ⟨_, List.mem_map.mpr ⟨D, hD, rfl⟩, Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mpr hxD⟩

private theorem schemes_curves_eq_of_ideal_scheme_lem_220 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (d : SchemesCurvesDataNs p I m E) :
    SchemesCurvesDataNs.idealDef_252 d =
      idealSchemeIdealDef_12 (d.ideal d.length) m (d.boundary d.length) := rfl

private theorem schemes_curves_eq_of_ideal_scheme_lem_368 {X Y : Scheme.{u}} (h : X = Y)
    (J : Y.IdealSheafData) (m : ℕ) (E : List Y.IdealSheafData) :
    idealSchemeIdealDef_12 (J.comap (eqToHom h)) m (List.map (fun D => D.comap (eqToHom h)) E) =
      (idealSchemeIdealDef_12 J m E).comap (eqToHom h) := by
  subst h
  simp

theorem schemes_curves_lt_lem_106 (h_step_hyp_60094 : SchemesCurvesNs584.{u})
    (hinv : IdealSchemeStruct56.{u}) :
    ∀ T : SchemesCurvesNs932.{u}, SchemesCurvesNs122.SchemesCurvesNs50 T →
      ∀ i < (schemesCurvesDef_546 hinv T).length,
        (schemesCurvesDef_546 hinv T).center i =
          idealSchemeIdealDef_12 ((schemesCurvesDef_546 hinv T).ideal i) T.mult
            ((schemesCurvesDef_546 hinv T).boundary i) := by
  intro T _ i hi
  rw [schemes_curves_eq_lem_1488 hinv T] at hi
  have hi' : i < idealDef_200 hinv T.schemesCurvesDef_52 T.ideal T.mult T.boundary := hi
  have hle : i ≤ idealDef_200 hinv T.schemesCurvesDef_52 T.ideal T.mult T.boundary := le_of_lt hi'
  have hobj := schemes_curves_eq_of_ideal_lem_126 hinv T.schemesCurvesDef_52 T.ideal T.mult T.boundary i hle
  rw [schemes_curves_eq_lem_742, SchemesCurvesDataNs.schemes_curves_eq_lem_2120,
    SchemesCurvesDataNs.schemes_curves_eq_lem_2166, SchemesCurvesDataNs.schemes_curves_eq_lem_314,
    schemes_curves_eq_of_ideal_lem_454 hinv T.schemesCurvesDef_52 T.ideal T.mult T.boundary i hi',
    schemes_curves_eq_of_ideal_lem_452 hinv T.schemesCurvesDef_52 T.ideal T.mult T.boundary i hle,
    schemes_curves_eq_of_ideal_lem_430 hinv T.schemesCurvesDef_52 T.ideal T.mult T.boundary i hle,
    schemes_curves_eq_of_ideal_scheme_lem_220]
  exact (schemes_curves_eq_of_ideal_scheme_lem_368 hobj _ T.mult _).symm

private theorem schemes_curves_eq_of_ideal_scheme_lem_1052 {A B : Scheme.{u}} (h : A = B)
    (J : B.IdealSheafData) (m : ℕ) (E : List B.IdealSheafData) :
    IsIdealAbsIdealExistsPred12 (J.comap (eqToHom h)) m (List.map (fun D => D.comap (eqToHom h)) E) =
      IsIdealAbsIdealExistsPred12 J m E := by
  subst h
  simp

theorem schemes_curves_ne_zero_lem_22 (h_step_hyp_60094 : SchemesCurvesNs584.{u})
    (hinv : IdealSchemeStruct56.{u}) :
    ∀ T : SchemesCurvesNs932.{u}, SchemesCurvesNs122.SchemesCurvesNs50 T →
      ∀ i < (schemesCurvesDef_546 hinv T).length,
        IsIdealAbsIdealExistsPred12 ((schemesCurvesDef_546 hinv T).ideal i) T.mult
          ((schemesCurvesDef_546 hinv T).boundary i) ≠ 0 := by
  intro T _ i hi
  rw [schemes_curves_eq_lem_1488] at hi
  have hlt : i < idealDef_200 hinv T.schemesCurvesDef_52 T.ideal T.mult T.boundary := hi
  have hle : i ≤ idealDef_200 hinv T.schemesCurvesDef_52 T.ideal T.mult T.boundary := Nat.le_of_lt hlt
  have artin_galois_exists_of_submodule_matrix_lem : IsIdealAbsIdealExistsPred12
      ((SchemesCurvesDataNs.absDef_390 hinv
          (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) i).ideal
        (SchemesCurvesDataNs.absDef_390 hinv
          (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) i).length) T.mult
      ((SchemesCurvesDataNs.absDef_390 hinv
          (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) i).boundary
        (SchemesCurvesDataNs.absDef_390 hinv
          (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) i).length) ≠ 0 :=
    schemes_curves_ne_zero_lem_174 hinv T i hlt
  have h_zmod_eq_hyp_14 := schemes_curves_eq_of_ideal_scheme_lem_1052
      (schemes_curves_eq_of_ideal_lem_126 hinv T.schemesCurvesDef_52 T.ideal T.mult T.boundary i hle)
      ((SchemesCurvesDataNs.absDef_390 hinv
          (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) i).ideal
        (SchemesCurvesDataNs.absDef_390 hinv
          (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) i).length) T.mult
      ((SchemesCurvesDataNs.absDef_390 hinv
          (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) i).boundary
        (SchemesCurvesDataNs.absDef_390 hinv
          (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) i).length)
  rw [schemes_curves_eq_lem_742, SchemesCurvesDataNs.schemes_curves_eq_lem_2166,
    SchemesCurvesDataNs.schemes_curves_eq_lem_314,
    schemes_curves_eq_of_ideal_lem_452 hinv T.schemesCurvesDef_52 T.ideal T.mult T.boundary i hle,
    schemes_curves_eq_of_ideal_lem_430 hinv T.schemesCurvesDef_52 T.ideal T.mult T.boundary i hle]
  intro h0
  exact artin_galois_exists_of_submodule_matrix_lem (h_zmod_eq_hyp_14.symm.trans h0)

private theorem schemes_curves_eq_of_ideal_scheme_lem_458 {X Y : Scheme.{u}} (h : X = Y)
    (J : Y.IdealSheafData) (F : List Y.IdealSheafData) (m : ℕ)
    (h_step_hyp_18768 : ∀ y ∈ IsIdealAbsIdealIffPred2 J m, SchemesCurvesNs122.SchemesCurvesNs462 F J y)
    (x : ↥X) (hx : x ∈ IsIdealAbsIdealIffPred2 (J.comap (eqToHom h)) m) :
    SchemesCurvesNs122.SchemesCurvesNs462 (List.map (fun D => D.comap (eqToHom h)) F)
      (J.comap (eqToHom h)) x := by
  subst h
  have hx' : x ∈ IsIdealAbsIdealIffPred2 J m := by simpa using hx
  simpa using h_step_hyp_18768 x hx'

theorem schemes_curves_le_lem_138 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    (hinv : IdealSchemeStruct56.{u}) :
    ∀ T : SchemesCurvesNs932.{u}, SchemesCurvesNs122.SchemesCurvesNs50 T →
      ∀ i ≤ (schemesCurvesDef_546 hinv T).length,
        ∀ x ∈ IsIdealAbsIdealIffPred2 ((schemesCurvesDef_546 hinv T).ideal i) T.mult,
          SchemesCurvesNs122.SchemesCurvesNs462 ((schemesCurvesDef_546 hinv T).boundary i)
            ((schemesCurvesDef_546 hinv T).ideal i) x := by
  intro T hT i hi
  have convexMeasureDef_912 : i ≤ idealDef_200 hinv T.schemesCurvesDef_52 T.ideal T.mult T.boundary := by
    rwa [schemes_curves_eq_lem_1488] at hi
  have coreArithmeticDef_2274 := schemes_curves_eq_of_ideal_lem_452 hinv T.schemesCurvesDef_52 T.ideal T.mult T.boundary i convexMeasureDef_912
  have supp_coeff_le_of_mvpoly_poly_lem_80 := schemes_curves_eq_of_ideal_lem_430 hinv T.schemesCurvesDef_52 T.ideal T.mult T.boundary i convexMeasureDef_912
  have h_step_hyp_18768 : ∀ y ∈ IsIdealAbsIdealIffPred2 ((schemesCurvesDef_102 hinv T i).ideal
        (schemesCurvesDef_102 hinv T i).length) T.mult,
      SchemesCurvesNs122.SchemesCurvesNs462
        ((schemesCurvesDef_102 hinv T i).boundary (schemesCurvesDef_102 hinv T i).length)
        ((schemesCurvesDef_102 hinv T i).ideal (schemesCurvesDef_102 hinv T i).length) y :=
    (schemes_curves_prop_lem_594 h_step_hyp_854 hinv T hT i).prop_fld_2180
  rw [schemes_curves_eq_lem_742]
  intro x hx
  rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2166, coreArithmeticDef_2274] at hx
  rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2166, SchemesCurvesDataNs.schemes_curves_eq_lem_314, coreArithmeticDef_2274, supp_coeff_le_of_mvpoly_poly_lem_80]
  refine schemes_curves_eq_of_ideal_scheme_lem_458 _ _ _ T.mult ?_ x hx
  exact h_step_hyp_18768

theorem schemes_curves_lt_lem_142 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    (hinv : IdealSchemeStruct56.{u}) :
    ∀ T : SchemesCurvesNs932.{u}, SchemesCurvesNs122.SchemesCurvesNs50 T →
      ∀ i < (schemesCurvesDef_546 hinv T).length,
        SchemesCurvesNs542 ((schemesCurvesDef_546 hinv T).IsAbsEqPred4 i)
          (SchemesCurvesNs590.schemesCurvesDef_454 (schemesCurvesDef_546 hinv T) i)
          ((schemesCurvesDef_546 hinv T).ideal i) T.mult
          (SchemesCurvesNs590.IsSuppIffPred (schemesCurvesDef_546 hinv T) i)
          ((schemesCurvesDef_546 hinv T).center i) := by
  intro T hT i hi
  exact SchemesCurvesNs542.val_fld_2724
    (supp_lt_lem h_step_hyp_854 hinv T hT i hi)

private theorem schemes_curves_prop_lem_1032 {n n' : ℕ} {a : SchemesCurvesNs122.SchemesCurvesNs38 n} {b : SchemesCurvesNs122.SchemesCurvesNs38 n'}
    (h : SchemesCurvesNs122.SchemesCurvesNs38.ArtinGaloisFramesNs a b) : SchemesCurvesNs122.SchemesCurvesNs38.Le a b := by
  unfold SchemesCurvesNs122.SchemesCurvesNs38.Le
  exact Or.inl h

private theorem schemes_curves_eq_of_ideal_scheme_lem_18 {A : Scheme.{u}} (h : A = A)
    (D : A.IdealSheafData) : D.comap (eqToHom h) = D := by
  rw [eqToHom_refl]
  simp

private theorem schemes_curves_eq_of_ideal_scheme_lem_596 {A : Scheme.{u}} (h : A = A)
    (E : List A.IdealSheafData) :
    List.map (fun D => D.comap (eqToHom h)) E = E := by
  induction E with
  | nil => rfl
  | cons _ _ _ => simp

private theorem schemes_curves_eq_of_ideal_scheme_lem_870 {A B A' B' : Scheme.{u}} (h : A = B) (h' : A' = B')
    (m : ℕ) (J : B.IdealSheafData) (E : List B.IdealSheafData)
    (J' : B'.IdealSheafData) (E' : List B'.IdealSheafData)
    (hle : SchemesCurvesNs122.SchemesCurvesNs38.Le (SchemesCurvesNs122.sum_eq_lem_20 J m E) (SchemesCurvesNs122.sum_eq_lem_20 J' m E')) :
    SchemesCurvesNs122.SchemesCurvesNs38.Le
      (SchemesCurvesNs122.sum_eq_lem_20 (J.comap (eqToHom h)) m (List.map (fun D => D.comap (eqToHom h)) E))
      (SchemesCurvesNs122.sum_eq_lem_20 (J'.comap (eqToHom h')) m
        (List.map (fun D => D.comap (eqToHom h')) E')) := by
  subst h
  subst h'
  rw [schemes_curves_eq_of_ideal_scheme_lem_596 rfl E, schemes_curves_eq_of_ideal_scheme_lem_596 rfl E',
    schemes_curves_eq_of_ideal_scheme_lem_18 rfl J, schemes_curves_eq_of_ideal_scheme_lem_18 rfl J']
  exact hle

theorem schemes_curves_lt_lem_60 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    (hinv : IdealSchemeStruct56.{u}) :
    ∀ T : SchemesCurvesNs932.{u}, SchemesCurvesNs122.SchemesCurvesNs50 T →
      ∀ t : ℕ, t + 1 < (schemesCurvesDef_546 hinv T).length →
        (SchemesCurvesNs122.sum_eq_lem_20 ((schemesCurvesDef_546 hinv T).ideal t) T.mult
            ((schemesCurvesDef_546 hinv T).boundary t)).Le
          (SchemesCurvesNs122.sum_eq_lem_20 ((schemesCurvesDef_546 hinv T).ideal (t + 1)) T.mult
            ((schemesCurvesDef_546 hinv T).boundary (t + 1))) := by
  intro T hT t ht
  rw [schemes_curves_eq_lem_1488 hinv T] at ht
  have core_arithmetic_eq_lem_1284 : t + 1 < idealDef_200 hinv T.schemesCurvesDef_52 T.ideal T.mult T.boundary := ht
  have matrix_linear_exists_lem_1318 : t < idealDef_200 hinv T.schemesCurvesDef_52 T.ideal T.mult T.boundary :=
    Nat.lt_of_succ_lt core_arithmetic_eq_lem_1284
  have core_arithmetic_exists_lem_630 : SchemesCurvesDataNs.IsIdealSuppExistsPred (schemesCurvesDef_102 hinv T t) :=
    schemes_curves_prop_of_ideal_lem_186 hinv T.schemesCurvesDef_52 T.ideal T.mult T.boundary t matrix_linear_exists_lem_1318
  have h_step_hyp_28920 : schemesCurvesDef_102 hinv T (t + 1) =
      SchemesCurvesDataNs.schemesCurvesDef_224 hinv (schemesCurvesDef_102 hinv T t) :=
    SchemesCurvesDataNs.schemes_curves_eq_lem_3658 hinv
      (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) t
  have hTop : schemesCurvesDef_166 T (schemesCurvesDef_102 hinv T (t + 1)) =
      schemesCurvesDef_284 (schemesCurvesDef_166 T (schemesCurvesDef_102 hinv T t)) := by
    rw [h_step_hyp_28920]
    exact schemes_curves_eq_lem_496 hinv T (schemesCurvesDef_102 hinv T t) core_arithmetic_exists_lem_630
  have hloc := schemes_curves_prop_lem_594 h_step_hyp_854 hinv T hT t
  have artin_galois_exists_of_submodule_matrix_lem := schemes_curves_ne_zero_lem_174 hinv T t matrix_linear_exists_lem_1318
  have h_eq_hyp_8824 := schemes_curves_ne_zero_lem_174 hinv T (t + 1) core_arithmetic_eq_lem_1284
  have h_mem_hyp_1630 := schemes_curves_eq_zero_lem_54 h_step_hyp_854 hloc artin_galois_exists_of_submodule_matrix_lem
  rw [← hTop] at h_mem_hyp_1630
  have hlt : SchemesCurvesNs122.SchemesCurvesNs38.ArtinGaloisFramesNs
      (SchemesCurvesNs122.sum_eq_lem_20 (schemesCurvesDef_166 T (schemesCurvesDef_102 hinv T t)).ideal T.mult
        (schemesCurvesDef_166 T (schemesCurvesDef_102 hinv T t)).boundary)
      (SchemesCurvesNs122.sum_eq_lem_20 (schemesCurvesDef_166 T (schemesCurvesDef_102 hinv T (t + 1))).ideal T.mult
        (schemesCurvesDef_166 T (schemesCurvesDef_102 hinv T (t + 1))).boundary) := by
    rcases h_mem_hyp_1630 with h | h
    · exact absurd h h_eq_hyp_8824
    · exact h
  have hle := schemes_curves_prop_lem_1032 hlt
  rw [schemes_curves_eq_lem_742,
    SchemesCurvesDataNs.schemes_curves_eq_lem_2166, SchemesCurvesDataNs.schemes_curves_eq_lem_2166,
    SchemesCurvesDataNs.schemes_curves_eq_lem_314, SchemesCurvesDataNs.schemes_curves_eq_lem_314,
    schemes_curves_eq_of_ideal_lem_452 hinv T.schemesCurvesDef_52 T.ideal T.mult T.boundary t (Nat.le_of_lt matrix_linear_exists_lem_1318),
    schemes_curves_eq_of_ideal_lem_452 hinv T.schemesCurvesDef_52 T.ideal T.mult T.boundary (t + 1) (Nat.le_of_lt core_arithmetic_eq_lem_1284),
    schemes_curves_eq_of_ideal_lem_430 hinv T.schemesCurvesDef_52 T.ideal T.mult T.boundary t (Nat.le_of_lt matrix_linear_exists_lem_1318),
    schemes_curves_eq_of_ideal_lem_430 hinv T.schemesCurvesDef_52 T.ideal T.mult T.boundary (t + 1) (Nat.le_of_lt core_arithmetic_eq_lem_1284)]
  exact schemes_curves_eq_of_ideal_scheme_lem_870 _ _ T.mult _ _ _ _ hle

structure SuppStruct18 (F : SchemesCurvesNs54.{u}) : Prop where
  val_fld_5172 :
    ∀ T : SchemesCurvesNs932.{u}, SchemesCurvesNs122.SchemesCurvesNs50 T →
      ∀ i < (F T).length,
        ↑((F T).center i).support ⊆ SchemesCurvesNs590.IsSuppIffPred (F T) i
  cert :
    ∀ T : SchemesCurvesNs932.{u}, SchemesCurvesNs122.SchemesCurvesNs50 T →
      ∀ i < (F T).length,
        SchemesCurvesNs542 ((F T).IsAbsEqPred4 i) (SchemesCurvesNs590.schemesCurvesDef_454 (F T) i) ((F T).ideal i) T.mult
          (SchemesCurvesNs590.IsSuppIffPred (F T) i) ((F T).center i)
  center_eq :
    ∀ T : SchemesCurvesNs932.{u}, SchemesCurvesNs122.SchemesCurvesNs50 T →
      ∀ i < (F T).length,
        (F T).center i = idealSchemeIdealDef_12 ((F T).ideal i) T.mult ((F T).boundary i)
  val_fld_2388 :
    ∀ T : SchemesCurvesNs932.{u}, SchemesCurvesNs122.SchemesCurvesNs50 T →
      ∀ i < (F T).length, IsIdealAbsIdealExistsPred12 ((F T).ideal i) T.mult ((F T).boundary i) ≠ 0
  matrix_linear_le_lem_318 :
    ∀ T : SchemesCurvesNs932.{u}, SchemesCurvesNs122.SchemesCurvesNs50 T →
      ∀ t : ℕ, t + 1 < (F T).length →
        (SchemesCurvesNs122.sum_eq_lem_20 ((F T).ideal t) T.mult ((F T).boundary t)).Le
          (SchemesCurvesNs122.sum_eq_lem_20 ((F T).ideal (t + 1)) T.mult ((F T).boundary (t + 1)))
  val_fld_5886 :
    ∀ T : SchemesCurvesNs932.{u}, SchemesCurvesNs122.SchemesCurvesNs50 T →
      ∀ i ≤ (F T).length,
        ∀ x ∈ IsIdealAbsIdealIffPred2 ((F T).ideal i) T.mult,
          SchemesCurvesNs122.SchemesCurvesNs462 ((F T).boundary i) ((F T).ideal i) x
  center_nonempty :
    ∀ T : SchemesCurvesNs932.{u}, SchemesCurvesNs122.SchemesCurvesNs50 T →
      ∀ i < (F T).length, (((F T).center i).support : Set ↥((F T).IsAbsEqPred4 i)).Nonempty
  schemes_curves_prop_of_ideal_scheme_lem_80 :
    ∀ T : SchemesCurvesNs932.{u}, SchemesCurvesNs122.SchemesCurvesNs50 T →
      SchemesCurvesNs590.IsSchemesCurvesIffPred30 (F T)
  val_fld_4784 :
    ∀ T : SchemesCurvesNs932.{u}, SchemesCurvesNs122.SchemesCurvesNs50 T →
      IsIdealAbsIdealIffPred2 T.ideal T.mult = ∅ → (F T).length = 0

theorem schemes_curves_prop_lem_934 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    (hinv : IdealSchemeStruct56.{u}) : SuppStruct18 (schemesCurvesDef_546 hinv) :=
  { val_fld_5172 :=
      supp_lt_lem h_step_hyp_854 hinv
    cert := schemes_curves_lt_lem_142 h_step_hyp_854 hinv
    center_eq := schemes_curves_lt_lem_106 h_step_hyp_854 hinv
    val_fld_2388 := schemes_curves_ne_zero_lem_22 h_step_hyp_854 hinv
    matrix_linear_le_lem_318 := schemes_curves_lt_lem_60 h_step_hyp_854 hinv
    val_fld_5886 := schemes_curves_le_lem_138 h_step_hyp_854 hinv
    center_nonempty := supp_lt_lem_2 h_step_hyp_854 hinv
    schemes_curves_prop_of_ideal_scheme_lem_80 := schemes_curves_prop_lem_894 h_step_hyp_854 hinv
    val_fld_4784 := schemes_curves_eq_zero_lem_92 hinv }

end SchemesCurvesNs936

end
