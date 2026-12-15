import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart18
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart3
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.CoreArithmetic.SchemesCurvesNs936SchemesCurvesNs706
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs470
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs656
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SuppStruct10
import Reductions.SchemesCurves.SchemesCurvesNs936SplittingIdealIdeal52
import Reductions.SchemesCurves.SchemesCurvesNs936InvariantsSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936TransportIdealEqScheme
import Reductions.SchemesCurves.SchemesCurvesNs936RoundSchemesCurves464
import Reductions.SchemesCurves.SchemesCurvesNs936TailSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeEq
import Reductions.SchemesCurves.SchemesCurvesNs936Ideal20
import Reductions.SchemesCurves.SchemesCurvesNs936CombinatoricsIdealIdeal14
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme92
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransportPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs462
import Reductions.SchemesCurves.SchemesCurvesNs936ProdEqIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs178
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppScheme
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart27
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart85
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

theorem schemes_curves_eq_of_ideal_scheme_lem_988 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : SchemesCurvesDataNs p I m E) (i : ℕ) :
    s.schemesCurvesDef_138.toSchemesCurvesNs174.schemesCurvesDef_52 i = s.proj i :=
  (s.schemes_curves_eq_lem_3462 i).symm

theorem schemes_curves_prop_of_ideal_scheme_lem_154 (F : SchemesCurvesNs54.{u})
    {k₁ k₂ : Type u} [Field k₁] [Field k₂] {B Q : Scheme.{u}}
    (pB : B ⟶ Spec (CommRingCat.of k₁)) (MatrixLinearNs1146 : B.IdealSheafData) (coreArithmeticDef_2210 : ℕ)
    (EB : List B.IdealSheafData) (q : Q ⟶ B)
    (h_step_hyp_16624 h_step_hyp_58736 : Q ⟶ Spec (CommRingCat.of k₂)) (h_step_hyp_45832 h_ideal_hyp_158 : Q.IdealSheafData) (mono_fld_4 h_step_hyp_4730 : ℕ)
    (h_step_hyp_21718 h_ideal_hyp_80 : List Q.IdealSheafData)
    (hp : h_step_hyp_16624 = h_step_hyp_58736) (hI : h_step_hyp_45832 = h_ideal_hyp_158) (hm : mono_fld_4 = h_step_hyp_4730) (hE : h_step_hyp_21718 = h_ideal_hyp_80)
    (h : SchemesCurvesNs566 q (F (SchemesCurvesNs932.mk k₂ Q h_step_hyp_16624 h_step_hyp_45832 mono_fld_4 h_step_hyp_21718)).toSchemesCurvesNs174
        (F (SchemesCurvesNs932.mk k₁ B pB MatrixLinearNs1146 coreArithmeticDef_2210 EB)).toSchemesCurvesNs174) :
    SchemesCurvesNs566 q (F (SchemesCurvesNs932.mk k₂ Q h_step_hyp_58736 h_ideal_hyp_158 h_step_hyp_4730 h_ideal_hyp_80)).toSchemesCurvesNs174
      (F (SchemesCurvesNs932.mk k₁ B pB MatrixLinearNs1146 coreArithmeticDef_2210 EB)).toSchemesCurvesNs174 := by
  subst hp
  subst hI
  subst hm
  subst hE
  exact h

theorem schemes_curves_prop_of_ideal_scheme_lem_160 {k : Type u} [Field k] {X : Scheme.{u}}
    (p₁ p₂ : X ⟶ Spec (CommRingCat.of k)) (I₁ I₂ : X.IdealSheafData) (m₁ m₂ : ℕ)
    (E₁ E₂ : List X.IdealSheafData)
    (hp : p₁ = p₂) (hI : I₁ = I₂) (hm : m₁ = m₂) (hE : E₁ = E₂)
    (h : SchemesCurvesNs122.SchemesCurvesNs50 (SchemesCurvesNs932.mk k X p₁ I₁ m₁ E₁)) :
    SchemesCurvesNs122.SchemesCurvesNs50 (SchemesCurvesNs932.mk k X p₂ I₂ m₂ E₂) := by
  subst hp
  subst hI
  subst hm
  subst hE
  exact h

theorem SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_300 {X : Scheme.{u}} (s : SchemesCurvesNs174 X) :
    (SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28.length = s.length := by
  rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652]
  rfl

private theorem schemes_curves_eq_of_scheme_lem_1176 {X : Scheme.{u}} (s : SchemesCurvesNs174 X) (j : ℕ) :
    (SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28.IsAbsEqPred4 j = s.IsAbsEqPred4 j :=
  (SchemesCurvesNs430.schemes_curves_eq_lem_2034 _ j).trans (SchemesCurvesNs430.schemes_curves_eq_lem_1352 s j)

private theorem schemes_curves_le_of_scheme_lem_108 {X : Scheme.{u}} (s : SchemesCurvesNs174 X) {j : ℕ}
    (hj : j ≤ (SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28.length) : j ≤ s.length := by
  rw [SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_300] at hj
  exact hj

private theorem schemes_curves_le_of_scheme_lem_100 {X : Scheme.{u}} (s : SchemesCurvesNs174 X) {j : ℕ}
    (hj : j ≤ s.length) : j ≤ (SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28.length := by
  rw [SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_300]
  exact hj

theorem SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_924 {X : Scheme.{u}} (t : SchemesCurvesNs174 X) (j : ℕ) :
    (SchemesCurvesNs430.schemesCurvesDef_538 t).schemesCurvesDef_28.schemesCurvesDef_52 j = t.schemesCurvesDef_52 j :=
  (SchemesCurvesNs430.abs_eq_lem_860 (SchemesCurvesNs430.schemesCurvesDef_538 t) j).trans (SchemesCurvesNs430.abs_eq_lem_490 t j)

namespace SchemesCurvesNs654

variable {X X' : Scheme.{u}} {φ : X' ⟶ X} {s' : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X}

private def schemesCurvesDef_250 (c : SchemesCurvesNs654 φ s' s) (j : ℕ)
    (hj : j ≤ (SchemesCurvesNs430.schemesCurvesDef_538 s').schemesCurvesDef_28.length) :
    (SchemesCurvesNs430.schemesCurvesDef_538 s').schemesCurvesDef_28.IsAbsEqPred4 j ⟶ (SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28.IsAbsEqPred4 (c.idx j) :=
  eqToHom (schemes_curves_eq_of_scheme_lem_1176 s' j) ≫ c.map j (schemes_curves_le_of_scheme_lem_108 s' hj) ≫
    eqToHom (schemes_curves_eq_of_scheme_lem_1176 s (c.idx j)).symm

private theorem schemes_curves_eq_lem_4068 (c : SchemesCurvesNs654 φ s' s) :
    c.idx (SchemesCurvesNs430.schemesCurvesDef_538 s').schemesCurvesDef_28.length = (SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28.length := by
  rw [SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_300 s', SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_300 s]
  exact c.val_fld_276

private theorem schemes_curves_lt_lem_52 (c : SchemesCurvesNs654 φ s' s) :
    ∀ j : ℕ, j < (SchemesCurvesNs430.schemesCurvesDef_538 s').schemesCurvesDef_28.length →
      c.idx j < (SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28.length := by
  intro j hj
  rw [SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_300] at hj
  rw [SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_300]
  exact c.prop_fld_948 j hj

private theorem schemes_curves_lt_lem_70 (c : SchemesCurvesNs654 φ s' s) :
    ∀ j : ℕ, j < (SchemesCurvesNs430.schemesCurvesDef_538 s').schemesCurvesDef_28.length → c.idx j < c.idx (j + 1) := by
  intro j hj
  rw [SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_300] at hj
  exact c.prop_fld_1242 j hj

private theorem schemes_curves_eq_lem_2092 (c : SchemesCurvesNs654 φ s' s) (j : ℕ)
    (hj : j ≤ (SchemesCurvesNs430.schemesCurvesDef_538 s').schemesCurvesDef_28.length) :
    schemesCurvesDef_250 c j hj = c.map j (schemes_curves_le_of_scheme_lem_108 s' hj) := by
  show 𝟙 (s'.IsAbsEqPred4 j) ≫ c.map j (schemes_curves_le_of_scheme_lem_108 s' hj) ≫ 𝟙 (s.IsAbsEqPred4 (c.idx j))
      = c.map j (schemes_curves_le_of_scheme_lem_108 s' hj)
  exact (Category.id_comp _).trans (Category.comp_id _)

private theorem schemes_curves_prop_of_scheme_lem_48 {A B C D : Scheme.{u}} {f f' : A ⟶ B} {g g' : A ⟶ C}
    {h h' : B ⟶ D} {k k' : C ⟶ D} (hf : f = f') (hg : g = g') (hh : h = h') (hk : k = k')
    (H : IsPullback f g h k) : IsPullback f' g' h' k' := by
  subst hf
  subst hg
  subst hh
  subst hk
  exact H

private theorem schemes_curves_le_lem_302 (c : SchemesCurvesNs654 φ s' s) :
    ∀ (j : ℕ) (hj : j ≤ (SchemesCurvesNs430.schemesCurvesDef_538 s').schemesCurvesDef_28.length),
      IsPullback (schemesCurvesDef_250 c j hj) ((SchemesCurvesNs430.schemesCurvesDef_538 s').schemesCurvesDef_28.schemesCurvesDef_52 j)
        ((SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28.schemesCurvesDef_52 (c.idx j)) φ := by
  intro j hj
  exact schemes_curves_prop_of_scheme_lem_48 (schemes_curves_eq_lem_2092 c j hj).symm
    (SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_924 s' j).symm
    (SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_924 s (c.idx j)).symm rfl
    (c.isPullback j (schemes_curves_le_of_scheme_lem_108 s' hj))

private theorem schemes_curves_eq_of_scheme_lem_870 {W : Scheme.{u}} (t : SchemesCurvesNs174 W) {i i' : ℕ}
    (h : i ≤ i') : (SchemesCurvesNs430.schemesCurvesDef_538 t).ideal_prime_eq_zero_lem h = t.ideal_prime_eq_zero_lem h := by
  induction h with
  | refl =>
      have e1 : (SchemesCurvesNs430.schemesCurvesDef_538 t).ideal_prime_eq_zero_lem (le_refl i) = 𝟙 ((SchemesCurvesNs430.schemesCurvesDef_538 t).obj i) := by
        rw [SchemesCurvesNs430.schemes_curves_eq_lem_886]
      have e2 : t.ideal_prime_eq_zero_lem (le_refl i) = 𝟙 (t.IsAbsEqPred4 i) := by
        rw [SchemesCurvesNs174.schemes_curves_eq_lem_3418]
      exact e1.trans e2.symm
  | @step m hm ih =>
      have mvpoly_poly_coeff_eq_lem_106 : (SchemesCurvesNs430.schemesCurvesDef_538 t).ideal_prime_eq_zero_lem (Nat.le_succ m) = t.schemesCurvesDef_78 m :=
        (SchemesCurvesNs430.schemes_curves_eq_lem_3496 (SchemesCurvesNs430.schemesCurvesDef_538 t) m).trans (SchemesCurvesNs430.schemes_curves_eq_lem_2070 t m)
      have h1 : (SchemesCurvesNs430.schemesCurvesDef_538 t).ideal_prime_eq_zero_lem (Nat.le_trans hm (Nat.le_succ m))
          = (SchemesCurvesNs430.schemesCurvesDef_538 t).ideal_prime_eq_zero_lem (Nat.le_succ m) ≫ (SchemesCurvesNs430.schemesCurvesDef_538 t).ideal_prime_eq_zero_lem hm :=
        (SchemesCurvesNs430.schemes_curves_eq_lem_38 (SchemesCurvesNs430.schemesCurvesDef_538 t) hm (Nat.le_succ m)).symm
      have h_step_hyp_34306 : (SchemesCurvesNs430.schemesCurvesDef_538 t).ideal_prime_eq_zero_lem (Nat.le_succ m) ≫ (SchemesCurvesNs430.schemesCurvesDef_538 t).ideal_prime_eq_zero_lem hm
          = t.schemesCurvesDef_78 m ≫ (SchemesCurvesNs430.schemesCurvesDef_538 t).ideal_prime_eq_zero_lem hm :=
        congrArg (fun f : t.IsAbsEqPred4 (m + 1) ⟶ t.IsAbsEqPred4 m => f ≫ (SchemesCurvesNs430.schemesCurvesDef_538 t).ideal_prime_eq_zero_lem hm) mvpoly_poly_coeff_eq_lem_106
      have h2b : t.schemesCurvesDef_78 m ≫ (SchemesCurvesNs430.schemesCurvesDef_538 t).ideal_prime_eq_zero_lem hm
          = t.schemesCurvesDef_78 m ≫ t.ideal_prime_eq_zero_lem hm :=
        congrArg (fun g : t.IsAbsEqPred4 m ⟶ t.IsAbsEqPred4 i => t.schemesCurvesDef_78 m ≫ g) ih
      have h3 : t.schemesCurvesDef_78 m ≫ t.ideal_prime_eq_zero_lem hm = t.ideal_prime_eq_zero_lem (Nat.le_trans hm (Nat.le_succ m)) := by
        rw [SchemesCurvesNs174.schemes_curves_eq_lem_2434]
        exact SchemesCurvesNs174.schemes_curves_eq_lem_2442 t hm (Nat.le_succ m)
      exact h1.trans (h_step_hyp_34306.trans (h2b.trans h3))

private theorem schemes_curves_eq_of_scheme_lem_50 {W : Scheme.{u}} (t : SchemesCurvesNs174 W) {i i' : ℕ}
    (h : i ≤ i') : (SchemesCurvesNs430.schemesCurvesDef_538 t).schemesCurvesDef_28.ideal_prime_eq_zero_lem h = t.ideal_prime_eq_zero_lem h :=
  (SchemesCurvesNs430.schemes_curves_eq_lem_3978 (SchemesCurvesNs430.schemesCurvesDef_538 t) h).trans (schemes_curves_eq_of_scheme_lem_870 t h)

private theorem schemes_curves_eq_of_scheme_lem_376 {W : Scheme.{u}} (t : SchemesCurvesNs174 W) (i : ℕ) :
    (SchemesCurvesNs430.schemesCurvesDef_538 t).schemesCurvesDef_28.schemesCurvesDef_78 i = t.schemesCurvesDef_78 i :=
  (SchemesCurvesNs174.schemes_curves_eq_lem_2434 ((SchemesCurvesNs430.schemesCurvesDef_538 t).schemesCurvesDef_28) i).trans
    ((schemes_curves_eq_of_scheme_lem_50 t (Nat.le_succ i)).trans
      (SchemesCurvesNs174.schemes_curves_eq_lem_2434 t i).symm)

private theorem schemes_curves_lt_lem_124 (c : SchemesCurvesNs654 φ s' s) :
    ∀ (j : ℕ) (hj : j < (SchemesCurvesNs430.schemesCurvesDef_538 s').schemesCurvesDef_28.length),
      (SchemesCurvesNs430.schemesCurvesDef_538 s').schemesCurvesDef_28.schemesCurvesDef_78 j ≫ schemesCurvesDef_250 c j (le_of_lt hj) =
        schemesCurvesDef_250 c (j + 1) hj ≫
          (SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28.ideal_prime_eq_zero_lem (le_of_lt (schemes_curves_lt_lem_70 c j hj)) := by
  intro j hj
  have hlt : j < s'.length := by
    have h := hj
    rw [SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_300] at h
    exact h
  rw [schemes_curves_eq_lem_2092 c j (le_of_lt hj), schemes_curves_eq_lem_2092 c (j + 1) hj,
    schemes_curves_eq_of_scheme_lem_376, schemes_curves_eq_of_scheme_lem_50]
  exact c.step j hlt

private theorem schemes_curves_eq_of_scheme_lem_42 {A B : Scheme.{u}} (hA : A = A) (hB : B = B)
    (f : A ⟶ B) : eqToHom hA ≫ f ≫ eqToHom hB = f := by
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem schemes_curves_lt_lem_62 (c : SchemesCurvesNs654 φ s' s) :
    ∀ (j : ℕ) (hj : j < (SchemesCurvesNs430.schemesCurvesDef_538 s').schemesCurvesDef_28.length),
      (SchemesCurvesNs430.schemesCurvesDef_538 s').schemesCurvesDef_28.center j =
        ((SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28.center (c.idx j)).comap (schemesCurvesDef_250 c j (le_of_lt hj)) := by
  intro j hj
  have hj' : j < s'.length := lt_of_lt_of_le hj (le_of_eq (SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_300 s'))
  have mvpoly_poly_coeff_eq_lem_106 : schemesCurvesDef_250 c j (le_of_lt hj) = c.map j (le_of_lt hj') :=
    schemes_curves_eq_of_scheme_lem_42 (schemes_curves_eq_of_scheme_lem_1176 s' j) (schemes_curves_eq_of_scheme_lem_1176 s (c.idx j)).symm
      (c.map j (schemes_curves_le_of_scheme_lem_108 s' (le_of_lt hj)))
  rw [mvpoly_poly_coeff_eq_lem_106]
  exact c.prop_fld_154 j hj'

private theorem schemes_curves_ne_lem_34 (c : SchemesCurvesNs654 φ s' s) :
    ∀ j : ℕ, j < (SchemesCurvesNs430.schemesCurvesDef_538 s').schemesCurvesDef_28.length →
      (SchemesCurvesNs430.schemesCurvesDef_538 s').schemesCurvesDef_28.center j ≠ ⊤ := by
  intro j hj
  have hj' : j < s'.length := lt_of_lt_of_le hj (le_of_eq (SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_300 s'))
  exact c.schemes_curves_ne_of_scheme_lem_2 j hj'

private theorem schemes_curves_ne_of_supp_lem_4 (c : SchemesCurvesNs654 φ s' s) :
    ∀ i : ℕ, i < (SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28.length →
      (∀ j : ℕ, j < (SchemesCurvesNs430.schemesCurvesDef_538 s').schemesCurvesDef_28.length → c.idx j ≠ i) →
      ∀ z : ↥((SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28.IsAbsEqPred4 i),
        z ∈ ((SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28.center i).support →
        ∀ x' : ↥X', φ.base x' ≠ ((SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28.schemesCurvesDef_52 i).base z := by
  intro i hi h_step_hyp_49642 z hz x'
  have hi' : i < s.length := by
    rw [SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_300] at hi
    exact hi
  have h_step_hyp_13084 : ∀ j : ℕ, j < s'.length → c.idx j ≠ i := by
    intro j hj
    refine h_step_hyp_49642 j ?_
    rw [SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_300]
    exact hj
  have h := c.omitted i hi' h_step_hyp_13084 z hz x'
  rw [SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_924 s i]
  exact h

def toData2 (c : SchemesCurvesNs654 φ s' s) :
    SchemesCurvesNs654 φ (SchemesCurvesNs430.schemesCurvesDef_538 s').schemesCurvesDef_28 (SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28 where
  idx := c.idx
  map := schemesCurvesDef_250 c
  val_fld_276 := schemes_curves_eq_lem_4068 c
  prop_fld_948 := schemes_curves_lt_lem_52 c
  prop_fld_1242 := schemes_curves_lt_lem_70 c
  isPullback := schemes_curves_le_lem_302 c
  step := schemes_curves_lt_lem_124 c
  prop_fld_154 := schemes_curves_lt_lem_62 c
  schemes_curves_ne_of_scheme_lem_2 := schemes_curves_ne_lem_34 c
  omitted := schemes_curves_ne_of_supp_lem_4 c

private def schemesCurvesDef_428
    (c : SchemesCurvesNs654 φ (SchemesCurvesNs430.schemesCurvesDef_538 s').schemesCurvesDef_28 (SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28)
    (j : ℕ) (hj : j ≤ s'.length) : s'.IsAbsEqPred4 j ⟶ s.IsAbsEqPred4 (c.idx j) :=
  eqToHom (schemes_curves_eq_of_scheme_lem_1176 s' j).symm ≫ c.map j (schemes_curves_le_of_scheme_lem_100 s' hj) ≫
    eqToHom (schemes_curves_eq_of_scheme_lem_1176 s (c.idx j))

private theorem schemes_curves_eq_lem_1994
    (c : SchemesCurvesNs654 φ (SchemesCurvesNs430.schemesCurvesDef_538 s').schemesCurvesDef_28 (SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28) :
    c.idx s'.length = s.length := by
  have h := c.val_fld_276
  rw [SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_300 s', SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_300 s] at h
  exact h

private theorem schemes_curves_lt_lem_10
    (c : SchemesCurvesNs654 φ (SchemesCurvesNs430.schemesCurvesDef_538 s').schemesCurvesDef_28 (SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28) :
    ∀ j : ℕ, j < s'.length → c.idx j < s.length := by
  intro j hj
  have hj' : j < (SchemesCurvesNs430.schemesCurvesDef_538 s').schemesCurvesDef_28.length := by
    rw [SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_300]
    exact hj
  have h := c.prop_fld_948 j hj'
  rw [SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_300] at h
  exact h

private theorem schemes_curves_lt_lem_90
    (c : SchemesCurvesNs654 φ (SchemesCurvesNs430.schemesCurvesDef_538 s').schemesCurvesDef_28 (SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28) :
    ∀ j : ℕ, j < s'.length → c.idx j < c.idx (j + 1) := by
  intro j hj
  refine c.prop_fld_1242 j ?_
  rw [SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_300]
  exact hj

private theorem schemes_curves_eq_lem_3870
    (c : SchemesCurvesNs654 φ (SchemesCurvesNs430.schemesCurvesDef_538 s').schemesCurvesDef_28 (SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28)
    (j : ℕ) (hj : j ≤ s'.length) :
    schemesCurvesDef_428 c j hj = c.map j (schemes_curves_le_of_scheme_lem_100 s' hj) :=
  schemes_curves_eq_of_scheme_lem_42 (schemes_curves_eq_of_scheme_lem_1176 s' j).symm (schemes_curves_eq_of_scheme_lem_1176 s (c.idx j))
    (c.map j (schemes_curves_le_of_scheme_lem_100 s' hj))

private theorem schemes_curves_le_lem_174
    (c : SchemesCurvesNs654 φ (SchemesCurvesNs430.schemesCurvesDef_538 s').schemesCurvesDef_28 (SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28) :
    ∀ (j : ℕ) (hj : j ≤ s'.length),
      IsPullback (schemesCurvesDef_428 c j hj) (s'.schemesCurvesDef_52 j) (s.schemesCurvesDef_52 (c.idx j)) φ := by
  intro j hj
  exact schemes_curves_prop_of_scheme_lem_48 (schemes_curves_eq_lem_3870 c j hj).symm (SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_924 s' j)
    (SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_924 s (c.idx j)) rfl
    (c.isPullback j (schemes_curves_le_of_scheme_lem_100 s' hj))

private theorem schemes_curves_lt_lem_104
    (c : SchemesCurvesNs654 φ (SchemesCurvesNs430.schemesCurvesDef_538 s').schemesCurvesDef_28 (SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28) :
    ∀ (j : ℕ) (hj : j < s'.length),
      s'.schemesCurvesDef_78 j ≫ schemesCurvesDef_428 c j (le_of_lt hj) =
        schemesCurvesDef_428 c (j + 1) hj ≫ s.ideal_prime_eq_zero_lem (le_of_lt (schemes_curves_lt_lem_90 c j hj)) := by
  intro j hj
  have hj' : j < (SchemesCurvesNs430.schemesCurvesDef_538 s').schemesCurvesDef_28.length := by
    rw [SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_300]
    exact hj
  have key := c.step j hj'
  rw [schemes_curves_eq_of_scheme_lem_376, schemes_curves_eq_of_scheme_lem_50] at key
  rw [schemes_curves_eq_lem_3870 c j (le_of_lt hj), schemes_curves_eq_lem_3870 c (j + 1) hj]
  exact key

private theorem schemes_curves_lt_lem_86
    (c : SchemesCurvesNs654 φ (SchemesCurvesNs430.schemesCurvesDef_538 s').schemesCurvesDef_28 (SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28) :
    ∀ (j : ℕ) (hj : j < s'.length),
      s'.center j = (s.center (c.idx j)).comap (schemesCurvesDef_428 c j (le_of_lt hj)) := by
  intro j hj
  have hj' : j < (SchemesCurvesNs430.schemesCurvesDef_538 s').schemesCurvesDef_28.length := by
    rw [SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_300]
    exact hj
  have mvpoly_poly_coeff_eq_lem_106 : schemesCurvesDef_428 c j (le_of_lt hj) = c.map j (le_of_lt hj') :=
    schemes_curves_eq_of_scheme_lem_42 (schemes_curves_eq_of_scheme_lem_1176 s' j).symm (schemes_curves_eq_of_scheme_lem_1176 s (c.idx j))
      (c.map j (schemes_curves_le_of_scheme_lem_100 s' (le_of_lt hj)))
  rw [mvpoly_poly_coeff_eq_lem_106]
  exact c.prop_fld_154 j hj'

private theorem schemes_curves_ne_lem_52
    (c : SchemesCurvesNs654 φ (SchemesCurvesNs430.schemesCurvesDef_538 s').schemesCurvesDef_28 (SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28) :
    ∀ j : ℕ, j < s'.length → s'.center j ≠ ⊤ := by
  intro j hj
  have hj' : j < (SchemesCurvesNs430.schemesCurvesDef_538 s').schemesCurvesDef_28.length := by
    rw [SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_300]
    exact hj
  exact c.schemes_curves_ne_of_scheme_lem_2 j hj'

private theorem schemes_curves_ne_of_supp_lem
    (c : SchemesCurvesNs654 φ (SchemesCurvesNs430.schemesCurvesDef_538 s').schemesCurvesDef_28 (SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28) :
    ∀ i : ℕ, i < s.length → (∀ j : ℕ, j < s'.length → c.idx j ≠ i) →
      ∀ z : ↥(s.IsAbsEqPred4 i), z ∈ (s.center i).support →
        ∀ x' : ↥X', φ.base x' ≠ (s.schemesCurvesDef_52 i).base z := by
  intro i hi h_step_hyp_49642 z hz x'
  have hi' : i < (SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28.length := by
    rw [SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_300]
    exact hi
  have h_step_hyp_13084 : ∀ j : ℕ, j < (SchemesCurvesNs430.schemesCurvesDef_538 s').schemesCurvesDef_28.length → c.idx j ≠ i := by
    intro j hj
    refine h_step_hyp_49642 j ?_
    rw [SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_300] at hj
    exact hj
  have h := c.omitted i hi' h_step_hyp_13084 z hz x'
  rw [SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_924 s i] at h
  exact h

def schemesCurvesDef_140 (c : SchemesCurvesNs654 φ (SchemesCurvesNs430.schemesCurvesDef_538 s').schemesCurvesDef_28 (SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28) :
    SchemesCurvesNs654 φ s' s where
  idx := c.idx
  map := schemesCurvesDef_428 c
  val_fld_276 := schemes_curves_eq_lem_1994 c
  prop_fld_948 := schemes_curves_lt_lem_10 c
  prop_fld_1242 := schemes_curves_lt_lem_90 c
  isPullback := schemes_curves_le_lem_174 c
  step := schemes_curves_lt_lem_104 c
  prop_fld_154 := schemes_curves_lt_lem_86 c
  schemes_curves_ne_of_scheme_lem_2 := schemes_curves_ne_lem_52 c
  omitted := schemes_curves_ne_of_supp_lem c

end SchemesCurvesNs654

end SchemesCurvesNs936

end
