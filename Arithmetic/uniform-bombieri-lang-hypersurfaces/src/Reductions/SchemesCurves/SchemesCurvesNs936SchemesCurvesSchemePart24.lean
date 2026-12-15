import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart3
import Reductions.SchemesCurves.SchemesCurvesNs936DataSchemesCurvesNs506
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIffPrime
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs430

theorem schemes_curves_prop_of_scheme_lem_842 {X : Scheme.{u}} (d d' : SchemesCurvesNs430 X)
    (hlen : d.length = d'.length)
    (e : ∀ i : ℕ, i ≤ d.length → (d.obj i ≅ d'.obj i))
    (witt_subspace_eq_zero_lem_174 : (e 0 (Nat.zero_le _)).hom ≫ d'.isoZero.hom = d.isoZero.hom)
    (mvpoly_poly_coeff_eq_lem_106 : ∀ (i : ℕ) (hi : i < d.length),
      (e (i + 1) hi).hom ≫ d'.map i = d.map i ≫ (e i hi.le).hom)
    (h_exists_hyp_110 : ∀ (i : ℕ) (hi : i < d.length),
      (d'.center i).comap (e i hi.le).hom = d.center i) :
    d.schemesCurvesDef_28.SchemesCurvesNs26 d'.schemesCurvesDef_28 := by
  refine ⟨?_, fun i hi => e i (hi.trans_eq d.schemes_curves_eq_lem_1652), ?_, ?_, ?_⟩
  · rw [d.schemes_curves_eq_lem_1652, d'.schemes_curves_eq_lem_1652]
    exact hlen
  · rw [d'.schemes_curves_eq_lem_2642, d.schemes_curves_eq_lem_2642]
    exact witt_subspace_eq_zero_lem_174
  · intro i hi
    rw [d'.schemes_curves_eq_lem_3706, d.schemes_curves_eq_lem_3706]
    exact mvpoly_poly_coeff_eq_lem_106 i (lt_of_lt_of_eq hi d.schemes_curves_eq_lem_1652)
  · intro i hi
    rw [d'.schemes_curves_eq_lem_1950, d.schemes_curves_eq_lem_1950]
    exact h_exists_hyp_110 i (lt_of_lt_of_eq hi d.schemes_curves_eq_lem_1652)

theorem schemes_curves_prop_of_scheme_lem_860 {X : Scheme.{u}} (s : SchemesCurvesNs174 X) :
    (schemesCurvesDef_538 s).schemesCurvesDef_28.SchemesCurvesNs26 s := by
  refine ⟨(schemes_curves_eq_lem_1652 (schemesCurvesDef_538 s)).trans (schemes_curves_eq_lem_852 s), fun i _ => Iso.refl _, ?_, ?_, ?_⟩
  · have h_step_hyp_21172 : (schemesCurvesDef_538 s).schemesCurvesDef_28.isoZero = s.isoZero :=
      (schemes_curves_eq_lem_2642 (schemesCurvesDef_538 s)).trans (schemes_curves_eq_lem_3472 s)
    have hz : (schemesCurvesDef_538 s).schemesCurvesDef_28.isoZero.hom = s.isoZero.hom :=
      congrArg (fun e : (schemesCurvesDef_538 s).schemesCurvesDef_28.IsAbsEqPred4 0 ≅ X => e.hom) h_step_hyp_21172
    exact (Category.id_comp s.isoZero.hom).trans hz.symm
  · intro i _
    have hb : (schemesCurvesDef_538 s).schemesCurvesDef_28.schemesCurvesDef_78 i = s.schemesCurvesDef_78 i :=
      (schemes_curves_eq_lem_3706 (schemesCurvesDef_538 s) i).trans (schemes_curves_eq_lem_2070 s i)
    exact (Category.id_comp (s.schemesCurvesDef_78 i)).trans
      ((Category.comp_id ((schemesCurvesDef_538 s).schemesCurvesDef_28.schemesCurvesDef_78 i)).trans hb).symm
  · intro i _
    have hc : (schemesCurvesDef_538 s).schemesCurvesDef_28.center i = s.center i :=
      (schemes_curves_eq_lem_1950 (schemesCurvesDef_538 s) i).trans (schemes_curves_eq_lem_3862 s i)
    rw [hc]
    show (s.center i).comap (𝟙 (s.IsAbsEqPred4 i)) = s.center i
    simp

@[reducible]
def empty (X : Scheme.{u}) : SchemesCurvesNs430 X := schemeDef_30 X

@[simp]
theorem scheme_eq_zero_lem (X : Scheme.{u}) : (empty X).length = 0 :=
  scheme_eq_zero_lem_2 X

@[simp]
theorem scheme_eq_lem_138 (X : Scheme.{u}) (i : ℕ) : (empty X).obj i = X :=
  scheme_eq_lem_226 X i

@[simp]
theorem scheme_eq_lem_326 (X : Scheme.{u}) : (empty X).isoZero = Iso.refl X :=
  schemes_curves_eq_of_scheme_lem_162 X

theorem schemes_curves_eq_of_scheme_lem_540 {X : Scheme.{u}} (s : SchemesCurvesNs430 X)
    (t : SchemesCurvesNs430 (s.obj s.length)) {j : ℕ} (h : j = s.length) :
    (s.schemesCurvesDef_40 t).obj j = s.obj s.length := by
  subst h
  exact schemes_curves_lt_lem_2 s t le_rfl

theorem schemes_curves_eq_of_scheme_lem_740 {X : Scheme.{u}} (s : SchemesCurvesNs430 X)
    (t : SchemesCurvesNs430 (s.obj s.length)) {i j : ℕ} (hi : 0 < i) (h : j = s.length + i) :
    (s.schemesCurvesDef_40 t).obj j = t.obj i := by
  have h2 : j - s.length = i := by omega
  rw [schemes_curves_eq_lem_602 s t (by omega), h2]

def schemeDef_94 {X : Scheme.{u}} (s : SchemesCurvesNs430 X) (t : SchemesCurvesNs430 (s.obj s.length))
    (i j : ℕ) (h : j = s.length + i) : (s.schemesCurvesDef_40 t).obj j ≅ t.obj i :=
  if hi : 0 < i then eqToIso (schemes_curves_eq_of_scheme_lem_740 s t hi h)
  else
    eqToIso (schemes_curves_eq_of_scheme_lem_540 s t (by omega)) ≪≫ t.isoZero.symm ≪≫
      eqToIso (congrArg (fun n => t.obj n) (show (0 : ℕ) = i by omega))

theorem schemes_curves_eq_of_scheme_lem_932 {X : Scheme.{u}} (s : SchemesCurvesNs430 X)
    (t : SchemesCurvesNs430 (s.obj s.length)) :
    (s.schemeDef_94 t 0 s.length (Nat.add_zero s.length).symm).hom ≫ t.isoZero.hom =
      eqToHom (schemes_curves_eq_of_scheme_lem_540 s t rfl) := by
  unfold schemeDef_94
  rw [dif_neg (Nat.lt_irrefl 0)]
  simp

private theorem schemes_curves_eq_of_scheme_lem_234 {X : Scheme.{u}} (s : SchemesCurvesNs430 X)
    (t : SchemesCurvesNs430 (s.obj s.length)) (i j : ℕ) (hi : 0 < i) (h : j = s.length + i) :
    (s.schemeDef_94 t i j h).hom = eqToHom (schemes_curves_eq_of_scheme_lem_740 s t hi h) := by
  unfold schemeDef_94
  rw [dif_pos hi, eqToIso.hom]

private theorem schemes_curves_eq_of_scheme_lem_798 {X : Scheme.{u}} (s : SchemesCurvesNs430 X)
    (t : SchemesCurvesNs430 (s.obj s.length)) (i j : ℕ) (h : j + 1 = s.length + (i + 1)) :
    (s.schemeDef_94 t (i + 1) (j + 1) h).hom =
      eqToHom (schemes_curves_eq_of_scheme_lem_740 s t (Nat.succ_pos i) h) :=
  schemes_curves_eq_of_scheme_lem_234 s t (i + 1) (j + 1) (Nat.succ_pos i) h

private theorem schemes_curves_eq_of_scheme_lem_134 {X : Scheme.{u}} (s : SchemesCurvesNs430 X)
    (t : SchemesCurvesNs430 (s.obj s.length)) (j : ℕ) (h : j = s.length + 0) :
    (s.schemeDef_94 t 0 j h).hom =
      eqToHom (schemes_curves_eq_of_scheme_lem_540 s t (show j = s.length by omega)) ≫ t.isoZero.inv := by
  unfold schemeDef_94
  rw [dif_neg (Nat.lt_irrefl 0)]
  simp

private theorem schemes_curves_eq_of_scheme_lem_40 {Y : Scheme.{u}} (d : SchemesCurvesNs430 Y) {a b : ℕ}
    (hab : a = b) :
    d.map a = eqToHom (congrArg d.obj (congrArg (fun n => n + 1) hab)) ≫ d.map b ≫
      eqToHom (congrArg d.obj hab.symm) := by
  subst hab
  simp

theorem schemes_curves_eq_of_scheme_lem_996 {X : Scheme.{u}} (s : SchemesCurvesNs430 X)
    (t : SchemesCurvesNs430 (s.obj s.length)) (i j : ℕ) (h : j = s.length + i) :
    (s.schemesCurvesDef_40 t).map j ≫ (s.schemeDef_94 t i j h).hom =
      (s.schemeDef_94 t (i + 1) (j + 1) (by omega)).hom ≫ t.map i := by
  by_cases hi : 0 < i
  · have hgt : s.length < j := by omega
    rw [schemes_curves_eq_of_scheme_lem_234 s                  t i j hi h,
      schemes_curves_eq_of_scheme_lem_798 s t i                j (by omega),
      schemes_curves_eq_lem_3992 s t hgt,
      schemes_curves_eq_of_scheme_lem_40 t (show j -          s.length = i by omega)]
    simp
  · have matrix_linear_eq_zero_lem_1390 : i = 0 := by omega
    subst matrix_linear_eq_zero_lem_1390
    have hj : j = s.length :=   by omega
    subst hj
    rw [schemes_curves_eq_of_scheme_lem_134                 s t s.length h,
      schemes_curves_eq_of_scheme_lem_798                   s t 0 s.length (by omega),
      schemes_curves_eq_lem_378 s                 t]
    simp

private theorem schemes_curves_eq_of_scheme_lem_630 {Z Y : Scheme.{u}} (t : SchemesCurvesNs430 Z)
    {a b : ℕ} (e : a = b) (h1 : Y = t.obj a) (h2 : Y = t.obj b) :
    (t.center a).comap (eqToHom h1) = (t.center b).comap (eqToIso h2).hom := by
  subst e
  rfl

private theorem schemes_curves_eq_of_ideal_scheme_lem_780 {A B C : Scheme.{u}} (e : A = B)
    (f : B ⟶ C) (I : C.IdealSheafData) (e' : A = B) :
    (I.comap f).comap (eqToHom e') = I.comap (eqToHom e ≫ f) := by
  subst e
  simp

theorem schemes_curves_eq_of_scheme_lem_684 {X : Scheme.{u}} (s : SchemesCurvesNs430 X)
    (t : SchemesCurvesNs430 (s.obj s.length)) (i j : ℕ) (h : j = s.length + i) :
    (s.schemesCurvesDef_40 t).center j = (t.center i).comap (s.schemeDef_94 t i j h).hom := by
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi
    obtain rfl : j = s.length := by omega
    have hiso : (s.schemeDef_94 t 0 s.length h).hom =
        eqToHom (schemes_curves_eq_of_scheme_lem_540 s t rfl) ≫ t.isoZero.inv := by
      unfold schemeDef_94
      rw [dif_neg (Nat.lt_irrefl 0)]
      simp
    rw [schemes_curves_eq_lem_2336, hiso]
    exact schemes_curves_eq_of_ideal_scheme_lem_780 _ _ _ _
  · have hj : s.length < j := by omega
    have hiso : s.schemeDef_94 t       i j h = eqToIso (schemes_curves_eq_of_scheme_lem_740 s t hi h) := by
      unfold schemeDef_94
      exact dif_pos hi
    rw [schemes_curves_eq_lem_2042 s t hj, hiso]
    exact schemes_curves_eq_of_scheme_lem_630                 t (show j - s.length = i by omega) _ _

def schemeDef_214 {X' X : Scheme.{u}} (d' : SchemesCurvesNs430 X') (d : SchemesCurvesNs430 X)
    (c : ∀ i : ℕ, i ≤ d'.length → (d'.obj i ⟶ d.obj i)) (i : ℕ)
    (hi : i ≤ d'.schemesCurvesDef_28.length) : d'.schemesCurvesDef_28.IsAbsEqPred4 i ⟶ d.schemesCurvesDef_28.IsAbsEqPred4 i :=
  eqToHom (schemes_curves_eq_lem_2034 d' i) ≫ c i (hi.trans_eq (schemes_curves_eq_lem_1652 d')) ≫
    eqToHom (schemes_curves_eq_lem_2034 d i).symm

private theorem schemes_curves_eq_of_scheme_lem_866 {X' X : Scheme.{u}} {d' : SchemesCurvesNs430 X'} {d : SchemesCurvesNs430 X}
    (hlen : d'.length = d.length) : d'.schemesCurvesDef_28.length = d.schemesCurvesDef_28.length := by
  rw [schemes_curves_eq_lem_1652, schemes_curves_eq_lem_1652]
  exact hlen

private theorem schemes_curves_eq_of_scheme_lem_888 {X' X : Scheme.{u}} {g : X' ⟶ X} {d' : SchemesCurvesNs430 X'}
    {d : SchemesCurvesNs430 X} (c : ∀ i : ℕ, i ≤ d'.length → (d'.obj i ⟶ d.obj i))
    (witt_subspace_eq_zero_lem_174 : c 0 (Nat.zero_le _) ≫ d.isoZero.hom = d'.isoZero.hom ≫ g) :
    schemeDef_214 d' d c 0 (Nat.zero_le _) ≫ d.schemesCurvesDef_28.isoZero.hom = d'.schemesCurvesDef_28.isoZero.hom ≫ g := by
  have hp : schemeDef_214 d' d c 0 (Nat.zero_le _) = c 0 (Nat.zero_le _) :=
    (Category.id_comp (c 0 (Nat.zero_le _) ≫ 𝟙 (d.obj 0))).trans (Category.comp_id _)
  have hz : d.schemesCurvesDef_28.isoZero.hom = d.isoZero.hom :=
    congrArg (fun e : d.schemesCurvesDef_28.IsAbsEqPred4 0 ≅ X => e.hom) (schemes_curves_eq_lem_2642 d)
  have hz' : d'.schemesCurvesDef_28.isoZero.hom = d'.isoZero.hom :=
    congrArg (fun e : d'.schemesCurvesDef_28.IsAbsEqPred4 0 ≅ X' => e.hom) (schemes_curves_eq_lem_2642 d')
  rw [hp, hz, hz']
  exact witt_subspace_eq_zero_lem_174

private theorem schemes_curves_prop_of_scheme_lem_486 {X' X : Scheme.{u}} {d' : SchemesCurvesNs430 X'} {d : SchemesCurvesNs430 X}
    (c : ∀ i : ℕ, i ≤ d'.length → (d'.obj i ⟶ d.obj i))
    (hpb : ∀ (i : ℕ) (hi : i < d'.length),
      IsPullback (c (i + 1) hi) (d'.map i) (d.map i) (c i hi.le))
    (i : ℕ) (hi : i < d'.schemesCurvesDef_28.length) :
    IsPullback (schemeDef_214 d' d c (i + 1) hi) (d'.schemesCurvesDef_28.schemesCurvesDef_78 i) (d.schemesCurvesDef_28.schemesCurvesDef_78 i)
      (schemeDef_214 d' d c i hi.le) := by
  have hi' : i < d'.length := hi.trans_eq (schemes_curves_eq_lem_1652 d')
  have h1 : schemeDef_214 d' d c (i + 1) hi = c (i + 1) hi' := by
    show 𝟙 (d'.obj (i + 1)) ≫ c (i + 1) hi' ≫ 𝟙 (d.obj (i + 1)) = c (i + 1) hi'
    rw [Category.id_comp, Category.comp_id]
  have h2 : schemeDef_214 d' d c i hi.le = c i hi'.le := by
    show 𝟙 (d'.obj i) ≫ c i hi'.le ≫ 𝟙 (d.obj i) = c i hi'.le
    rw [Category.id_comp, Category.comp_id]
  rw [h1, h2, schemes_curves_eq_lem_3706, schemes_curves_eq_lem_3706]
  exact hpb i hi'

private theorem schemes_curves_eq_of_ideal_scheme_lem_426 {A A' B B' : Scheme.{u}} (e1 : A = A') (e2 : B = B')
    (f : A' ⟶ B') (I : B.IdealSheafData) (I' : B'.IdealSheafData)
    (J : A.IdealSheafData) (J' : A'.IdealSheafData)
    (hI : HEq I I') (matrix_eq_zero_lem_168 : HEq J J') (h : J' = I'.comap f) :
    J = I.comap (eqToHom e1 ≫ f ≫ eqToHom e2.symm) := by
  subst e1
  subst e2
  have hI2 : I = I' := eq_of_heq hI
  have hJ2 : J = J' := eq_of_heq matrix_eq_zero_lem_168
  rw [hI2, hJ2, h]
  simp

private theorem schemes_curves_eq_of_scheme_lem_434 {X' X : Scheme.{u}} {d' : SchemesCurvesNs430 X'} {d : SchemesCurvesNs430 X}
    (c : ∀ i : ℕ, i ≤ d'.length → (d'.obj i ⟶ d.obj i))
    (hc : ∀ (i : ℕ) (hi : i < d'.length), d'.center i = (d.center i).comap (c i hi.le))
    (i : ℕ) (hi : i < d'.schemesCurvesDef_28.length) :
    d'.schemesCurvesDef_28.center i = (d.schemesCurvesDef_28.center i).comap (schemeDef_214 d' d c i hi.le) := by
  have h1 : i < d'.length := lt_of_lt_of_eq hi (schemes_curves_eq_lem_1652 d')
  have key := schemes_curves_eq_of_ideal_scheme_lem_426 (schemes_curves_eq_lem_2034 d' i) (schemes_curves_eq_lem_2034 d i) (c i h1.le)
    (d.schemesCurvesDef_28.center i) (d.center i) (d'.schemesCurvesDef_28.center i) (d'.center i)
    (heq_of_eq (schemes_curves_eq_lem_1950 d i)) (heq_of_eq (schemes_curves_eq_lem_1950 d' i)) (hc i h1)
  exact key

def schemeDef_22 {X' X : Scheme.{u}} (g : X' ⟶ X) (d' : SchemesCurvesNs430 X')
    (d : SchemesCurvesNs430 X) (hlen : d'.length = d.length)
    (c : ∀ i : ℕ, i ≤ d'.length → (d'.obj i ⟶ d.obj i))
    (witt_subspace_eq_zero_lem_174 : c 0 (Nat.zero_le _) ≫ d.isoZero.hom = d'.isoZero.hom ≫ g)
    (hpb : ∀ (i : ℕ) (hi : i < d'.length),
      IsPullback (c (i + 1) hi) (d'.map i) (d.map i) (c i hi.le))
    (hc : ∀ (i : ℕ) (hi : i < d'.length), d'.center i = (d.center i).comap (c i hi.le)) :
    SchemesCurvesNs506 g d'.schemesCurvesDef_28 d.schemesCurvesDef_28 where
  comp := schemeDef_214 d' d c
  comp_zero := schemes_curves_eq_of_scheme_lem_888 c witt_subspace_eq_zero_lem_174
  pullback := schemes_curves_prop_of_scheme_lem_486 c hpb
  length_eq := schemes_curves_eq_of_scheme_lem_866 hlen
  center_eq := schemes_curves_eq_of_scheme_lem_434 c hc

end SchemesCurvesNs430

namespace SchemesCurvesNs506

def schemesCurvesDef_12 {X' X : Scheme.{u}} {g : X' ⟶ X} {t : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X}
    (D : SchemesCurvesNs506 g t s) : t.IsAbsEqPred4 t.length ⟶ s.IsAbsEqPred4 s.length :=
  D.comp t.length le_rfl ≫ eqToHom (congrArg (fun n => s.IsAbsEqPred4 n) D.length_eq)

theorem schemes_curves_eq_of_scheme_lem_1116 {X' X : Scheme.{u}} {g : X' ⟶ X} {t : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X}
    (D : SchemesCurvesNs506 g t s) :
    D.schemesCurvesDef_12 = D.comp t.length le_rfl ≫ eqToHom (congrArg (fun n => s.IsAbsEqPred4 n) D.length_eq) :=
  rfl

end SchemesCurvesNs506

namespace SchemesCurvesNs430

def schemeDef_200 {X' X : Scheme.{u}} (g : X' ⟶ X) (s : SchemesCurvesNs430 X)
    (t : SchemesCurvesNs430 (s.obj s.length)) (s' : SchemesCurvesNs430 X')
    (t' : SchemesCurvesNs430 (s'.obj s'.length))
    (D : SchemesCurvesNs506 g s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (D' : SchemesCurvesNs506 D.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28)
    (i : ℕ) (hi : i ≤ (s'.schemesCurvesDef_40 t').length) :
    (s'.schemesCurvesDef_40 t').obj i ⟶ (s.schemesCurvesDef_40 t).obj i :=
  have hlen : s'.length = s.length :=
    (schemes_curves_eq_lem_1652 s').symm.trans (D.length_eq.trans (schemes_curves_eq_lem_1652 s))
  have norm_le_lem_352 : i ≤ s'.length + t'.length := hi
  if h : i ≤ s'.length then
    eqToHom (schemes_curves_lt_lem_2 s' t' h) ≫ eqToHom (schemes_curves_eq_lem_2034 s' i).symm ≫
      D.comp i (h.trans_eq (schemes_curves_eq_lem_1652 s').symm) ≫ eqToHom (schemes_curves_eq_lem_2034 s i) ≫
        eqToHom (schemes_curves_lt_lem_2 s t (show i ≤ s.length by omega)).symm
  else
    (s'.schemeDef_94 t' (i - s'.length) i (by omega)).hom ≫
      eqToHom (schemes_curves_eq_lem_2034 t' (i - s'.length)).symm ≫
        D'.comp (i - s'.length)
            ((show i - s'.length ≤ t'.length by omega).trans_eq (schemes_curves_eq_lem_1652 t').symm) ≫
          eqToHom (schemes_curves_eq_lem_2034 t (i - s'.length)) ≫
            (s.schemeDef_94 t (i - s'.length) i (by omega)).inv

theorem schemes_curves_eq_of_scheme_lem_548 {X' X : Scheme.{u}} (g : X' ⟶ X) (s : SchemesCurvesNs430 X)
    (t : SchemesCurvesNs430 (s.obj s.length)) (s' : SchemesCurvesNs430 X')
    (t' : SchemesCurvesNs430 (s'.obj s'.length))
    (D : SchemesCurvesNs506 g s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (D' : SchemesCurvesNs506 D.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28) :
    (s'.schemesCurvesDef_40 t').length = (s.schemesCurvesDef_40 t).length := by
  have h1 : s'.length = s.length :=
    (schemes_curves_eq_lem_1652 s').symm.trans (D.length_eq.trans (schemes_curves_eq_lem_1652 s))
  have h2 : t'.length = t.length :=
    (schemes_curves_eq_lem_1652 t').symm.trans (D'.length_eq.trans (schemes_curves_eq_lem_1652 t))
  show s'.length + t'.length = s.length + t.length
  omega

private theorem schemes_curves_eq_of_scheme_lem_908 {P Q Q' R R' S X' X : Scheme.{u}}
    (a₁ : P = Q) (a₂ : Q = Q') (a₃ : R' = R) (a₄ : R = S) (a₅ : S = R)
    (u : Q' ⟶ R') (h_step_hyp_54486 : R ⟶ X) (h_step_hyp_38370 : R' ⟶ X) (h_step_hyp_10672 : Q ⟶ X') (h_step_hyp_19134 : Q' ⟶ X')
    (g : X' ⟶ X) (h1 : HEq h_step_hyp_38370 h_step_hyp_54486) (h2 : HEq h_step_hyp_19134 h_step_hyp_10672)
    (key : u ≫ h_step_hyp_38370 = h_step_hyp_19134 ≫ g) :
    (eqToHom a₁ ≫ eqToHom a₂ ≫ u ≫ eqToHom a₃ ≫ eqToHom a₄) ≫ eqToHom a₅ ≫ h_step_hyp_54486 =
      (eqToHom a₁ ≫ h_step_hyp_10672) ≫ g := by
  subst a₄
  subst a₃
  subst a₂
  subst a₁
  have e1 : h_step_hyp_38370 = h_step_hyp_54486 := eq_of_heq h1
  have e2 : h_step_hyp_19134 = h_step_hyp_10672 := eq_of_heq h2
  subst e1
  subst e2
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact key

private theorem schemes_curves_eq_of_scheme_lem_278 {X' X : Scheme.{u}} (g : X' ⟶ X) (s : SchemesCurvesNs430 X)
    (t : SchemesCurvesNs430 (s.obj s.length)) (s' : SchemesCurvesNs430 X')
    (t' : SchemesCurvesNs430 (s'.obj s'.length))
    (D : SchemesCurvesNs506 g s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (D' : SchemesCurvesNs506 D.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28) :
    schemeDef_200 g s t s' t' D D' 0 (Nat.zero_le _) ≫ (s.schemesCurvesDef_40 t).isoZero.hom =
      (s'.schemesCurvesDef_40 t').isoZero.hom ≫ g := by
  rw [schemes_curves_eq_lem_1212 s t, schemes_curves_eq_lem_1212 s' t']
  refine schemes_curves_eq_of_scheme_lem_908 (schemes_curves_lt_lem_2 s' t' (Nat.zero_le _))
    (schemes_curves_eq_lem_2034 s' 0).symm (schemes_curves_eq_lem_2034 s 0) (schemes_curves_lt_lem_2 s t (Nat.zero_le _)).symm
    (schemes_curves_lt_lem_122 s t) (D.comp 0 (Nat.zero_le _)) s.isoZero.hom s.schemesCurvesDef_28.isoZero.hom
    s'.isoZero.hom s'.schemesCurvesDef_28.isoZero.hom g ?_ ?_ D.comp_zero
  · exact heq_of_eq (congrArg (fun e : s.schemesCurvesDef_28.IsAbsEqPred4 0 ≅ X => e.hom) (schemes_curves_eq_lem_2642 s))
  · exact heq_of_eq (congrArg (fun e : s'.schemesCurvesDef_28.IsAbsEqPred4 0 ≅ X' => e.hom) (schemes_curves_eq_lem_2642 s'))

private theorem schemes_curves_prop_of_scheme_lem_720 {ArtinGaloisNs1868 MatrixLinearNs2294 abelianHeightsDef_204 IsArtinGaloisEqPred2082 PolynomialRingsNs1260 artinGaloisDef_1172 IsMvpolyPolyLePred38 MvpolyPolyStruct30 : Scheme.{u}}
    {fst : ArtinGaloisNs1868 ⟶ MatrixLinearNs2294} {snd : ArtinGaloisNs1868 ⟶ abelianHeightsDef_204} {f : MatrixLinearNs2294 ⟶ IsArtinGaloisEqPred2082} {gg : abelianHeightsDef_204 ⟶ IsArtinGaloisEqPred2082}
    (h : IsPullback fst snd f gg)
    (coreArithmeticDef_660 : ArtinGaloisNs1868 ≅ PolynomialRingsNs1260) (eA : MatrixLinearNs2294 ≅ artinGaloisDef_1172) (eB : abelianHeightsDef_204 ≅ IsMvpolyPolyLePred38) (polynomialRingsDef_244 : IsArtinGaloisEqPred2082 ≅ MvpolyPolyStruct30)
    {h_step_hyp_51272 : PolynomialRingsNs1260 ⟶ artinGaloisDef_1172} {h_step_hyp_38558 : PolynomialRingsNs1260 ⟶ IsMvpolyPolyLePred38} {f' : artinGaloisDef_1172 ⟶ MvpolyPolyStruct30} {h_step_hyp_19418 : IsMvpolyPolyLePred38 ⟶ MvpolyPolyStruct30}
    (h1 : h_step_hyp_51272 = coreArithmeticDef_660.inv ≫ fst ≫ eA.hom) (h2 : h_step_hyp_38558 = coreArithmeticDef_660.inv ≫ snd ≫ eB.hom)
    (h3 : f' = eA.inv ≫ f ≫ polynomialRingsDef_244.hom) (h4 : h_step_hyp_19418 = eB.inv ≫ gg ≫ polynomialRingsDef_244.hom) :
    IsPullback h_step_hyp_51272 h_step_hyp_38558 f' h_step_hyp_19418 := by
  subst h1
  subst h2
  subst h3
  subst h4
  refine h.of_iso coreArithmeticDef_660 eA eB polynomialRingsDef_244 ?_ ?_ ?_ ?_ <;> simp

private theorem schemes_curves_prop_of_scheme_lem_778 {ArtinGaloisNs1868 MatrixLinearNs2294 abelianHeightsDef_204 IsArtinGaloisEqPred2082 PolynomialRingsNs1260 artinGaloisDef_1172 IsMvpolyPolyLePred38 MvpolyPolyStruct30 : Scheme.{u}}
    {fst : ArtinGaloisNs1868 ⟶ MatrixLinearNs2294} {snd : ArtinGaloisNs1868 ⟶ abelianHeightsDef_204} {f : MatrixLinearNs2294 ⟶ IsArtinGaloisEqPred2082} {gg : abelianHeightsDef_204 ⟶ IsArtinGaloisEqPred2082}
    (h : IsPullback fst snd f gg)
    (tensor_liouville_eq_lem : PolynomialRingsNs1260 = ArtinGaloisNs1868) (ex : MatrixLinearNs2294 = artinGaloisDef_1172) (mvpolyPolyMvpolyDef_202 : abelianHeightsDef_204 = IsMvpolyPolyLePred38) (complexAnalyticDef_58 : IsArtinGaloisEqPred2082 = MvpolyPolyStruct30)
    {h_step_hyp_51272 : PolynomialRingsNs1260 ⟶ artinGaloisDef_1172} {h_step_hyp_38558 : PolynomialRingsNs1260 ⟶ IsMvpolyPolyLePred38} {f' : artinGaloisDef_1172 ⟶ MvpolyPolyStruct30} {h_step_hyp_19418 : IsMvpolyPolyLePred38 ⟶ MvpolyPolyStruct30}
    (h1 : h_step_hyp_51272 = eqToHom tensor_liouville_eq_lem ≫ fst ≫ eqToHom ex)
    (h2 : h_step_hyp_38558 = eqToHom tensor_liouville_eq_lem ≫ snd ≫ eqToHom mvpolyPolyMvpolyDef_202)
    (h3 : f' = eqToHom ex.symm ≫ f ≫ eqToHom complexAnalyticDef_58)
    (h4 : h_step_hyp_19418 = eqToHom mvpolyPolyMvpolyDef_202.symm ≫ gg ≫ eqToHom complexAnalyticDef_58) :
    IsPullback h_step_hyp_51272 h_step_hyp_38558 f' h_step_hyp_19418 := by
  subst tensor_liouville_eq_lem
  subst ex
  subst mvpolyPolyMvpolyDef_202
  subst complexAnalyticDef_58
  subst h1
  subst h2
  subst h3
  subst h4
  simpa using h

private theorem schemes_curves_prop_of_scheme_lem_792 {ArtinGaloisNs1868 MatrixLinearNs2294 abelianHeightsDef_204 IsArtinGaloisEqPred2082 PolynomialRingsNs1260 artinGaloisDef_1172 IsMvpolyPolyLePred38 MvpolyPolyStruct30 : Scheme.{u}}
    {fst : ArtinGaloisNs1868 ⟶ MatrixLinearNs2294} {snd : ArtinGaloisNs1868 ⟶ abelianHeightsDef_204} {f : MatrixLinearNs2294 ⟶ IsArtinGaloisEqPred2082} {gg : abelianHeightsDef_204 ⟶ IsArtinGaloisEqPred2082}
    (h : IsPullback fst snd f gg)
    (tensor_liouville_eq_lem : PolynomialRingsNs1260 = ArtinGaloisNs1868) (ex : MatrixLinearNs2294 = artinGaloisDef_1172) (mvpolyPolyMvpolyDef_202 : abelianHeightsDef_204 ≅ IsMvpolyPolyLePred38) (complexAnalyticDef_58 : IsArtinGaloisEqPred2082 ≅ MvpolyPolyStruct30)
    {h_step_hyp_51272 : PolynomialRingsNs1260 ⟶ artinGaloisDef_1172} {h_step_hyp_38558 : PolynomialRingsNs1260 ⟶ IsMvpolyPolyLePred38} {f' : artinGaloisDef_1172 ⟶ MvpolyPolyStruct30} {h_step_hyp_19418 : IsMvpolyPolyLePred38 ⟶ MvpolyPolyStruct30}
    (h1 : h_step_hyp_51272 = eqToHom tensor_liouville_eq_lem ≫ fst ≫ eqToHom ex)
    (h2 : h_step_hyp_38558 = eqToHom tensor_liouville_eq_lem ≫ snd ≫ mvpolyPolyMvpolyDef_202.hom)
    (h3 : f' = eqToHom ex.symm ≫ f ≫ complexAnalyticDef_58.hom)
    (h4 : h_step_hyp_19418 = mvpolyPolyMvpolyDef_202.inv ≫ gg ≫ complexAnalyticDef_58.hom) :
    IsPullback h_step_hyp_51272 h_step_hyp_38558 f' h_step_hyp_19418 := by
  subst tensor_liouville_eq_lem
  subst ex
  subst h1
  subst h2
  subst h3
  subst h4
  refine schemes_curves_prop_of_scheme_lem_720 h (Iso.refl _) (Iso.refl _) mvpolyPolyMvpolyDef_202 complexAnalyticDef_58 ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · simp

private theorem schemes_curves_eq_of_scheme_lem_366 {A B ArtinGaloisNs1956 h_step_hyp_8098 ArtinGaloisNs2232 h_step_hyp_19812 C complexAnalyticDef_62 : Scheme.{u}} (f : ArtinGaloisNs1956 ⟶ ArtinGaloisNs2232)
    (a1 : A = B) (a2 : B = h_step_hyp_8098) (e1 : h_step_hyp_8098 = ArtinGaloisNs1956) (e2 : ArtinGaloisNs2232 = h_step_hyp_19812) (mvpoly_poly_eq_lem_1986 : h_step_hyp_19812 = C) (polynomial_rings_eq_lem_4406 : C = complexAnalyticDef_62)
    (c1 : A = ArtinGaloisNs1956) (c2 : ArtinGaloisNs2232 = complexAnalyticDef_62) :
    eqToHom a1 ≫ eqToHom a2 ≫ (eqToHom e1 ≫ f ≫ eqToHom e2) ≫ eqToHom mvpoly_poly_eq_lem_1986 ≫ eqToHom polynomial_rings_eq_lem_4406
      = eqToHom c1 ≫ f ≫ eqToHom c2 := by
  subst a1
  subst a2
  subst e1
  subst e2
  subst mvpoly_poly_eq_lem_1986
  subst polynomial_rings_eq_lem_4406
  simp

private theorem schemes_curves_eq_of_scheme_lem_510 {P Q ArtinGaloisNs1956 ArtinGaloisNs2232 S1 CoreArithmeticNs2740 : Scheme.{u}}
    (tm : ArtinGaloisNs1956 ⟶ ArtinGaloisNs2232) (matrix_linear_mem_lem_1776 : S1 ≅ ArtinGaloisNs1956) (matrix_linear_ne_zero_lem_38 : CoreArithmeticNs2740 ≅ ArtinGaloisNs2232) (u : S1 ⟶ CoreArithmeticNs2740)
    (hz : u ≫ matrix_linear_ne_zero_lem_38.hom = matrix_linear_mem_lem_1776.hom ≫ tm)
    (c1 : ArtinGaloisNs1956 = P) (c2 : ArtinGaloisNs2232 = Q) (lhs : P ⟶ Q)
    (hl : lhs = eqToHom c1.symm ≫ tm ≫ eqToHom c2) :
    lhs = (matrix_linear_mem_lem_1776 ≪≫ eqToIso c1).inv ≫ u ≫ (matrix_linear_ne_zero_lem_38 ≪≫ eqToIso c2).hom := by
  subst c1
  subst c2
  subst hl
  simp only [Iso.trans_inv, Iso.trans_hom, eqToIso.inv, eqToIso.hom, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  rw [hz]
  simp

private theorem schemes_curves_prop_of_scheme_lem_222 {Y' Y : Scheme.{u}} {gg : Y' ⟶ Y} {d' : SchemesCurvesNs430 Y'}
    {d : SchemesCurvesNs430 Y} (E : SchemesCurvesNs506 gg d'.schemesCurvesDef_28 d.schemesCurvesDef_28) (i : ℕ)
    (hi : i < d'.schemesCurvesDef_28.length) (h1 : i + 1 ≤ d'.schemesCurvesDef_28.length) (h2 : i ≤ d'.schemesCurvesDef_28.length) :
    IsPullback ((E.comp (i + 1) h1 : d'.obj (i + 1) ⟶ d.obj (i + 1))) (d'.map i) (d.map i)
      ((E.comp i h2 : d'.obj i ⟶ d.obj i)) := by
  rw [← schemes_curves_eq_lem_3706 d' i, ← schemes_curves_eq_lem_3706 d i]
  exact E.pullback i hi

private theorem schemes_curves_prop_of_scheme_lem_616 {Y' Y : Scheme.{u}} {gg : Y' ⟶ Y} {d' : SchemesCurvesNs430 Y'}
    {d : SchemesCurvesNs430 Y} (E : SchemesCurvesNs506 gg d'.schemesCurvesDef_28 d.schemesCurvesDef_28)
    (hi : 0 < d'.schemesCurvesDef_28.length) (h1 : 1 ≤ d'.schemesCurvesDef_28.length) (h2 : 0 ≤ d'.schemesCurvesDef_28.length) :
    IsPullback ((E.comp 1 h1 : d'.obj 1 ⟶ d.obj 1)) (d'.map 0) (d.map 0)
      ((E.comp 0 h2 : d'.obj 0 ⟶ d.obj 0)) :=
  schemes_curves_prop_of_scheme_lem_222 E 0 hi h1 h2

private theorem schemes_curves_eq_of_scheme_lem_792 {Y : Scheme.{u}} (d : SchemesCurvesNs430 Y) {a b : ℕ} (hab : a = b)
    {A B : Scheme.{u}} (e1 : A = d.obj (a + 1)) (e2 : d.obj a = B)
    (f1 : A = d.obj (b + 1)) (f2 : d.obj b = B) :
    eqToHom e1 ≫ d.map a ≫ eqToHom e2 = eqToHom f1 ≫ d.map b ≫ eqToHom f2 := by
  subst hab
  rfl

private theorem schemes_curves_eq_of_scheme_lem_334 {X' X : Scheme.{u}} {g : X' ⟶ X} {u : SchemesCurvesNs174 X'}
    {v : SchemesCurvesNs174 X} (D : SchemesCurvesNs506 g u v) {a b : ℕ} (hab : a = b)
    (ha : a ≤ u.length) (hb : b ≤ u.length)
    {A A2 SchemesCurvesNs650 B : Scheme.{u}} (e1 : A = A2) (e2 : A2 = u.IsAbsEqPred4 a) (matrix_linear_eq_lem_9940 : v.IsAbsEqPred4 a = SchemesCurvesNs650) (matrix_linear_eq_lem_662 : SchemesCurvesNs650 = B)
    (f1 : A = u.IsAbsEqPred4 b) (f2 : v.IsAbsEqPred4 b = B) :
    eqToHom e1 ≫ eqToHom e2 ≫ D.comp a ha ≫ eqToHom matrix_linear_eq_lem_9940 ≫ eqToHom matrix_linear_eq_lem_662
      = eqToHom f1 ≫ D.comp b hb ≫ eqToHom f2 := by
  subst hab
  subst e1
  subst e2
  subst matrix_linear_eq_lem_9940
  subst matrix_linear_eq_lem_662
  simp

private theorem schemes_curves_eq_of_scheme_lem_256 {X : Scheme.{u}} (s : SchemesCurvesNs430 X)
    (t : SchemesCurvesNs430 (s.obj s.length)) (i j : ℕ) (hi : 0 < i) (h : j = s.length + i) :
    (s.schemeDef_94 t i j h).inv = eqToHom (schemes_curves_eq_of_scheme_lem_740 s t hi h).symm := by
  unfold schemeDef_94
  rw [dif_pos hi, eqToIso.inv]

private theorem schemes_curves_eq_of_scheme_lem_1138 {X : Scheme.{u}} (s : SchemesCurvesNs430 X)
    (t : SchemesCurvesNs430 (s.obj s.length)) (j : ℕ) (hj : j = s.length)
    (f1 : (s.schemesCurvesDef_40 t).obj (j + 1) = t.obj 1) (f2 : s.obj s.length = (s.schemesCurvesDef_40 t).obj j) :
    (s.schemesCurvesDef_40 t).map j = eqToHom f1 ≫ t.map 0 ≫ t.isoZero.hom ≫ eqToHom f2 := by
  subst hj
  exact schemes_curves_eq_lem_378 s t

private theorem schemes_curves_eq_of_scheme_lem_1044 {A B C : Scheme.{u}} {u : A ⟶ B} {p p' : B ⟶ C}
    {q q' : A ⟶ C} (h : u ≫ p = q) (hp : p = p') (hq : q = q') : u ≫ p' = q' := by
  subst hp
  subst hq
  exact h

private theorem schemes_curves_eq_of_scheme_lem_492 {X' X : Scheme.{u}} {g : X' ⟶ X} {u : SchemesCurvesNs174 X'}
    {v : SchemesCurvesNs174 X} (D : SchemesCurvesNs506 g u v) (a : ℕ) (ha : a ≤ u.length)
    (h : a = u.length) :
    D.comp a ha = eqToHom (congrArg u.IsAbsEqPred4 h) ≫ D.schemesCurvesDef_12 ≫
      eqToHom (congrArg v.IsAbsEqPred4 (h.trans D.length_eq)).symm := by
  subst h
  rw [SchemesCurvesNs506.schemes_curves_eq_of_scheme_lem_1116]
  simp

private theorem schemes_curves_eq_of_scheme_lem_1010 {X' X : Scheme.{u}} (g : X' ⟶ X) (s : SchemesCurvesNs430 X)
    (t : SchemesCurvesNs430 (s.obj s.length)) (s' : SchemesCurvesNs430 X')
    (t' : SchemesCurvesNs430 (s'.obj s'.length))
    (D : SchemesCurvesNs506 g s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (D' : SchemesCurvesNs506 D.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28)
    (i : ℕ) (hi : i ≤ (s'.schemesCurvesDef_40 t').length) (h : i ≤ s'.length) (h2 : i ≤ s.length)
    (h3 : i ≤ s'.schemesCurvesDef_28.length) :
    schemeDef_200 g s t s' t' D D' i hi =
      eqToHom (schemes_curves_lt_lem_2 s' t' h) ≫ eqToHom (schemes_curves_eq_lem_2034 s' i).symm ≫
        D.comp i h3 ≫ eqToHom (schemes_curves_eq_lem_2034 s i) ≫ eqToHom (schemes_curves_lt_lem_2 s t h2).symm := by
  unfold schemeDef_200
  exact dif_pos h

private theorem schemes_curves_eq_of_scheme_lem_566 {X' X : Scheme.{u}} (g : X' ⟶ X) (s : SchemesCurvesNs430 X)
    (t : SchemesCurvesNs430 (s.obj s.length)) (s' : SchemesCurvesNs430 X')
    (t' : SchemesCurvesNs430 (s'.obj s'.length))
    (D : SchemesCurvesNs506 g s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (D' : SchemesCurvesNs506 D.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28)
    (i a : ℕ) (hi : i ≤ (s'.schemesCurvesDef_40 t').length) (h : ¬ i ≤ s'.length)
    (ha : i - s'.length = a) (polynomial_rings_eq_lem_2220 : i = s'.length + a) (pf2 : a ≤ t'.schemesCurvesDef_28.length)
    (h_step_hyp_58912 : i = s.length + a) :
    schemeDef_200 g s t s' t' D D' i hi =
      (s'.schemeDef_94 t' a i polynomial_rings_eq_lem_2220).hom ≫ eqToHom (schemes_curves_eq_lem_2034 t' a).symm ≫
        D'.comp a pf2 ≫ eqToHom (schemes_curves_eq_lem_2034 t a) ≫ (s.schemeDef_94 t a i h_step_hyp_58912).inv := by
  subst ha
  unfold schemeDef_200
  exact dif_neg h

private theorem schemes_curves_prop_of_scheme_lem_608 {X' X : Scheme.{u}} (g : X' ⟶ X) (s : SchemesCurvesNs430 X)
    (t : SchemesCurvesNs430 (s.obj s.length)) (s' : SchemesCurvesNs430 X')
    (t' : SchemesCurvesNs430 (s'.obj s'.length))
    (D : SchemesCurvesNs506 g s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (D' : SchemesCurvesNs506 D.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28)
    (i : ℕ) (hi : i < (s'.schemesCurvesDef_40 t').length) :
    IsPullback (schemeDef_200 g s t s' t' D D' (i + 1) hi) ((s'.schemesCurvesDef_40 t').map i)
      ((s.schemesCurvesDef_40 t).map i) (schemeDef_200 g s t s' t' D D' i hi.le) := by
  have hlen : s'.length = s.length :=
    (schemes_curves_eq_lem_1652 s').symm.trans (D.length_eq.trans (schemes_curves_eq_lem_1652 s))
  have h_eq_hyp_3682 : t'.length = t.length :=
    (schemes_curves_eq_lem_1652 t').symm.trans (D'.length_eq.trans (schemes_curves_eq_lem_1652 t))
  have polynomial_rings_eq_lem_5442 : s'.schemesCurvesDef_28.length = s'.length := schemes_curves_eq_lem_1652 s'
  have core_arithmetic_prop_lem_1342 : t'.schemesCurvesDef_28.length = t'.length := schemes_curves_eq_lem_1652 t'
  have hlt : i < s'.length + t'.length := hi
  rcases lt_trichotomy i s'.length with hc | hc | hc
  · have hiS : i < s.length := by omega
    have h_le_hyp_2632 : i + 1 ≤ s'.length := hc
    have h_le_hyp_1698 : i + 1 ≤ s.length := by omega
    have h_le_hyp_9718 : i ≤ s'.length := hc.le
    have h_le_hyp_14526 : i ≤ s.length := by omega
    have h_le_hyp_13522 : i + 1 ≤ s'.schemesCurvesDef_28.length := by omega
    have h_le_hyp_5104 : i ≤ s'.schemesCurvesDef_28.length := by omega
    have hlt' : i < s'.schemesCurvesDef_28.length := by omega
    have hpb := schemes_curves_prop_of_scheme_lem_222            D i hlt' h_le_hyp_13522 h_le_hyp_5104
    refine schemes_curves_prop_of_scheme_lem_778                 hpb (schemes_curves_lt_lem_2 s' t' h_le_hyp_2632)
      (schemes_curves_lt_lem_2 s t h_le_hyp_1698).symm   (schemes_curves_lt_lem_2 s' t' h_le_hyp_9718).symm
      (schemes_curves_lt_lem_2 s t h_le_hyp_14526).symm   ?_ ?_ ?_ ?_
    · rw [schemes_curves_eq_of_scheme_lem_1010 g s t s'         t' D D' (i + 1) hi h_le_hyp_2632 h_le_hyp_1698 h_le_hyp_13522]
      exact schemes_curves_eq_of_scheme_lem_334 D (rfl         : i + 1 = i + 1) h_le_hyp_13522 h_le_hyp_13522 _ _ _ _ _ _
    · exact schemes_curves_eq_lem_240 s' t' hc
    · exact schemes_curves_eq_lem_240 s t hiS
    · rw [schemes_curves_eq_of_scheme_lem_1010 g s t s'         t' D D' i hi.le h_le_hyp_9718 h_le_hyp_14526 h_le_hyp_5104]
      exact schemes_curves_eq_of_scheme_lem_334 D (rfl         : i = i) h_le_hyp_5104 h_le_hyp_5104 _ _ _ _ _ _
  · have matrix_linear_exists_lem_1318 : 0 < t'.length := by omega
    have mvpoly_poly_ideal_exists_lem_42 : ¬ (i + 1 ≤ s'.length) := by omega
    have polynomial_rings_lt_lem_106 : i + 1 - s'.length = 1 := by omega
    have matrix_linear_eq_lem_404 : i + 1 = s'.length + 1 := by omega
    have tot_deg_sum_exists_lem : i + 1 = s.length + 1 := by omega
    have h_le_hyp_8 : (1 : ℕ) ≤ t'.schemesCurvesDef_28.length := by omega
    have h_step_hyp_49946 : (0 : ℕ) ≤ t'.schemesCurvesDef_28.length := Nat.zero_le _
    have h_lt_hyp_2176 : (0 : ℕ) < t'.schemesCurvesDef_28.length := by omega
    have h_le_hyp_1946 : i ≤ s'.schemesCurvesDef_28.length := by omega
    have h_le_hyp_12926 : i ≤ s.length := by   omega
    have hpb := schemes_curves_prop_of_scheme_lem_616                 D' h_lt_hyp_2176 h_le_hyp_8 h_step_hyp_49946
    have h_step_hyp_18114 : t.schemesCurvesDef_28.isoZero.hom = t.isoZero.hom :=
      congrArg (fun e : t.schemesCurvesDef_28.IsAbsEqPred4 0 ≅ s.obj s.length => e.hom) (schemes_curves_eq_lem_2642 t)
    have h_step_hyp_18860 : t'.schemesCurvesDef_28.isoZero.hom = t'.isoZero.hom :=
      congrArg (fun e : t'.schemesCurvesDef_28.IsAbsEqPred4 0 ≅ s'.obj s'.length => e.hom) (schemes_curves_eq_lem_2642 t')
    have hz : D'.comp 0 h_step_hyp_49946 ≫ t.isoZero.hom = t'.isoZero.hom ≫ D.schemesCurvesDef_12 :=
      schemes_curves_eq_of_scheme_lem_1044 D'.comp_zero              h_step_hyp_18114 (congrArg (fun x => x ≫ D.schemesCurvesDef_12) h_step_hyp_18860)
    have hcomp : D.comp i h_le_hyp_1946
        = eqToHom (congrArg s'.schemesCurvesDef_28.IsAbsEqPred4 (hc.trans polynomial_rings_eq_lem_5442.symm)) ≫ D.schemesCurvesDef_12 ≫
          eqToHom (congrArg s.schemesCurvesDef_28.IsAbsEqPred4 ((hc.trans polynomial_rings_eq_lem_5442.symm).trans D.length_eq)).symm :=
      schemes_curves_eq_of_scheme_lem_492 D i h_le_hyp_1946               (hc.trans polynomial_rings_eq_lem_5442.symm)
    refine schemes_curves_prop_of_scheme_lem_792                      hpb
      (schemes_curves_eq_of_scheme_lem_740 s' t' Nat.one_pos        matrix_linear_eq_lem_404)
      (schemes_curves_eq_of_scheme_lem_740 s t Nat.one_pos          tot_deg_sum_exists_lem).symm
      (t'.isoZero ≪≫ eqToIso (schemes_curves_eq_of_scheme_lem_540   s' t' hc).symm)
      (t.isoZero ≪≫ eqToIso (schemes_curves_eq_of_scheme_lem_540    s t (hc.trans hlen)).symm) ?_ ?_ ?_ ?_
    · rw [schemes_curves_eq_of_scheme_lem_566 g s t                 s' t' D D' (i + 1) 1 hi mvpoly_poly_ideal_exists_lem_42 polynomial_rings_lt_lem_106 matrix_linear_eq_lem_404 h_le_hyp_8 tot_deg_sum_exists_lem,
        schemes_curves_eq_of_scheme_lem_234 s'                      t' 1 (i + 1) Nat.one_pos matrix_linear_eq_lem_404,
        schemes_curves_eq_of_scheme_lem_256 s                       t 1 (i + 1) Nat.one_pos tot_deg_sum_exists_lem]
      exact schemes_curves_eq_of_scheme_lem_334 D' (rfl             : (1 : ℕ) = 1) h_le_hyp_8 h_le_hyp_8 _ _ _ _ _ _
    · rw [Iso.trans_hom, eqToIso.hom]
      exact schemes_curves_eq_of_scheme_lem_1138 s'                  t' i hc _ _
    · rw [Iso.trans_hom, eqToIso.hom]
      exact schemes_curves_eq_of_scheme_lem_1138 s                   t i (hc.trans hlen) _ _
    · have hl : schemeDef_200 g s t s'        t' D D' i hi.le =
          eqToHom (schemes_curves_eq_of_scheme_lem_540              s' t' hc) ≫ D.schemesCurvesDef_12 ≫
            eqToHom (schemes_curves_eq_of_scheme_lem_540            s t (hc.trans hlen)).symm := by
        rw [schemes_curves_eq_of_scheme_lem_1010 g s t s'            t' D D' i hi.le hc.le h_le_hyp_12926 h_le_hyp_1946, hcomp]
        exact schemes_curves_eq_of_scheme_lem_366 D.schemesCurvesDef_12         _ _ _ _ _ _ _ _
      exact schemes_curves_eq_of_scheme_lem_510 D.schemesCurvesDef_12           t'.isoZero t.isoZero (D'.comp 0 h_step_hyp_49946) hz
        (schemes_curves_eq_of_scheme_lem_540 s' t'                  hc).symm (schemes_curves_eq_of_scheme_lem_540 s t (hc.trans hlen)).symm _ hl
  · obtain ⟨a, rfl⟩ : ∃ a : ℕ, i = s'.length + (a + 1) := ⟨i - s'.length - 1, by omega⟩
    have h_lt_hyp_1384 : s'.length < s'.length + (a + 1) := by omega
    have h_lt_hyp_854 : s.length < s'.length + (a + 1) := by omega
    have coeff_ne_zero_of_val_lem : ¬ (s'.length + (a + 1) ≤ s'.length) := by omega
    have hne1 : ¬ (s'.length + (a + 1) + 1 ≤ s'.length) := by omega
    have hA : s'.length + (a + 1) - s'.length = a + 1 := by omega
    have hA2 : s'.length + (a + 1) + 1 - s'.length = a + 1 + 1 := by omega
    have hB : s'.length + (a + 1) - s.length = a + 1 := by omega
    have h_step_hyp_61818 : s'.length + (a + 1) = s'.length + (a + 1) := rfl
    have h_step_hyp_53018 : s'.length + (a + 1) + 1 = s'.length + (a + 1 + 1) := by omega
    have h_step_hyp_14924 : s'.length + (a + 1) = s.length + (a + 1) := by omega
    have h_step_hyp_53234 : s'.length + (a + 1) + 1 = s.length + (a + 1 + 1) := by omega
    have pfT : a + 1 ≤ t'.schemesCurvesDef_28.length := by omega
    have h_le_hyp_10808 : a + 1 + 1 ≤ t'.schemesCurvesDef_28.length := by omega
    have halt : a + 1 < t'.schemesCurvesDef_28.length := by omega
    have hpb := schemes_curves_prop_of_scheme_lem_222 D' (a + 1) halt h_le_hyp_10808 pfT
    refine schemes_curves_prop_of_scheme_lem_778 hpb
      (schemes_curves_eq_of_scheme_lem_740 s' t' (Nat.succ_pos (a + 1)) h_step_hyp_53018)
      (schemes_curves_eq_of_scheme_lem_740 s t (Nat.succ_pos (a + 1)) h_step_hyp_53234).symm
      (schemes_curves_eq_of_scheme_lem_740 s' t' (Nat.succ_pos a) h_step_hyp_61818).symm
      (schemes_curves_eq_of_scheme_lem_740 s t (Nat.succ_pos a) h_step_hyp_14924).symm ?_ ?_ ?_ ?_
    · rw [schemes_curves_eq_of_scheme_lem_566 g s t s' t' D D' (s'.length + (a + 1) + 1) (a + 1 + 1) hi hne1
          hA2 h_step_hyp_53018 h_le_hyp_10808 h_step_hyp_53234,
        schemes_curves_eq_of_scheme_lem_234 s' t' (a + 1 + 1) (s'.length + (a + 1) + 1)
          (Nat.succ_pos (a + 1)) h_step_hyp_53018,
        schemes_curves_eq_of_scheme_lem_256 s t (a + 1 + 1) (s'.length + (a + 1) + 1)
          (Nat.succ_pos (a + 1)) h_step_hyp_53234]
      exact schemes_curves_eq_of_scheme_lem_334 D' (rfl : a + 1 + 1 = a + 1 + 1) h_le_hyp_10808 h_le_hyp_10808 _ _ _ _ _ _
    · rw [schemes_curves_eq_lem_3992 s' t' h_lt_hyp_1384]
      exact schemes_curves_eq_of_scheme_lem_792 t' hA _ _ _ _
    · rw [schemes_curves_eq_lem_3992 s t h_lt_hyp_854]
      exact schemes_curves_eq_of_scheme_lem_792 t hB _ _ _ _
    · rw [schemes_curves_eq_of_scheme_lem_566 g s t s' t' D D' (s'.length + (a + 1)) (a + 1) hi.le coeff_ne_zero_of_val_lem hA h_step_hyp_61818
          pfT h_step_hyp_14924,
        schemes_curves_eq_of_scheme_lem_234 s' t' (a + 1) (s'.length + (a + 1)) (Nat.succ_pos a) h_step_hyp_61818,
        schemes_curves_eq_of_scheme_lem_256 s t (a + 1) (s'.length + (a + 1)) (Nat.succ_pos a) h_step_hyp_14924]
      exact schemes_curves_eq_of_scheme_lem_334 D' (rfl : a + 1 = a + 1) pfT pfT _ _ _ _ _ _

private theorem schemes_curves_eq_of_scheme_lem_42 {A A₁ A₂ B₂ B₁ B : Scheme.{u}}
    (a1 : A = A₁) (a2 : A₁ = A₂) (mvpoly_poly_eq_lem_1986 : B₂ = B₁) (polynomial_rings_eq_lem_4406 : B₁ = B)
    (a : A = A₂) (b : B₂ = B) (c : A₂ ⟶ B₂) :
    eqToHom a1 ≫ eqToHom a2 ≫ c ≫ eqToHom mvpoly_poly_eq_lem_1986 ≫ eqToHom polynomial_rings_eq_lem_4406 =
      eqToHom a ≫ c ≫ eqToHom b := by
  subst a1
  subst a2
  subst mvpoly_poly_eq_lem_1986
  subst polynomial_rings_eq_lem_4406
  simp

private theorem schemes_curves_eq_of_scheme_lem_844 {A A₁ A₂ B₂ B₃ B₁ B : Scheme.{u}}
    (a1 : A = A₁) (a2 : A₁ = A₂) (mvpoly_poly_eq_lem_1986 : B₂ = B₁) (polynomial_rings_eq_lem_4406 : B₁ = B)
    (a : A = A₂) (polynomial_rings_eq_lem_3516 : B₂ = B₃) (polynomial_rings_exists_lem_690 : B₃ = B) (c : A₂ ⟶ B₂) :
    eqToHom a1 ≫ eqToHom a2 ≫ c ≫ eqToHom mvpoly_poly_eq_lem_1986 ≫ eqToHom polynomial_rings_eq_lem_4406 =
      eqToHom a ≫ (c ≫ eqToHom polynomial_rings_eq_lem_3516) ≫ eqToHom polynomial_rings_exists_lem_690 := by
  subst a1
  subst a2
  subst mvpoly_poly_eq_lem_1986
  subst polynomial_rings_eq_lem_4406
  subst polynomial_rings_eq_lem_3516
  simp

private theorem schemes_curves_eq_of_ideal_scheme_lem_196 {A A₁ B B₁ : Scheme.{u}} (e1 : A = A₁) (e2 : B = B₁)
    (c : A₁ ⟶ B₁) (f : A ⟶ B) (hf : f = eqToHom e1 ≫ c ≫ eqToHom e2.symm)
    (J : A₁.IdealSheafData) (K : B₁.IdealSheafData) (matrix_eq_zero_lem_168 : J = K.comap c) :
    J.comap (eqToHom e1) = (K.comap (eqToHom e2)).comap f := by
  subst hf
  subst matrix_eq_zero_lem_168
  subst e1
  subst e2
  simp

private theorem schemes_curves_eq_of_ideal_scheme_lem_816 {A A₁ B B₁ : Scheme.{u}} (u : A ⟶ A₁) (β : B ≅ B₁)
    (c : A₁ ⟶ B₁) (J : A₁.IdealSheafData) (K : B₁.IdealSheafData) (matrix_eq_zero_lem_168 : J = K.comap c)
    (p1 : A₁ = A₁) (p2 : B₁ = B₁) :
    J.comap u = (K.comap β.hom).comap (u ≫ eqToHom p1 ≫ c ≫ eqToHom p2 ≫ β.inv) := by
  subst matrix_eq_zero_lem_168
  have hb : u ≫ eqToHom p1 ≫ c ≫ eqToHom p2 ≫ β.inv = u ≫ c ≫ β.inv := by simp
  have hb2 : (u ≫ c ≫ β.inv) ≫ β.hom = u ≫ c := by simp
  rw [hb, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hb2]

private theorem schemes_curves_eq_of_ideal_scheme_lem_88 {P Q A B : Scheme.{u}} (u : P ⟶ Q)
    (α : P ≅ A) (β : Q ≅ B) (G : A ⟶ B)
    (hz : u ≫ β.hom = α.hom ≫ G)
    (J : P.IdealSheafData) (K : Q.IdealSheafData) (matrix_eq_zero_lem_168 : J = K.comap u) :
    J.comap α.inv = (K.comap β.inv).comap G := by
  have h1 : α.inv ≫ u ≫ β.hom = G := by
    rw [hz, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have h_eq_hyp_322 : α.inv ≫ u = G ≫ β.inv := by
    rw [← h1, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  subst matrix_eq_zero_lem_168
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, h_eq_hyp_322]

private theorem schemes_curves_eq_of_scheme_lem_838 {X : Scheme.{u}} (s : SchemesCurvesNs430 X)
    (t : SchemesCurvesNs430 (s.obj s.length)) (j : ℕ) (hj : j = s.length) :
    (s.schemesCurvesDef_40 t).center j =
      ((t.center 0).comap t.isoZero.inv).comap (eqToHom (schemes_curves_eq_of_scheme_lem_540 s t hj)) := by
  subst hj
  exact schemes_curves_eq_lem_2336 s t

private theorem schemes_curves_le_of_scheme_lem_90 {X' X : Scheme.{u}} (g : X' ⟶ X) (s : SchemesCurvesNs430 X)
    (t : SchemesCurvesNs430 (s.obj s.length)) (s' : SchemesCurvesNs430 X')
    (t' : SchemesCurvesNs430 (s'.obj s'.length))
    (D : SchemesCurvesNs506 g s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (D' : SchemesCurvesNs506 D.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28)
    (i : ℕ) (hi : i ≤ (s'.schemesCurvesDef_40 t').length)
    (hlen : s'.length = s.length) (norm_le_lem_352 : i ≤ s'.length + t'.length) :
    schemeDef_200 g s t s' t' D D' i hi =
      (if h : i ≤ s'.length then
        eqToHom (schemes_curves_lt_lem_2 s' t' h) ≫ eqToHom (schemes_curves_eq_lem_2034 s' i).symm ≫
          D.comp i (h.trans_eq (schemes_curves_eq_lem_1652 s').symm) ≫ eqToHom (schemes_curves_eq_lem_2034 s i) ≫
            eqToHom (schemes_curves_lt_lem_2 s t (show i ≤ s.length by omega)).symm
      else
        (s'.schemeDef_94 t' (i - s'.length) i (by omega)).hom ≫
          eqToHom (schemes_curves_eq_lem_2034 t' (i - s'.length)).symm ≫
            D'.comp (i - s'.length)
                ((show i - s'.length ≤ t'.length by omega).trans_eq (schemes_curves_eq_lem_1652 t').symm) ≫
              eqToHom (schemes_curves_eq_lem_2034 t (i - s'.length)) ≫
                (s.schemeDef_94 t (i - s'.length) i (by omega)).inv) :=
  rfl

private theorem schemes_curves_eq_of_scheme_lem_990 {X' X : Scheme.{u}} (g : X' ⟶ X) (s : SchemesCurvesNs430 X)
    (t : SchemesCurvesNs430 (s.obj s.length)) (s' : SchemesCurvesNs430 X')
    (t' : SchemesCurvesNs430 (s'.obj s'.length))
    (D : SchemesCurvesNs506 g s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (D' : SchemesCurvesNs506 D.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28)
    (i : ℕ) (hi : i < (s'.schemesCurvesDef_40 t').length) :
    (s'.schemesCurvesDef_40 t').center i =
      ((s.schemesCurvesDef_40 t).center i).comap (schemeDef_200 g s t s' t' D D' i hi.le) := by
  have hlen : s'.length = s.length :=
    (schemes_curves_eq_lem_1652 s').symm.trans (D.length_eq.trans (schemes_curves_eq_lem_1652 s))
  have hilt : i < s'.length + t'.length := hi
  rw [schemes_curves_le_of_scheme_lem_90 g s t s' t' D D' i hi.le hlen hilt.le]
  by_cases h : i ≤ s'.length
  · rw [dif_pos h]
    rcases h.lt_or_eq with hlt | heq
    · have hs : i < s.length := hlt.trans_eq hlen
      have hlt' : i < s'.schemesCurvesDef_28.length := hlt.trans_eq (schemes_curves_eq_lem_1652 s').symm
      have matrix_eq_zero_lem_168 : s'.center i = (s.center i).comap (D.comp i hlt'.le) :=
        (schemes_curves_eq_lem_1950 s' i).symm.trans
          ((D.center_eq i hlt').trans
            (congrArg (fun I : (s.schemesCurvesDef_28.IsAbsEqPred4 i).IdealSheafData => I.comap (D.comp i hlt'.le))
              (schemes_curves_eq_lem_1950 s i)))
      rw [schemes_curves_eq_lem_2402 s' t' hlt, schemes_curves_eq_lem_2402 s t hs]
      refine schemes_curves_eq_of_ideal_scheme_lem_196 (schemes_curves_lt_lem_2 s' t' hlt.le)
        (schemes_curves_lt_lem_2 s t hs.le) (D.comp i hlt'.le) _ ?_ _ _ matrix_eq_zero_lem_168
      exact schemes_curves_eq_of_scheme_lem_42 _ _ _ _ _ _ _
    · subst heq
      have h0 : (0 : ℕ) < t'.schemesCurvesDef_28.length := by
        rw [schemes_curves_eq_lem_1652]
        omega
      have matrix_linear_eq_lem_13028 : t.schemesCurvesDef_28.isoZero.hom = t.isoZero.hom :=
        congrArg (fun e : t.schemesCurvesDef_28.IsAbsEqPred4 0 ≅ s.obj s.length => e.hom) (schemes_curves_eq_lem_2642 t)
      have hz2 : t'.schemesCurvesDef_28.isoZero.hom = t'.isoZero.hom :=
        congrArg (fun e : t'.schemesCurvesDef_28.IsAbsEqPred4 0 ≅ s'.obj s'.length => e.hom) (schemes_curves_eq_lem_2642 t')
      have hz : D'.comp 0 h0.le ≫ t.isoZero.hom = t'.isoZero.hom ≫ D.schemesCurvesDef_12 := by
        rw [← matrix_linear_eq_lem_13028, ← hz2]
        exact D'.comp_zero
      have hc0 : t'.center 0 = (t.center 0).comap (D'.comp 0 h0.le) :=
        (schemes_curves_eq_lem_1950 t' 0).symm.trans
          ((D'.center_eq 0 h0).trans
            (congrArg (fun I : (t.schemesCurvesDef_28.IsAbsEqPred4 0).IdealSheafData => I.comap (D'.comp 0 h0.le))
              (schemes_curves_eq_lem_1950 t 0)))
      obtain ⟨u, hzu, hcu⟩ : ∃ u : t'.obj 0 ⟶ t.obj 0,
          u ≫ t.isoZero.hom = t'.isoZero.hom ≫ D.schemesCurvesDef_12 ∧
            t'.center 0 = (t.center 0).comap u :=
        ⟨D'.comp 0 h0.le, hz, hc0⟩
      have matrix_eq_zero_lem_168 : (t'.center 0).comap t'.isoZero.inv =
          ((t.center 0).comap t.isoZero.inv).comap D.schemesCurvesDef_12 :=
        schemes_curves_eq_of_ideal_scheme_lem_88 u t'.isoZero t.isoZero D.schemesCurvesDef_12 hzu (t'.center 0)
          (t.center 0) hcu
      rw [schemes_curves_eq_of_scheme_lem_838 s' t' s'.length rfl,
        schemes_curves_eq_of_scheme_lem_838 s t s'.length hlen]
      refine schemes_curves_eq_of_ideal_scheme_lem_196 (schemes_curves_eq_of_scheme_lem_540 s' t' rfl)
        (schemes_curves_eq_of_scheme_lem_540 s t hlen) D.schemesCurvesDef_12 _ ?_ _ _ matrix_eq_zero_lem_168
      rw [SchemesCurvesNs506.schemes_curves_eq_of_scheme_lem_1116]
      exact schemes_curves_eq_of_scheme_lem_844 _ _ _ _ _ _ _ _
  · rw [dif_neg h]
    have schemes_curves_mem_lem_272 : i = s'.length + (i - s'.length) := by omega
    have core_arithmetic_eq_lem_1694 : i = s.length + (i - s'.length) := by omega
    have hk : i - s'.length < t'.schemesCurvesDef_28.length := by
      rw [schemes_curves_eq_lem_1652]
      omega
    have matrix_eq_zero_lem_168 : t'.center (i - s'.length) =
        (t.center (i - s'.length)).comap (D'.comp (i - s'.length) hk.le) :=
      (schemes_curves_eq_lem_1950 t' (i - s'.length)).symm.trans
        ((D'.center_eq (i - s'.length) hk).trans
          (congrArg
            (fun I : (t.schemesCurvesDef_28.IsAbsEqPred4 (i - s'.length)).IdealSheafData =>
              I.comap (D'.comp (i - s'.length) hk.le))
            (schemes_curves_eq_lem_1950 t (i - s'.length))))
    rw [schemes_curves_eq_of_scheme_lem_684 s' t' (i - s'.length) i schemes_curves_mem_lem_272,
      schemes_curves_eq_of_scheme_lem_684 s t (i - s'.length) i core_arithmetic_eq_lem_1694]
    exact schemes_curves_eq_of_ideal_scheme_lem_816 (s'.schemeDef_94 t' (i - s'.length) i schemes_curves_mem_lem_272).hom
      (s.schemeDef_94 t (i - s'.length) i core_arithmetic_eq_lem_1694) (D'.comp (i - s'.length) hk.le)
      (t'.center (i - s'.length)) (t.center (i - s'.length)) matrix_eq_zero_lem_168
      (schemes_curves_eq_lem_2034 t' (i - s'.length)).symm (schemes_curves_eq_lem_2034 t (i - s'.length))

end SchemesCurvesNs430

namespace SchemesCurvesNs506

def schemesCurvesDef_40 {X' X : Scheme.{u}} {g : X' ⟶ X} (s : SchemesCurvesNs430 X)
    (t : SchemesCurvesNs430 (s.obj s.length)) (s' : SchemesCurvesNs430 X')
    (t' : SchemesCurvesNs430 (s'.obj s'.length))
    (D : SchemesCurvesNs506 g s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (D' : SchemesCurvesNs506 D.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28) :
    SchemesCurvesNs506 g (s'.schemesCurvesDef_40 t').schemesCurvesDef_28 (s.schemesCurvesDef_40 t).schemesCurvesDef_28 :=
  SchemesCurvesNs430.schemeDef_22 g (s'.schemesCurvesDef_40 t') (s.schemesCurvesDef_40 t)
    (SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_548 g s t s' t' D D')
    (SchemesCurvesNs430.schemeDef_200 g s t s' t' D D')
    (SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_278 g s t s' t' D D')
    (SchemesCurvesNs430.schemes_curves_prop_of_scheme_lem_608 g s t s' t' D D')
    (SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_990 g s t s' t' D D')

end SchemesCurvesNs506

theorem schemes_curves_prop_of_scheme_lem_756 {X' X : Scheme.{u}} {g : X' ⟶ X} (s : SchemesCurvesNs430 X)
    (t : SchemesCurvesNs430 (s.obj s.length)) (s' : SchemesCurvesNs430 X')
    (t' : SchemesCurvesNs430 (s'.obj s'.length))
    (D : SchemesCurvesNs506 g s'.schemesCurvesDef_28 s.schemesCurvesDef_28)
    (D' : SchemesCurvesNs506 D.schemesCurvesDef_12 t'.schemesCurvesDef_28 t.schemesCurvesDef_28) :
    SchemesCurvesNs138 g (s'.schemesCurvesDef_40 t').schemesCurvesDef_28 (s.schemesCurvesDef_40 t).schemesCurvesDef_28 :=
  (SchemesCurvesNs506.schemesCurvesDef_40 s t s' t' D D').schemes_curves_eq_lem_1760

theorem schemes_curves_eq_of_ideal_scheme_lem_1054 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    (idealSchemeDef_94 p I m E).toSchemesCurvesNs430 = SchemesCurvesNs430.empty X :=
  schemes_curves_eq_of_ideal_scheme_lem_254 p I m E

namespace SchemesCurvesDataNs

theorem schemes_curves_prop_of_ideal_scheme_lem_344 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData)
    (t : SchemesCurvesDataNs
      ((idealSchemeDef_94 p I m E).proj (idealSchemeDef_94 p I m E).toSchemesCurvesNs430.length ≫ p)
      ((idealSchemeDef_94 p I m E).ideal (idealSchemeDef_94 p I m E).toSchemesCurvesNs430.length) m
      ((idealSchemeDef_94 p I m E).boundary (idealSchemeDef_94 p I m E).toSchemesCurvesNs430.length))
    (hinv : IdealSchemeStruct56.{u}) :
    ((idealSchemeDef_94 p I m E).schemesCurvesDef_40 t hinv).schemesCurvesDef_138.toSchemesCurvesNs174.SchemesCurvesNs26
      t.schemesCurvesDef_138.toSchemesCurvesNs174 := by
  have h0 : (idealSchemeDef_94 p I m E).toSchemesCurvesNs430.length = 0 :=
    schemes_curves_eq_zero_of_ideal_scheme_lem_2 p I m E
  have hpf : ∀ i : ℕ, i = (idealSchemeDef_94 p I m E).toSchemesCurvesNs430.length + i := by
    intro i
    omega
  have hlen : ((idealSchemeDef_94 p I m E).schemesCurvesDef_40 t hinv).toSchemesCurvesNs430.length
      = t.toSchemesCurvesNs430.length := by
    have h1 : ((idealSchemeDef_94 p I m E).schemesCurvesDef_40 t hinv).toSchemesCurvesNs430.length
        = (idealSchemeDef_94 p I m E).toSchemesCurvesNs430.length + t.toSchemesCurvesNs430.length :=
      SchemesCurvesDataNs.schemes_curves_le_lem_390 _ _ hinv
    omega
  have witt_subspace_eq_zero_lem_174 : ((idealSchemeDef_94 p I m E).toSchemesCurvesNs430.schemeDef_94 t.toSchemesCurvesNs430 0 0
        (hpf 0)).hom ≫ t.toSchemesCurvesNs430.isoZero.hom
      = eqToHom (SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_540 (idealSchemeDef_94 p I m E).toSchemesCurvesNs430
          t.toSchemesCurvesNs430 h0.symm) := by
    rw [SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_134, Category.assoc, Iso.inv_hom_id]
    exact Category.comp_id _
  refine SchemesCurvesNs430.schemes_curves_prop_of_scheme_lem_842
    ((idealSchemeDef_94 p I m E).schemesCurvesDef_40 t hinv).toSchemesCurvesNs430 t.toSchemesCurvesNs430 hlen
    (fun i _ => (idealSchemeDef_94 p I m E).toSchemesCurvesNs430.schemeDef_94 t.toSchemesCurvesNs430 i i
      (hpf i)) ?_ ?_ ?_
  · exact witt_subspace_eq_zero_lem_174.trans (Category.comp_id _).symm
  · intro i _
    exact (SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_996 (idealSchemeDef_94 p I m E).toSchemesCurvesNs430 t.toSchemesCurvesNs430
      i i (hpf i)).symm
  · intro i _
    exact (SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_684 (idealSchemeDef_94 p I m E).toSchemesCurvesNs430
      t.toSchemesCurvesNs430 i i (hpf i)).symm

theorem schemes_curves_prop_of_ideal_scheme_lem_500 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : SchemesCurvesDataNs p I m E)
    (T : SchemesCurvesDataNs (S.proj S.toSchemesCurvesNs430.length ≫ p) (S.ideal S.toSchemesCurvesNs430.length) m
      (S.boundary S.toSchemesCurvesNs430.length))
    (hinv : IdealSchemeStruct56.{u}) (h : T.toSchemesCurvesNs430.length = 0) :
    ((S.schemesCurvesDef_40 T hinv).schemesCurvesDef_138.toSchemesCurvesNs174).SchemesCurvesNs26 S.schemesCurvesDef_138.toSchemesCurvesNs174 := by
  have hlen : (S.toSchemesCurvesNs430.schemesCurvesDef_40 T.toSchemesCurvesNs430).length = S.toSchemesCurvesNs430.length := by
    rw [SchemesCurvesNs430.schemes_curves_le_lem_390, h, Nat.add_zero]
  have key : (S.toSchemesCurvesNs430.schemesCurvesDef_40 T.toSchemesCurvesNs430).schemesCurvesDef_28.SchemesCurvesNs26 S.toSchemesCurvesNs430.schemesCurvesDef_28 := by
    refine SchemesCurvesNs430.schemes_curves_prop_of_scheme_lem_842 (S.toSchemesCurvesNs430.schemesCurvesDef_40 T.toSchemesCurvesNs430) S.toSchemesCurvesNs430
      hlen
      (fun i hi => eqToIso (SchemesCurvesNs430.schemes_curves_lt_lem_2 S.toSchemesCurvesNs430 T.toSchemesCurvesNs430
        (hi.trans_eq hlen))) ?_ ?_ ?_
    · simp only [eqToIso.hom]
      rw [SchemesCurvesNs430.schemes_curves_eq_lem_1212]
    · intro i hi
      have hilt : i < S.toSchemesCurvesNs430.length := lt_of_lt_of_eq hi hlen
      simp only [eqToIso.hom]
      rw [SchemesCurvesNs430.schemes_curves_eq_lem_240 S.toSchemesCurvesNs430 T.toSchemesCurvesNs430 hilt]
      simp
    · intro i hi
      have hilt : i < S.toSchemesCurvesNs430.length := lt_of_lt_of_eq hi hlen
      simp only [eqToIso.hom]
      rw [SchemesCurvesNs430.schemes_curves_eq_lem_2402 S.toSchemesCurvesNs430 T.toSchemesCurvesNs430 hilt]
  have e1 : (S.schemesCurvesDef_40 T hinv).schemesCurvesDef_138.toSchemesCurvesNs174
      = (S.toSchemesCurvesNs430.schemesCurvesDef_40 T.toSchemesCurvesNs430).schemesCurvesDef_28 :=
    SchemesCurvesDataNs.schemes_curves_eq_lem_406 (S.schemesCurvesDef_40 T hinv)
  have e2 : S.schemesCurvesDef_138.toSchemesCurvesNs174 = S.toSchemesCurvesNs430.schemesCurvesDef_28 :=
    SchemesCurvesDataNs.schemes_curves_eq_lem_406 S
  rw [e1, e2]
  exact key

theorem schemes_curves_prop_of_scheme_lem_756 {k : Type u} [Field k] {X' X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} (g : X' ⟶ X)
    (S : SchemesCurvesDataNs p I m E)
    (T : SchemesCurvesDataNs (S.proj S.toSchemesCurvesNs430.length ≫ p) (S.ideal S.toSchemesCurvesNs430.length) m
      (S.boundary S.toSchemesCurvesNs430.length))
    (S' : SchemesCurvesDataNs p' I' m E')
    (T' : SchemesCurvesDataNs (S'.proj S'.toSchemesCurvesNs430.length ≫ p')
      (S'.ideal S'.toSchemesCurvesNs430.length) m (S'.boundary S'.toSchemesCurvesNs430.length))
    (hinv : IdealSchemeStruct56.{u})
    (D : SchemesCurvesNs506 g S'.schemesCurvesDef_138.toSchemesCurvesNs174 S.schemesCurvesDef_138.toSchemesCurvesNs174)
    (D' : SchemesCurvesNs506 D.schemesCurvesDef_12 T'.schemesCurvesDef_138.toSchemesCurvesNs174 T.schemesCurvesDef_138.toSchemesCurvesNs174) :
    SchemesCurvesNs138 g ((S'.schemesCurvesDef_40 T' hinv).schemesCurvesDef_138.toSchemesCurvesNs174)
      ((S.schemesCurvesDef_40 T hinv).schemesCurvesDef_138.toSchemesCurvesNs174) := by
  exact _root_.SchemesCurvesNs936.schemes_curves_prop_of_scheme_lem_756 (g := g) S.toSchemesCurvesNs430 T.toSchemesCurvesNs430
    S'.toSchemesCurvesNs430 T'.toSchemesCurvesNs430 D D'

end SchemesCurvesDataNs

end SchemesCurvesNs936

end
