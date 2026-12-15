import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936InvariantsSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936CombinatoricsIdealIdeal14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPoly18
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesDataNs

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def schemesCurvesDef_772 (s : SchemesCurvesDataNs p I m E) (h : IsIdealSuppExistsPred s) :
    SchemesCurvesDataNs (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) :=
  idealSuppDef (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)
    (idealDef_252 s) h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem schemes_curves_eq_lem_1378 (s : SchemesCurvesDataNs p I m E) (h : IsIdealSuppExistsPred s) :
    (schemesCurvesDef_772 s h).length = 1 :=
  schemes_curves_eq_lem_1080 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem schemes_curves_eq_lem_3438 (s : SchemesCurvesDataNs p I m E) (h : IsIdealSuppExistsPred s) :
    (schemesCurvesDef_772 s h).obj 0 = s.obj s.length :=
  schemes_curves_eq_lem_1600 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem schemes_curves_eq_lem_1370 (s : SchemesCurvesDataNs p I m E) (h : IsIdealSuppExistsPred s) (i : ℕ) :
    (schemesCurvesDef_772 s h).obj (i + 1) = SchemesCurvesNs690 (idealDef_252 s) :=
  schemes_curves_eq_lem_3590 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 i

@[simp]
theorem schemes_curves_eq_lem_292 (s : SchemesCurvesDataNs p I m E) (h : IsIdealSuppExistsPred s) :
    (schemesCurvesDef_772 s h).center 0 = idealDef_252 s :=
  schemes_curves_eq_lem_582 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem schemes_curves_eq_lem_3238 (s : SchemesCurvesDataNs p I m E) (h : IsIdealSuppExistsPred s) :
    (schemesCurvesDef_772 s h).map 0 = SchemesCurvesNs690.proj (idealDef_252 s) :=
  schemes_curves_eq_lem_138 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem schemes_curves_eq_lem_3466 (s : SchemesCurvesDataNs p I m E) (h : IsIdealSuppExistsPred s) :
    (schemesCurvesDef_772 s h).proj 1 = SchemesCurvesNs690.proj (idealDef_252 s) :=
  schemes_curves_eq_lem_2024 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem schemes_curves_eq_lem_198 (s : SchemesCurvesDataNs p I m E) (h : IsIdealSuppExistsPred s) :
    (schemesCurvesDef_772 s h).ideal 1 =
      mvpolyPolyDef_18 ((s.ideal s.length).comap (SchemesCurvesNs690.proj (idealDef_252 s)))
        ((idealDef_252 s).comap (SchemesCurvesNs690.proj (idealDef_252 s))) m :=
  schemes_curves_eq_lem_3190 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem schemes_curves_eq_lem_1930 (s : SchemesCurvesDataNs p I m E) (h : IsIdealSuppExistsPred s) :
    (schemesCurvesDef_772 s h).boundary 1 =
      List.map (idealIdealSchemeDef_4 (SchemesCurvesNs690.proj (idealDef_252 s)) (idealDef_252 s))
          (s.boundary s.length) ++
        [idealIdealSchemeDef_24 (SchemesCurvesNs690.proj (idealDef_252 s)) (idealDef_252 s)] :=
  schemes_curves_eq_lem_1990 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

theorem schemes_curves_eq_lem_140 (s : SchemesCurvesDataNs p I m E) (h : IsIdealSuppExistsPred s) :
    (schemesCurvesDef_772 s h).isoZero.hom = eqToHom (schemes_curves_eq_lem_3438 s h) := by
  rfl

theorem schemes_curves_eq_lem_1432 (s : SchemesCurvesDataNs p I m E) (h : IsIdealSuppExistsPred s) :
    (schemesCurvesDef_772 s h).isoZero.inv = eqToHom (schemes_curves_eq_lem_3438 s h).symm :=
  rfl

theorem schemes_curves_eq_lem_936 (hinv : IdealSchemeStruct56.{u}) (s : SchemesCurvesDataNs p I m E)
    (h : IsIdealSuppExistsPred s) :
    schemesCurvesDef_224 hinv s = s.schemesCurvesDef_40 (schemesCurvesDef_772 s h) hinv := by
  unfold schemesCurvesDef_224 schemesCurvesDef_772
  rw [dif_pos h]

theorem schemes_curves_eq_lem_256 (hinv : IdealSchemeStruct56.{u}) (s : SchemesCurvesDataNs p I m E)
    (h : IsIdealSuppExistsPred s) :
    (schemesCurvesDef_224 hinv s).length = s.length + 1 := by
  rw [schemes_curves_eq_lem_936 hinv s h, schemes_curves_le_lem_390, schemes_curves_eq_lem_1378]

theorem schemes_curves_iff_lem_44 (hinv : IdealSchemeStruct56.{u}) (s : SchemesCurvesDataNs p I m E) (n : ℕ) :
    IsIdealSchemeEqPred4 hinv s n ↔ ¬ IsIdealSuppExistsPred (absDef_390 hinv s n) := by
  constructor
  · intro h core_arithmetic_exists_lem_630
    have hl := schemes_curves_eq_lem_256 hinv (absDef_390 hinv s n) core_arithmetic_exists_lem_630
    have h' : (schemesCurvesDef_224 hinv (absDef_390 hinv s n)).length
        = (absDef_390 hinv s n).length := h
    rw [hl] at h'
    omega
  · intro h
    show (schemesCurvesDef_224 hinv (absDef_390 hinv s n)).length
        = (absDef_390 hinv s n).length
    unfold schemesCurvesDef_224
    rw [dif_neg h]

theorem schemes_curves_eq_lem_2798 (hinv : IdealSchemeStruct56.{u}) (s : SchemesCurvesDataNs p I m E)
    (h : IsIdealSuppExistsPred s) :
    (schemesCurvesDef_224 hinv s).obj (s.length + 1) = SchemesCurvesNs690 (idealDef_252 s) := by
  have hlt : s.length < s.length + 1 := Nat.lt_succ_self s.length
  rw [schemes_curves_eq_lem_936 hinv s h, schemes_curves_eq_lem_602 s (schemesCurvesDef_772 s h) hinv hlt]
  have he : s.length + 1 - s.length = 0 + 1 := by omega
  rw [he, schemes_curves_eq_lem_1370 s h 0]

theorem schemes_curves_eq_lem_1792 (hinv : IdealSchemeStruct56.{u}) (s : SchemesCurvesDataNs p I m E)
    (h : IsIdealSuppExistsPred s) :
    (schemesCurvesDef_224 hinv s).ideal (s.length + 1) =
      (mvpolyPolyDef_18 ((s.ideal s.length).comap (SchemesCurvesNs690.proj (idealDef_252 s)))
          ((idealDef_252 s).comap (SchemesCurvesNs690.proj (idealDef_252 s))) m).comap
        (eqToHom (schemes_curves_eq_lem_2798 hinv s h)) := by
  have key : ∀ d : SchemesCurvesDataNs p I m E, d = s.schemesCurvesDef_40 (schemesCurvesDef_772 s h) hinv →
      ∀ hobj : d.obj (s.length + 1) = SchemesCurvesNs690 (idealDef_252 s),
        d.ideal (s.length + 1) =
          (mvpolyPolyDef_18 ((s.ideal s.length).comap (SchemesCurvesNs690.proj (idealDef_252 s)))
              ((idealDef_252 s).comap (SchemesCurvesNs690.proj (idealDef_252 s))) m).comap (eqToHom hobj) := by
    rintro d rfl hobj
    rewrite [schemes_curves_eq_lem_3920, schemes_curves_eq_lem_2220, schemes_curves_eq_lem_198]
    rfl
  exact key (schemesCurvesDef_224 hinv s) (schemes_curves_eq_lem_936 hinv s h)
    (schemes_curves_eq_lem_2798 hinv s h)

private theorem schemes_curves_eq_lem_1986 (hinv : IdealSchemeStruct56.{u})
    (s : SchemesCurvesDataNs p I m E) (h : IsIdealSuppExistsPred s) (d : SchemesCurvesDataNs p I m E)
    (hd : d = s.schemesCurvesDef_40 (schemesCurvesDef_772 s h) hinv)
    (e : d.obj (s.length + 1) = SchemesCurvesNs690 (idealDef_252 s)) :
    d.boundary (s.length + 1) =
      List.map (fun D => D.comap (eqToHom e))
        (List.map (idealIdealSchemeDef_4 (SchemesCurvesNs690.proj (idealDef_252 s)) (idealDef_252 s))
            (s.boundary s.length) ++
          [idealIdealSchemeDef_24 (SchemesCurvesNs690.proj (idealDef_252 s)) (idealDef_252 s)]) := by
  subst hd
  refine Eq.trans (schemes_curves_eq_lem_90 s (schemesCurvesDef_772 s h) hinv (s.length + 1)) ?_
  refine Eq.trans (schemes_curves_eq_lem_944 s (schemesCurvesDef_772 s h)) ?_
  exact congrArg
    (List.map (fun D : (SchemesCurvesNs690 (idealDef_252 s)).IdealSheafData => D.comap (eqToHom e)))
    (schemes_curves_eq_lem_1930 s h)

theorem schemes_curves_eq_lem_1410 (hinv : IdealSchemeStruct56.{u}) (s : SchemesCurvesDataNs p I m E)
    (h : IsIdealSuppExistsPred s) :
    (schemesCurvesDef_224 hinv s).boundary (s.length + 1) =
      List.map (fun D => D.comap (eqToHom (schemes_curves_eq_lem_2798 hinv s h)))
        (List.map (idealIdealSchemeDef_4 (SchemesCurvesNs690.proj (idealDef_252 s)) (idealDef_252 s))
            (s.boundary s.length) ++
          [idealIdealSchemeDef_24 (SchemesCurvesNs690.proj (idealDef_252 s)) (idealDef_252 s)]) :=
  schemes_curves_eq_lem_1986 hinv s h (schemesCurvesDef_224 hinv s)
    (schemes_curves_eq_lem_936 hinv s h) (schemes_curves_eq_lem_2798 hinv s h)

private theorem schemes_curves_eq_lem_2460 (s : SchemesCurvesDataNs p I m E)
    (t : SchemesCurvesDataNs (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (i j : ℕ) (hi : s.length < i) (hj : i - s.length = j)
    (hobj : (s.schemesCurvesDef_854 t).obj i = t.obj j) :
    s.IsSchemesCurvesLePred32 t i = eqToHom hobj ≫ t.proj j ≫ s.proj s.length := by
  subst hj
  exact schemes_curves_eq_lem_376 s t hi

theorem schemes_curves_eq_lem_3060 (hinv : IdealSchemeStruct56.{u}) (s : SchemesCurvesDataNs p I m E)
    (h : IsIdealSuppExistsPred s) :
    (schemesCurvesDef_224 hinv s).proj (s.length + 1) =
      eqToHom (schemes_curves_eq_lem_2798 hinv s h) ≫ SchemesCurvesNs690.proj (idealDef_252 s) ≫ s.proj s.length := by
  have key : ∀ d : SchemesCurvesDataNs p I m E, d = s.schemesCurvesDef_40 (schemesCurvesDef_772 s h) hinv →
      ∀ hobj : d.obj (s.length + 1) = SchemesCurvesNs690 (idealDef_252 s),
        d.proj (s.length + 1) =
          eqToHom hobj ≫ SchemesCurvesNs690.proj (idealDef_252 s) ≫ s.proj s.length := by
    rintro d rfl hobj
    rewrite [schemes_curves_eq_lem_1532,
      schemes_curves_eq_lem_2460 s (schemesCurvesDef_772 s h) (s.length + 1) 1 (by omega) (by omega)
        (schemes_curves_eq_lem_2770 s (schemesCurvesDef_772 s h)),
      schemes_curves_eq_lem_3466]
    rfl
  exact key (schemesCurvesDef_224 hinv s) (schemes_curves_eq_lem_936 hinv s h)
    (schemes_curves_eq_lem_2798 hinv s h)

end SchemesCurvesDataNs

section h_step_hyp_35532

variable {k : Type u} [Field k] {X : Scheme.{u}}

def idealDef_200 (hinv : IdealSchemeStruct56.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) : ℕ :=
  sInf {n : ℕ | SchemesCurvesDataNs.IsIdealSchemeEqPred4 hinv (idealSchemeDef_94 p I m E) n}

theorem schemes_curves_prop_of_ideal_lem_344 (hinv : IdealSchemeStruct56.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData)
    (hex : ∃ n : ℕ, SchemesCurvesDataNs.IsIdealSchemeEqPred4 hinv (idealSchemeDef_94 p I m E) n) :
    SchemesCurvesDataNs.IsIdealSchemeEqPred4 hinv (idealSchemeDef_94 p I m E) (idealDef_200 hinv p I m E) := by
  exact Nat.sInf_mem hex

theorem schemes_curves_prop_of_ideal_lem_186 (hinv : IdealSchemeStruct56.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (n : ℕ) (hn : n < idealDef_200 hinv p I m E) :
    SchemesCurvesDataNs.IsIdealSuppExistsPred
      (SchemesCurvesDataNs.absDef_390 hinv (idealSchemeDef_94 p I m E) n) := by
  have hn' : n < sInf {j : ℕ | SchemesCurvesDataNs.IsIdealSchemeEqPred4 hinv (idealSchemeDef_94 p I m E) j} := hn
  have h_not_hyp_66 : ¬ SchemesCurvesDataNs.IsIdealSchemeEqPred4 hinv (idealSchemeDef_94 p I m E) n := by
    intro hmem
    have hle : sInf {j : ℕ | SchemesCurvesDataNs.IsIdealSchemeEqPred4 hinv (idealSchemeDef_94 p I m E) j} ≤ n :=
      Nat.sInf_le hmem
    exact absurd hle (not_le.mpr hn')
  by_contra core_arithmetic_exists_lem_630
  exact h_not_hyp_66
    ((SchemesCurvesDataNs.schemes_curves_iff_lem_44 hinv (idealSchemeDef_94 p I m E) n).mpr core_arithmetic_exists_lem_630)

theorem schemes_curves_eq_of_ideal_lem_122 (hinv : IdealSchemeStruct56.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (n : ℕ)
    (h_not_hyp_66 : SchemesCurvesDataNs.IsIdealSchemeEqPred4 hinv (idealSchemeDef_94 p I m E) n)
    (core_arithmetic_exists_lem_630 : ∀ j < n, SchemesCurvesDataNs.IsIdealSuppExistsPred
      (SchemesCurvesDataNs.absDef_390 hinv (idealSchemeDef_94 p I m E) j)) :
    idealDef_200 hinv p I m E = n := by
  have coeff_ne_zero_of_val_lem : ∃ j : ℕ, SchemesCurvesDataNs.IsIdealSchemeEqPred4 hinv (idealSchemeDef_94 p I m E) j := ⟨n, h_not_hyp_66⟩
  have h1 : idealDef_200 hinv p I m E ≤ n := Nat.sInf_le h_not_hyp_66
  refine le_antisymm h1 ?_
  by_contra hlt
  push Not at hlt
  have hmem : SchemesCurvesDataNs.IsIdealSchemeEqPred4 hinv (idealSchemeDef_94 p I m E)
      (idealDef_200 hinv p I m E) := Nat.sInf_mem coeff_ne_zero_of_val_lem
  exact ((SchemesCurvesDataNs.schemes_curves_iff_lem_44 hinv _ _).mp hmem) (core_arithmetic_exists_lem_630 _ hlt)

theorem schemes_curves_eq_of_ideal_lem_492 (hinv : IdealSchemeStruct56.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) :
    idealDef_186 hinv p I m E =
      SchemesCurvesDataNs.absDef_390 hinv (idealSchemeDef_94 p I m E)
        (idealDef_200 hinv p I m E) :=
  rfl

private theorem schemes_curves_lt_of_ideal_lem_8 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : IdealSchemeStruct56.{u})
    (s : SchemesCurvesDataNs p I m E) (n : ℕ) :
    (∀ j < n, SchemesCurvesDataNs.IsIdealSuppExistsPred (SchemesCurvesDataNs.absDef_390 hinv s j)) →
      (SchemesCurvesDataNs.absDef_390 hinv s n).length = s.length + n := by
  induction n with
  | zero =>
      intro _
      rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2918, Nat.add_zero]
  | succ n ih =>
      intro core_arithmetic_exists_lem_630
      have h2 : SchemesCurvesDataNs.IsIdealSuppExistsPred (SchemesCurvesDataNs.absDef_390 hinv s n) :=
        core_arithmetic_exists_lem_630 n (Nat.lt_succ_self n)
      have h1 := ih (fun j hj => core_arithmetic_exists_lem_630 j (Nat.lt_succ_of_lt hj))
      have e1 : (SchemesCurvesDataNs.absDef_390 hinv s (n + 1)).length
          = (SchemesCurvesDataNs.absDef_390 hinv s n).length + 1 := by
        rw [SchemesCurvesDataNs.schemes_curves_eq_lem_3658,
          SchemesCurvesDataNs.schemes_curves_eq_lem_256 hinv _ h2]
      omega

theorem schemes_curves_eq_of_ideal_lem_400 (hinv : IdealSchemeStruct56.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) :
    (idealDef_186 hinv p I m E).length = idealDef_200 hinv p I m E := by
  have h := schemes_curves_lt_of_ideal_lem_8 hinv (idealSchemeDef_94 p I m E)
    (idealDef_200 hinv p I m E)
    (fun j hj => schemes_curves_prop_of_ideal_lem_186 hinv p I m E j hj)
  rw [schemes_curves_eq_of_ideal_lem_492, h, schemes_curves_eq_zero_of_ideal_scheme_lem_2, Nat.zero_add]

private theorem schemes_curves_eq_of_ideal_lem_246 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : IdealSchemeStruct56.{u})
    (d : SchemesCurvesDataNs p I m E) (i : ℕ) (hi : i ≤ d.length) :
    (SchemesCurvesDataNs.schemesCurvesDef_224 hinv d).obj i = d.obj i := by
  by_cases h : SchemesCurvesDataNs.IsIdealSuppExistsPred d
  · rw [SchemesCurvesDataNs.schemes_curves_eq_lem_936 hinv d h]
    exact SchemesCurvesDataNs.schemes_curves_lt_lem_2 d (SchemesCurvesDataNs.schemesCurvesDef_772 d h) hinv hi
  · have hs : SchemesCurvesDataNs.schemesCurvesDef_224 hinv d = d := by
      unfold SchemesCurvesDataNs.schemesCurvesDef_224
      rw [dif_neg h]
    rw [hs]

private theorem schemes_curves_le_of_ideal_lem_60 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : IdealSchemeStruct56.{u})
    (d : SchemesCurvesDataNs p I m E) :
    d.length ≤ (SchemesCurvesDataNs.schemesCurvesDef_224 hinv d).length := by
  by_cases h : SchemesCurvesDataNs.IsIdealSuppExistsPred d
  · rw [SchemesCurvesDataNs.schemes_curves_eq_lem_256 hinv d h]
    omega
  · have hs : SchemesCurvesDataNs.schemesCurvesDef_224 hinv d = d := by
      unfold SchemesCurvesDataNs.schemesCurvesDef_224
      rw [dif_neg h]
    exact le_of_eq (by rw [hs])

private theorem schemes_curves_le_of_ideal_lem_98 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : IdealSchemeStruct56.{u})
    (d : SchemesCurvesDataNs p I m E) (j : ℕ) :
    d.length ≤ (SchemesCurvesDataNs.absDef_390 hinv d j).length ∧
      ∀ i ≤ d.length, (SchemesCurvesDataNs.absDef_390 hinv d j).obj i = d.obj i := by
  induction j with
  | zero =>
      refine ⟨?_, ?_⟩
      · exact le_of_eq (by rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2918])
      · intro i _
        rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2918]
  | succ j ih =>
      refine ⟨?_, ?_⟩
      · refine le_trans ih.1 ?_
        rw [SchemesCurvesDataNs.schemes_curves_eq_lem_3658]
        exact schemes_curves_le_of_ideal_lem_60 hinv (SchemesCurvesDataNs.absDef_390 hinv d j)
      · intro i hi
        rw [SchemesCurvesDataNs.schemes_curves_eq_lem_3658,
          schemes_curves_eq_of_ideal_lem_246 hinv (SchemesCurvesDataNs.absDef_390 hinv d j) i
            (le_trans hi ih.1)]
        exact ih.2 i hi

private theorem schemes_curves_eq_of_ideal_lem_506 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : IdealSchemeStruct56.{u})
    (d : SchemesCurvesDataNs p I m E) (a b : ℕ) :
    SchemesCurvesDataNs.absDef_390 hinv d (a + b) =
      SchemesCurvesDataNs.absDef_390 hinv (SchemesCurvesDataNs.absDef_390 hinv d a) b := by
  induction b with
  | zero => rw [Nat.add_zero, SchemesCurvesDataNs.schemes_curves_eq_lem_2918]
  | succ b ih =>
      rw [← Nat.add_assoc, SchemesCurvesDataNs.schemes_curves_eq_lem_3658,
        SchemesCurvesDataNs.schemes_curves_eq_lem_3658, ih]

theorem schemes_curves_eq_of_ideal_lem_126 (hinv : IdealSchemeStruct56.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (n : ℕ)
    (hn : n ≤ idealDef_200 hinv p I m E) :
    (idealDef_186 hinv p I m E).obj n =
      (SchemesCurvesDataNs.absDef_390 hinv (idealSchemeDef_94 p I m E) n).obj
        (SchemesCurvesDataNs.absDef_390 hinv (idealSchemeDef_94 p I m E) n).length := by
  have hlen : (SchemesCurvesDataNs.absDef_390 hinv (idealSchemeDef_94 p I m E) n).length = n := by
    have h := schemes_curves_lt_of_ideal_lem_8 hinv (idealSchemeDef_94 p I m E) n
      (fun j hj => schemes_curves_prop_of_ideal_lem_186 hinv p I m E j (lt_of_lt_of_le hj hn))
    rw [schemes_curves_eq_zero_of_ideal_scheme_lem_2, Nat.zero_add] at h
    exact h
  rw [hlen]
  have hsplit : idealDef_200 hinv p I m E = n + (idealDef_200 hinv p I m E - n) := by
    omega
  rw [schemes_curves_eq_of_ideal_lem_492, hsplit, schemes_curves_eq_of_ideal_lem_506 hinv (idealSchemeDef_94 p I m E) n
    (idealDef_200 hinv p I m E - n)]
  exact (schemes_curves_le_of_ideal_lem_98 hinv
    (SchemesCurvesDataNs.absDef_390 hinv (idealSchemeDef_94 p I m E) n)
    (idealDef_200 hinv p I m E - n)).2 n (le_of_eq hlen.symm)

private theorem schemes_curves_eq_of_ideal_scheme_lem_608 {V W : Scheme.{u}} (h : V = W)
    (J : W.IdealSheafData) :
    (J.comap (eqToHom h)).comap (eqToHom h.symm) = J := by
  subst h
  simp

private theorem schemes_curves_prop_of_ideal_lem_298 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (hinv : IdealSchemeStruct56.{u}) (s : SchemesCurvesDataNs p I m E) (j : ℕ) :
    (SchemesCurvesDataNs.absDef_390 hinv s j).SchemesCurvesInvariantsNs
      (SchemesCurvesDataNs.absDef_390 hinv s (j + 1)) := by
  by_cases h : SchemesCurvesDataNs.IsIdealSuppExistsPred (SchemesCurvesDataNs.absDef_390 hinv s j)
  · rw [SchemesCurvesDataNs.schemes_curves_eq_lem_3658,
      SchemesCurvesDataNs.schemes_curves_eq_lem_936 hinv _ h]
    exact SchemesCurvesDataNs.schemes_curves_prop_lem_1130 _ _ hinv
  · have hs : SchemesCurvesDataNs.schemesCurvesDef_224 hinv (SchemesCurvesDataNs.absDef_390 hinv s j)
        = SchemesCurvesDataNs.absDef_390 hinv s j := by
      unfold SchemesCurvesDataNs.schemesCurvesDef_224
      rw [dif_neg h]
    rw [SchemesCurvesDataNs.schemes_curves_eq_lem_3658, hs]
    exact SchemesCurvesDataNs.SchemesCurvesInvariantsNs.core_arithmetic_eq_lem_114 _

private theorem schemes_curves_prop_of_ideal_lem_352 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (hinv : IdealSchemeStruct56.{u}) (s : SchemesCurvesDataNs p I m E) {i j : ℕ} (hij : i ≤ j) :
    (SchemesCurvesDataNs.absDef_390 hinv s i).SchemesCurvesInvariantsNs
      (SchemesCurvesDataNs.absDef_390 hinv s j) := by
  induction j with
  | zero =>
      obtain rfl : i = 0 := Nat.le_zero.mp hij
      exact SchemesCurvesDataNs.SchemesCurvesInvariantsNs.core_arithmetic_eq_lem_114 _
  | succ n ih =>
      rcases Nat.eq_or_lt_of_le hij with h | h
      · subst h
        exact SchemesCurvesDataNs.SchemesCurvesInvariantsNs.core_arithmetic_eq_lem_114 _
      · exact (ih (Nat.lt_succ_iff.mp h)).trans (schemes_curves_prop_of_ideal_lem_298 hinv s n)

private theorem schemes_curves_eq_of_ideal_lem_68 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (A B : SchemesCurvesDataNs p I m E) (n : ℕ) (hlen : A.length = n)
    (hpre : A.SchemesCurvesInvariantsNs B) (hobj : B.obj n = A.obj A.length) :
    B.ideal n = (A.ideal A.length).comap (eqToHom hobj) := by
  subst hlen
  rw [hpre.ideal_eq A.length le_rfl]
  exact (schemes_curves_eq_of_ideal_scheme_lem_608 (hpre.obj_eq A.length le_rfl) (B.ideal A.length)).symm

theorem schemes_curves_eq_of_ideal_lem_452 (hinv : IdealSchemeStruct56.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (n : ℕ)
    (hn : n ≤ idealDef_200 hinv p I m E) :
    (idealDef_186 hinv p I m E).ideal n =
      ((SchemesCurvesDataNs.absDef_390 hinv (idealSchemeDef_94 p I m E) n).ideal
          (SchemesCurvesDataNs.absDef_390 hinv (idealSchemeDef_94 p I m E) n).length).comap
        (eqToHom (schemes_curves_eq_of_ideal_lem_126 hinv p I m E n hn)) := by
  have core_arithmetic_exists_lem_630 : ∀ j < n, SchemesCurvesDataNs.IsIdealSuppExistsPred
      (SchemesCurvesDataNs.absDef_390 hinv (idealSchemeDef_94 p I m E) j) :=
    fun j hj => schemes_curves_prop_of_ideal_lem_186 hinv p I m E j (lt_of_lt_of_le hj hn)
  have hlen : (SchemesCurvesDataNs.absDef_390 hinv (idealSchemeDef_94 p I m E) n).length = n := by
    rw [schemes_curves_lt_of_ideal_lem_8 hinv (idealSchemeDef_94 p I m E) n core_arithmetic_exists_lem_630,
      schemes_curves_eq_zero_of_ideal_scheme_lem_2, Nat.zero_add]
  have hpre : (SchemesCurvesDataNs.absDef_390 hinv (idealSchemeDef_94 p I m E) n).SchemesCurvesInvariantsNs
      (idealDef_186 hinv p I m E) := by
    rw [schemes_curves_eq_of_ideal_lem_492]
    exact schemes_curves_prop_of_ideal_lem_352 hinv (idealSchemeDef_94 p I m E) hn
  exact schemes_curves_eq_of_ideal_lem_68
    (SchemesCurvesDataNs.absDef_390 hinv (idealSchemeDef_94 p I m E) n)
    (idealDef_186 hinv p I m E) n hlen hpre (schemes_curves_eq_of_ideal_lem_126 hinv p I m E n hn)

private theorem schemes_curves_eq_of_ideal_scheme_lem_822 {Y : Scheme.{u}} (q : Y = Y) (Z : Y.IdealSheafData) :
    Z.comap (eqToHom q) = Z := by
  simp

private theorem schemes_curves_eq_of_ideal_scheme_lem_142 {Y : Scheme.{u}} (q : Y = Y) (L : List Y.IdealSheafData) :
    List.map (fun D => D.comap (eqToHom q)) L = L := by
  induction L with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, ih, schemes_curves_eq_of_ideal_scheme_lem_822]

private theorem schemes_curves_eq_of_ideal_scheme_lem_900 {A B C : Scheme.{u}} (hAB : A = B) (hBC : B = C) (hAC : A = C)
    (D : C.IdealSheafData) :
    (D.comap (eqToHom hBC)).comap (eqToHom hAB) = D.comap (eqToHom hAC) := by
  cases hAB
  cases hBC
  simp only [schemes_curves_eq_of_ideal_scheme_lem_822]

private theorem ideal_eq_of_scheme_lem_98 {A B C : Scheme.{u}} (hAB : A = B) (hBC : B = C)
    (hAC : A = C) (L : List C.IdealSheafData) :
    List.map (fun D : B.IdealSheafData => D.comap (eqToHom hAB))
        (List.map (fun D : C.IdealSheafData => D.comap (eqToHom hBC)) L)
      = List.map (fun D : C.IdealSheafData => D.comap (eqToHom hAC)) L := by
  induction L with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ih, schemes_curves_eq_of_ideal_scheme_lem_900 hAB hBC hAC]

private theorem schemes_curves_eq_of_ideal_lem_176 (hinv : IdealSchemeStruct56.{u})
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : SchemesCurvesDataNs p I m E) (h : SchemesCurvesDataNs.IsIdealSuppExistsPred s) (i : ℕ) (hi : i ≤ s.length)
    (ho : (SchemesCurvesDataNs.schemesCurvesDef_224 hinv s).obj i = s.obj i) :
    (SchemesCurvesDataNs.schemesCurvesDef_224 hinv s).boundary i =
      List.map (fun D => D.comap (eqToHom ho)) (s.boundary i) := by
  have key : ∀ d : SchemesCurvesDataNs p I m E,
      d = s.schemesCurvesDef_40 (SchemesCurvesDataNs.schemesCurvesDef_772 s h) hinv →
      ∀ ho' : d.obj i = s.obj i,
        d.boundary i = List.map (fun D => D.comap (eqToHom ho')) (s.boundary i) := by
    rintro d rfl ho'
    refine Eq.trans
      (SchemesCurvesDataNs.schemes_curves_eq_lem_90 s (SchemesCurvesDataNs.schemesCurvesDef_772 s h) hinv i) ?_
    exact SchemesCurvesDataNs.schemes_curves_eq_lem_1628 s (SchemesCurvesDataNs.schemesCurvesDef_772 s h) hi
  exact key (SchemesCurvesDataNs.schemesCurvesDef_224 hinv s)
    (SchemesCurvesDataNs.schemes_curves_eq_lem_936 hinv s h) ho

private theorem schemes_curves_eq_of_ideal_lem_164 (hinv : IdealSchemeStruct56.{u})
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : SchemesCurvesDataNs p I m E) (i : ℕ) (hi : i ≤ s.length) (d : ℕ) :
    (∀ j < d, SchemesCurvesDataNs.IsIdealSuppExistsPred (SchemesCurvesDataNs.absDef_390 hinv s j)) →
      ∀ ho : (SchemesCurvesDataNs.absDef_390 hinv s d).obj i = s.obj i,
        (SchemesCurvesDataNs.absDef_390 hinv s d).boundary i =
          List.map (fun D => D.comap (eqToHom ho)) (s.boundary i) := by
  induction d with
  | zero =>
      intro _ ho
      exact (schemes_curves_eq_of_ideal_scheme_lem_142 ho (s.boundary i)).symm
  | succ d ih =>
      intro core_arithmetic_exists_lem_630 ho
      have h2 : SchemesCurvesDataNs.IsIdealSuppExistsPred (SchemesCurvesDataNs.absDef_390 hinv s d) :=
        core_arithmetic_exists_lem_630 d (Nat.lt_succ_self d)
      have hlen : (SchemesCurvesDataNs.absDef_390 hinv s d).length = s.length + d :=
        schemes_curves_lt_of_ideal_lem_8 hinv s d (fun j hj => core_arithmetic_exists_lem_630 j (Nat.lt_succ_of_lt hj))
      have hi' : i ≤ (SchemesCurvesDataNs.absDef_390 hinv s d).length := by omega
      have h_step_hyp_61848 : (SchemesCurvesDataNs.schemesCurvesDef_224 hinv
            (SchemesCurvesDataNs.absDef_390 hinv s d)).obj i
          = (SchemesCurvesDataNs.absDef_390 hinv s d).obj i :=
        schemes_curves_eq_of_ideal_lem_246 hinv (SchemesCurvesDataNs.absDef_390 hinv s d) i hi'
      have h_eq_hyp_634 : (SchemesCurvesDataNs.absDef_390 hinv s d).obj i = s.obj i :=
        Eq.trans h_step_hyp_61848.symm ho
      have h_eq_hyp_5526 := schemes_curves_eq_of_ideal_lem_176 hinv
        (SchemesCurvesDataNs.absDef_390 hinv s d) h2 i hi' h_step_hyp_61848
      have h_le_hyp_6356 := ih (fun j hj => core_arithmetic_exists_lem_630 j (Nat.lt_succ_of_lt hj)) h_eq_hyp_634
      exact Eq.trans h_eq_hyp_5526
        (Eq.trans (congrArg (List.map (fun D => D.comap (eqToHom h_step_hyp_61848))) h_le_hyp_6356)
          (ideal_eq_of_scheme_lem_98 h_step_hyp_61848 h_eq_hyp_634 ho (s.boundary i)))

private theorem schemes_curves_eq_of_ideal_lem_516
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (d t : SchemesCurvesDataNs p I m E) (n L : ℕ) (hL : L = n)
    (hb : ∀ ho : d.obj n = t.obj n,
      d.boundary n = List.map (fun D => D.comap (eqToHom ho)) (t.boundary n))
    (H : d.obj n = t.obj L) :
    d.boundary n = List.map (fun D => D.comap (eqToHom H)) (t.boundary L) := by
  subst hL
  exact hb H

theorem schemes_curves_eq_of_ideal_lem_430 (hinv : IdealSchemeStruct56.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (n : ℕ)
    (hn : n ≤ idealDef_200 hinv p I m E) :
    (idealDef_186 hinv p I m E).boundary n =
      List.map (fun D => D.comap (eqToHom (schemes_curves_eq_of_ideal_lem_126 hinv p I m E n hn)))
        ((SchemesCurvesDataNs.absDef_390 hinv (idealSchemeDef_94 p I m E) n).boundary
          (SchemesCurvesDataNs.absDef_390 hinv (idealSchemeDef_94 p I m E) n).length) := by
  have h_lt_hyp_2016 : ∀ j < n, SchemesCurvesDataNs.IsIdealSuppExistsPred
      (SchemesCurvesDataNs.absDef_390 hinv (idealSchemeDef_94 p I m E) j) :=
    fun j hj => schemes_curves_prop_of_ideal_lem_186 hinv p I m E j (lt_of_lt_of_le hj hn)
  have hlen : (SchemesCurvesDataNs.absDef_390 hinv (idealSchemeDef_94 p I m E) n).length = n := by
    rw [schemes_curves_lt_of_ideal_lem_8 hinv (idealSchemeDef_94 p I m E) n h_lt_hyp_2016,
      schemes_curves_eq_zero_of_ideal_scheme_lem_2, Nat.zero_add]
  have h1 : n + (idealDef_200 hinv p I m E - n) = idealDef_200 hinv p I m E := by omega
  have hseq : idealDef_186 hinv p I m E =
      SchemesCurvesDataNs.absDef_390 hinv
        (SchemesCurvesDataNs.absDef_390 hinv (idealSchemeDef_94 p I m E) n)
        (idealDef_200 hinv p I m E - n) := by
    have h2 : SchemesCurvesDataNs.absDef_390 hinv (idealSchemeDef_94 p I m E)
        (n + (idealDef_200 hinv p I m E - n))
        = SchemesCurvesDataNs.absDef_390 hinv
            (SchemesCurvesDataNs.absDef_390 hinv (idealSchemeDef_94 p I m E) n)
            (idealDef_200 hinv p I m E - n) :=
      schemes_curves_eq_of_ideal_lem_506 hinv (idealSchemeDef_94 p I m E) n (idealDef_200 hinv p I m E - n)
    rw [h1] at h2
    exact Eq.trans (schemes_curves_eq_of_ideal_lem_492 hinv p I m E) h2
  have h_lt_hyp_1812 : ∀ j < idealDef_200 hinv p I m E - n, SchemesCurvesDataNs.IsIdealSuppExistsPred
      (SchemesCurvesDataNs.absDef_390 hinv
        (SchemesCurvesDataNs.absDef_390 hinv (idealSchemeDef_94 p I m E) n) j) := by
    intro j hj
    have h3 : SchemesCurvesDataNs.absDef_390 hinv
        (SchemesCurvesDataNs.absDef_390 hinv (idealSchemeDef_94 p I m E) n) j
        = SchemesCurvesDataNs.absDef_390 hinv (idealSchemeDef_94 p I m E) (n + j) :=
      (schemes_curves_eq_of_ideal_lem_506 hinv (idealSchemeDef_94 p I m E) n j).symm
    rw [h3]
    exact schemes_curves_prop_of_ideal_lem_186 hinv p I m E (n + j) (by omega)
  have key : ∀ d : SchemesCurvesDataNs p I m E,
      d = SchemesCurvesDataNs.absDef_390 hinv
            (SchemesCurvesDataNs.absDef_390 hinv (idealSchemeDef_94 p I m E) n)
            (idealDef_200 hinv p I m E - n) →
      ∀ ho : d.obj n = (SchemesCurvesDataNs.absDef_390 hinv (idealSchemeDef_94 p I m E) n).obj n,
        d.boundary n = List.map (fun D => D.comap (eqToHom ho))
          ((SchemesCurvesDataNs.absDef_390 hinv (idealSchemeDef_94 p I m E) n).boundary n) := by
    rintro d rfl ho
    exact schemes_curves_eq_of_ideal_lem_164 hinv
      (SchemesCurvesDataNs.absDef_390 hinv (idealSchemeDef_94 p I m E) n) n (by omega)
      (idealDef_200 hinv p I m E - n) h_lt_hyp_1812 ho
  exact schemes_curves_eq_of_ideal_lem_516 (idealDef_186 hinv p I m E)
    (SchemesCurvesDataNs.absDef_390 hinv (idealSchemeDef_94 p I m E) n) n
    (SchemesCurvesDataNs.absDef_390 hinv (idealSchemeDef_94 p I m E) n).length hlen
    (key (idealDef_186 hinv p I m E) hseq) (schemes_curves_eq_of_ideal_lem_126 hinv p I m E n hn)

private theorem schemes_curves_eq_of_ideal_lem_426 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (s : SchemesCurvesDataNs p I m E)
    (t : SchemesCurvesDataNs (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : IdealSchemeStruct56.{u}) (i : ℕ) :
    (s.schemesCurvesDef_40 t hinv).center i = (s.schemesCurvesDef_854 t).center i :=
  rfl

private theorem schemes_curves_eq_of_ideal_lem_158 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : IdealSchemeStruct56.{u})
    (d : SchemesCurvesDataNs p I m E) (i : ℕ) (hi : i < d.length)
    (e : (SchemesCurvesDataNs.schemesCurvesDef_224 hinv d).obj i = d.obj i) :
    (SchemesCurvesDataNs.schemesCurvesDef_224 hinv d).center i = (d.center i).comap (eqToHom e) := by
  by_cases h : SchemesCurvesDataNs.IsIdealSuppExistsPred d
  · have key : ∀ D : SchemesCurvesDataNs p I m E,
        D = d.schemesCurvesDef_40 (SchemesCurvesDataNs.schemesCurvesDef_772 d h) hinv →
        ∀ coreArithmeticDef_430 : D.obj i = d.obj i, D.center i = (d.center i).comap (eqToHom coreArithmeticDef_430) := by
      rintro D rfl coreArithmeticDef_430
      refine Eq.trans
        (schemes_curves_eq_of_ideal_lem_426 d (SchemesCurvesDataNs.schemesCurvesDef_772 d h) hinv i) ?_
      exact SchemesCurvesDataNs.schemes_curves_eq_lem_1248 d (SchemesCurvesDataNs.schemesCurvesDef_772 d h) hi
    exact key (SchemesCurvesDataNs.schemesCurvesDef_224 hinv d)
      (SchemesCurvesDataNs.schemes_curves_eq_lem_936 hinv d h) e
  · have hs : SchemesCurvesDataNs.schemesCurvesDef_224 hinv d = d := by
      unfold SchemesCurvesDataNs.schemesCurvesDef_224
      rw [dif_neg h]
    have key : ∀ D : SchemesCurvesDataNs p I m E, D = d →
        ∀ coreArithmeticDef_430 : D.obj i = d.obj i, D.center i = (d.center i).comap (eqToHom coreArithmeticDef_430) := by
      rintro D rfl coreArithmeticDef_430
      exact (schemes_curves_eq_of_ideal_scheme_lem_822 coreArithmeticDef_430 _).symm
    exact key (SchemesCurvesDataNs.schemesCurvesDef_224 hinv d) hs e

private theorem schemes_curves_eq_of_ideal_lem_296 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : IdealSchemeStruct56.{u})
    (d : SchemesCurvesDataNs p I m E) (i : ℕ) (hi : i < d.length) (j : ℕ) :
    ∀ e : (SchemesCurvesDataNs.absDef_390 hinv d j).obj i = d.obj i,
      (SchemesCurvesDataNs.absDef_390 hinv d j).center i = (d.center i).comap (eqToHom e) := by
  induction j with
  | zero =>
      intro e
      exact (schemes_curves_eq_of_ideal_scheme_lem_822 e (d.center i)).symm
  | succ j ih =>
      intro e
      have e2 : (SchemesCurvesDataNs.absDef_390 hinv d j).obj i = d.obj i :=
        (schemes_curves_le_of_ideal_lem_98 hinv d j).2 i (le_of_lt hi)
      have hij : i < (SchemesCurvesDataNs.absDef_390 hinv d j).length :=
        lt_of_lt_of_le hi (schemes_curves_le_of_ideal_lem_98 hinv d j).1
      have e1 : (SchemesCurvesDataNs.schemesCurvesDef_224 hinv
            (SchemesCurvesDataNs.absDef_390 hinv d j)).obj i
          = (SchemesCurvesDataNs.absDef_390 hinv d j).obj i :=
        schemes_curves_eq_of_ideal_lem_246 hinv (SchemesCurvesDataNs.absDef_390 hinv d j) i (le_of_lt hij)
      refine Eq.trans
        (schemes_curves_eq_of_ideal_lem_158 hinv (SchemesCurvesDataNs.absDef_390 hinv d j) i hij e1) ?_
      rw [ih e2]
      exact schemes_curves_eq_of_ideal_scheme_lem_900 e1 e2 e (d.center i)

private theorem schemes_curves_eq_of_ideal_lem_40 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : IdealSchemeStruct56.{u})
    (d : SchemesCurvesDataNs p I m E) (h : SchemesCurvesDataNs.IsIdealSuppExistsPred d) (i : ℕ) (hi : i = d.length)
    (e : (SchemesCurvesDataNs.schemesCurvesDef_224 hinv d).obj i = d.obj d.length) :
    (SchemesCurvesDataNs.schemesCurvesDef_224 hinv d).center i =
      (SchemesCurvesDataNs.idealDef_252 d).comap (eqToHom e) := by
  subst hi
  have key : ∀ D : SchemesCurvesDataNs p I m E,
      D = d.schemesCurvesDef_40 (SchemesCurvesDataNs.schemesCurvesDef_772 d h) hinv →
      ∀ coreArithmeticDef_430 : D.obj d.length = d.obj d.length,
        D.center d.length = (SchemesCurvesDataNs.idealDef_252 d).comap (eqToHom coreArithmeticDef_430) := by
    rintro D rfl coreArithmeticDef_430
    have hc : (d.schemesCurvesDef_854 (SchemesCurvesDataNs.schemesCurvesDef_772 d h)).obj d.length
        = d.obj d.length :=
      SchemesCurvesDataNs.schemes_curves_eq_lem_2416 d (SchemesCurvesDataNs.schemesCurvesDef_772 d h) (le_refl d.length)
    have matrix_linear_eq_lem_9940 : (d.schemesCurvesDef_854 (SchemesCurvesDataNs.schemesCurvesDef_772 d h)).obj d.length
        = (SchemesCurvesDataNs.schemesCurvesDef_772 d h).obj 0 :=
      hc.trans (SchemesCurvesDataNs.schemes_curves_eq_lem_3438 d h).symm
    have s1 : (d.schemesCurvesDef_40 (SchemesCurvesDataNs.schemesCurvesDef_772 d h) hinv).center d.length
        = (((SchemesCurvesDataNs.schemesCurvesDef_772 d h).center 0).comap
            (SchemesCurvesDataNs.schemesCurvesDef_772 d h).isoZero.inv).comap (eqToHom hc) :=
      SchemesCurvesDataNs.schemes_curves_eq_lem_3292 d (SchemesCurvesDataNs.schemesCurvesDef_772 d h)
    have s2 : (((SchemesCurvesDataNs.schemesCurvesDef_772 d h).center 0).comap
            (SchemesCurvesDataNs.schemesCurvesDef_772 d h).isoZero.inv).comap (eqToHom hc)
        = (((SchemesCurvesDataNs.schemesCurvesDef_772 d h).center 0).comap
            (eqToHom (SchemesCurvesDataNs.schemes_curves_eq_lem_3438 d h).symm)).comap (eqToHom hc) := by
      rw [SchemesCurvesDataNs.schemes_curves_eq_lem_1432]
    have witt_subspace_eq_lem_2272 : (((SchemesCurvesDataNs.schemesCurvesDef_772 d h).center 0).comap
                 (eqToHom (SchemesCurvesDataNs.schemes_curves_eq_lem_3438 d h).symm)).comap (eqToHom hc)
        = ((SchemesCurvesDataNs.schemesCurvesDef_772 d h).center 0).comap (eqToHom matrix_linear_eq_lem_9940) :=
      schemes_curves_eq_of_ideal_scheme_lem_900 hc (SchemesCurvesDataNs.schemes_curves_eq_lem_3438 d h).symm matrix_linear_eq_lem_9940
        ((SchemesCurvesDataNs.schemesCurvesDef_772 d h).center 0)
    have witt_subspace_eq_lem_3180 : ((SchemesCurvesDataNs.schemesCurvesDef_772 d h).center 0).comap (eqToHom matrix_linear_eq_lem_9940)
        = (SchemesCurvesDataNs.idealDef_252 d).comap (eqToHom coreArithmeticDef_430) := by
      rw [SchemesCurvesDataNs.schemes_curves_eq_lem_292]
      rfl
    exact s1.trans (s2.trans (witt_subspace_eq_lem_2272.trans witt_subspace_eq_lem_3180))
  exact key (SchemesCurvesDataNs.schemesCurvesDef_224 hinv d)
    (SchemesCurvesDataNs.schemes_curves_eq_lem_936 hinv d h) e

private theorem schemes_curves_eq_of_ideal_lem_380 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : IdealSchemeStruct56.{u})
    (d : SchemesCurvesDataNs p I m E) (n : ℕ) (hlen : d.length = n)
    (h : SchemesCurvesDataNs.IsIdealSuppExistsPred d) (r : ℕ) (D : SchemesCurvesDataNs p I m E)
    (hD : D = SchemesCurvesDataNs.absDef_390 hinv (SchemesCurvesDataNs.schemesCurvesDef_224 hinv d) r)
    (coreArithmeticDef_430 : D.obj n = d.obj d.length) :
    D.center n = (SchemesCurvesDataNs.idealDef_252 d).comap (eqToHom coreArithmeticDef_430) := by
  subst hD
  have val_fld_1682 : (SchemesCurvesDataNs.schemesCurvesDef_224 hinv d).length = n + 1 := by
    rw [SchemesCurvesDataNs.schemes_curves_eq_lem_256 hinv d h, hlen]
  have hn1 : n < (SchemesCurvesDataNs.schemesCurvesDef_224 hinv d).length := by omega
  have e1 : (SchemesCurvesDataNs.absDef_390 hinv
        (SchemesCurvesDataNs.schemesCurvesDef_224 hinv d) r).obj n
      = (SchemesCurvesDataNs.schemesCurvesDef_224 hinv d).obj n :=
    (schemes_curves_le_of_ideal_lem_98 hinv (SchemesCurvesDataNs.schemesCurvesDef_224 hinv d) r).2 n
      (le_of_lt hn1)
  have h_eq_hyp_6828 : (SchemesCurvesDataNs.schemesCurvesDef_224 hinv d).obj n = d.obj d.length :=
    (schemes_curves_eq_of_ideal_lem_246 hinv d n (le_of_eq hlen.symm)).trans (congrArg d.obj hlen.symm)
  rw [schemes_curves_eq_of_ideal_lem_296 hinv (SchemesCurvesDataNs.schemesCurvesDef_224 hinv d) n hn1 r e1,
    schemes_curves_eq_of_ideal_lem_40 hinv d h n hlen.symm h_eq_hyp_6828]
  exact schemes_curves_eq_of_ideal_scheme_lem_900 e1 h_eq_hyp_6828 coreArithmeticDef_430 (SchemesCurvesDataNs.idealDef_252 d)

theorem schemes_curves_eq_of_ideal_lem_454 (hinv : IdealSchemeStruct56.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (n : ℕ)
    (hn : n < idealDef_200 hinv p I m E) :
    (idealDef_186 hinv p I m E).center n =
      (SchemesCurvesDataNs.idealDef_252
          (SchemesCurvesDataNs.absDef_390 hinv (idealSchemeDef_94 p I m E) n)).comap
        (eqToHom (schemes_curves_eq_of_ideal_lem_126 hinv p I m E n (Nat.le_of_lt hn))) := by
  have hlen : (SchemesCurvesDataNs.absDef_390 hinv (idealSchemeDef_94 p I m E) n).length = n := by
    have h := schemes_curves_lt_of_ideal_lem_8 hinv (idealSchemeDef_94 p I m E) n
      (fun j hj => schemes_curves_prop_of_ideal_lem_186 hinv p I m E j (lt_trans hj hn))
    rw [schemes_curves_eq_zero_of_ideal_scheme_lem_2, Nat.zero_add] at h
    exact h
  have core_arithmetic_exists_lem_630 : SchemesCurvesDataNs.IsIdealSuppExistsPred
      (SchemesCurvesDataNs.absDef_390 hinv (idealSchemeDef_94 p I m E) n) :=
    schemes_curves_prop_of_ideal_lem_186 hinv p I m E n hn
  have hsplit : idealDef_200 hinv p I m E
      = (n + 1) + (idealDef_200 hinv p I m E - (n + 1)) := by
    omega
  have h1 : SchemesCurvesDataNs.absDef_390 hinv (idealSchemeDef_94 p I m E)
        (idealDef_200 hinv p I m E)
      = SchemesCurvesDataNs.absDef_390 hinv (idealSchemeDef_94 p I m E)
          ((n + 1) + (idealDef_200 hinv p I m E - (n + 1))) := by
    rw [← hsplit]
  have hseq : idealDef_186 hinv p I m E =
      SchemesCurvesDataNs.absDef_390 hinv
        (SchemesCurvesDataNs.schemesCurvesDef_224 hinv
          (SchemesCurvesDataNs.absDef_390 hinv (idealSchemeDef_94 p I m E) n))
        (idealDef_200 hinv p I m E - (n + 1)) := by
    rw [schemes_curves_eq_of_ideal_lem_492, h1,
      schemes_curves_eq_of_ideal_lem_506 hinv (idealSchemeDef_94 p I m E) (n + 1)
        (idealDef_200 hinv p I m E - (n + 1)),
      SchemesCurvesDataNs.schemes_curves_eq_lem_3658]
  exact schemes_curves_eq_of_ideal_lem_380 hinv
    (SchemesCurvesDataNs.absDef_390 hinv (idealSchemeDef_94 p I m E) n) n
    hlen core_arithmetic_exists_lem_630 (idealDef_200 hinv p I m E - (n + 1)) (idealDef_186 hinv p I m E) hseq
    (schemes_curves_eq_of_ideal_lem_126 hinv p I m E n (Nat.le_of_lt hn))

end h_step_hyp_35532

namespace SchemesCurvesDataNs

section CoreArithmeticNs872

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def absDef_308 (hinv : IdealSchemeStruct56.{u}) (s : SchemesCurvesDataNs p I m E) : ℕ :=
  sInf {n : ℕ | IsIdealSchemeEqPred4 hinv s n}

theorem abs_eq_lem_930 (hinv : IdealSchemeStruct56.{u}) (s : SchemesCurvesDataNs p I m E) :
    absDef_308 hinv s = sInf {n : ℕ | IsIdealSchemeEqPred4 hinv s n} :=
  rfl

def schemesCurvesDef_266 (hinv : IdealSchemeStruct56.{u}) (s : SchemesCurvesDataNs p I m E) :
    SchemesCurvesDataNs p I m E :=
  absDef_390 hinv s (absDef_308 hinv s)

theorem schemes_curves_eq_lem_3448 (hinv : IdealSchemeStruct56.{u}) (s : SchemesCurvesDataNs p I m E) :
    schemesCurvesDef_266 hinv s = absDef_390 hinv s (absDef_308 hinv s) :=
  rfl

theorem schemes_curves_not_lem_8 (s : SchemesCurvesDataNs p I m E)
    (h : idealDef_252 s = ⊤) : ¬ IsIdealSuppExistsPred s :=
  fun hs => hs.1 h

theorem schemes_curves_eq_zero_lem_14 (hinv : IdealSchemeStruct56.{u})
    (s : SchemesCurvesDataNs p I m E) (h : ¬ IsIdealSuppExistsPred s) : absDef_308 hinv s = 0 := by
  have h0 : IsIdealSchemeEqPred4 hinv s 0 := (schemes_curves_iff_lem_44 hinv s 0).mpr h
  show sInf {n : ℕ | IsIdealSchemeEqPred4 hinv s n} = 0
  exact Nat.le_zero.mp (Nat.sInf_le h0)

theorem schemes_curves_eq_lem_2482 (hinv : IdealSchemeStruct56.{u})
    (s : SchemesCurvesDataNs p I m E) (h : ¬ IsIdealSuppExistsPred s) : schemesCurvesDef_266 hinv s = s := by
  have h0 : absDef_308 hinv s = 0 := schemes_curves_eq_zero_lem_14 hinv s h
  show absDef_390 hinv s (absDef_308 hinv s) = s
  rw [h0, schemes_curves_eq_lem_2918]

theorem schemes_curves_eq_lem_488 (hinv : IdealSchemeStruct56.{u})
    (s : SchemesCurvesDataNs p I m E) (h : idealDef_252 s = ⊤) : schemesCurvesDef_266 hinv s = s :=
  schemes_curves_eq_lem_2482 hinv s (schemes_curves_not_lem_8 s h)

private theorem schemes_curves_eq_lem_1174 (hinv : IdealSchemeStruct56.{u})
    (s : SchemesCurvesDataNs p I m E) (j : ℕ) :
    absDef_390 hinv (schemesCurvesDef_224 hinv s) j = absDef_390 hinv s (j + 1) := by
  induction j with
  | zero =>
      show schemesCurvesDef_224 hinv s = absDef_390 hinv s (0 + 1)
      rw [schemes_curves_eq_lem_3658, schemes_curves_eq_lem_2918]
  | succ j ih =>
      have h1 : absDef_390 hinv (schemesCurvesDef_224 hinv s) (j + 1)
          = schemesCurvesDef_224 hinv (absDef_390 hinv (schemesCurvesDef_224 hinv s) j) :=
        schemes_curves_eq_lem_3658 hinv (schemesCurvesDef_224 hinv s) j
      have h2 : absDef_390 hinv s (j + 1 + 1)
          = schemesCurvesDef_224 hinv (absDef_390 hinv s (j + 1)) :=
        schemes_curves_eq_lem_3658 hinv s (j + 1)
      rw [h1, h2, ih]

private theorem schemes_curves_iff_lem_48 (hinv : IdealSchemeStruct56.{u})
    (s : SchemesCurvesDataNs p I m E) (j : ℕ) :
    IsIdealSchemeEqPred4 hinv (schemesCurvesDef_224 hinv s) j ↔ IsIdealSchemeEqPred4 hinv s (j + 1) := by
  have e1 : absDef_390 hinv (schemesCurvesDef_224 hinv s) (j + 1)
      = absDef_390 hinv s (j + 1 + 1) :=
    schemes_curves_eq_lem_1174 hinv s (j + 1)
  have e2 : absDef_390 hinv (schemesCurvesDef_224 hinv s) j
      = absDef_390 hinv s (j + 1) := schemes_curves_eq_lem_1174 hinv s j
  show (absDef_390 hinv (schemesCurvesDef_224 hinv s) (j + 1)).length
      = (absDef_390 hinv (schemesCurvesDef_224 hinv s) j).length ↔
    (absDef_390 hinv s (j + 1 + 1)).length = (absDef_390 hinv s (j + 1)).length
  rw [e1, e2]

theorem schemes_curves_eq_lem_3868 (hinv : IdealSchemeStruct56.{u}) (s : SchemesCurvesDataNs p I m E)
    (h : IsIdealSuppExistsPred s) (hex : ∃ n : ℕ, IsIdealSchemeEqPred4 hinv s n) :
    schemesCurvesDef_266 hinv s = schemesCurvesDef_266 hinv (schemesCurvesDef_224 hinv s) := by
  have hmem : IsIdealSchemeEqPred4 hinv s (absDef_308 hinv s) := Nat.sInf_mem hex
  have coeff_ne_zero_of_val_lem : absDef_308 hinv s ≠ 0 := by
    intro h0
    have h1 : ¬ IsIdealSuppExistsPred (absDef_390 hinv s (absDef_308 hinv s)) :=
      (schemes_curves_iff_lem_44 hinv s (absDef_308 hinv s)).mp hmem
    rw [h0] at h1
    exact h1 h
  have hN : absDef_308 hinv s = (absDef_308 hinv s - 1) + 1 := by omega
  have h_mem_hyp_2002 : IsIdealSchemeEqPred4 hinv s ((absDef_308 hinv s - 1) + 1) := by
    rw [← hN]
    exact hmem
  have h_step_hyp_32506 : IsIdealSchemeEqPred4 hinv (schemesCurvesDef_224 hinv s) (absDef_308 hinv s - 1) :=
    (schemes_curves_iff_lem_48 hinv s (absDef_308 hinv s - 1)).mpr h_mem_hyp_2002
  have h_val_hyp_138 : absDef_308 hinv (schemesCurvesDef_224 hinv s) ≤ absDef_308 hinv s - 1 :=
    Nat.sInf_le h_step_hyp_32506
  have h_exists_hyp_24 : ∃ j : ℕ, IsIdealSchemeEqPred4 hinv (schemesCurvesDef_224 hinv s) j :=
    ⟨absDef_308 hinv s - 1, h_step_hyp_32506⟩
  have h_mem_hyp_668 : IsIdealSchemeEqPred4 hinv (schemesCurvesDef_224 hinv s) (absDef_308 hinv (schemesCurvesDef_224 hinv s)) :=
    Nat.sInf_mem h_exists_hyp_24
  have h_step_hyp_13738 : IsIdealSchemeEqPred4 hinv s (absDef_308 hinv (schemesCurvesDef_224 hinv s) + 1) :=
    (schemes_curves_iff_lem_48 hinv s (absDef_308 hinv (schemesCurvesDef_224 hinv s))).mp
      h_mem_hyp_668
  have h_sum_hyp_116 : absDef_308 hinv s ≤ absDef_308 hinv (schemesCurvesDef_224 hinv s) + 1 :=
    Nat.sInf_le h_step_hyp_13738
  have h_zmod_eq_hyp_14 : absDef_308 hinv (schemesCurvesDef_224 hinv s) = absDef_308 hinv s - 1 := by omega
  show absDef_390 hinv s (absDef_308 hinv s)
      = absDef_390 hinv (schemesCurvesDef_224 hinv s) (absDef_308 hinv (schemesCurvesDef_224 hinv s))
  rw [h_zmod_eq_hyp_14, schemes_curves_eq_lem_1174 hinv s (absDef_308 hinv s - 1), ← hN]

theorem schemes_curves_eq_lem_2718 (hinv : IdealSchemeStruct56.{u}) (s : SchemesCurvesDataNs p I m E)
    (h : IsIdealSuppExistsPred s) (hex : ∃ n : ℕ, IsIdealSchemeEqPred4 hinv s n) :
    schemesCurvesDef_266 hinv s = schemesCurvesDef_266 hinv (s.schemesCurvesDef_40 (schemesCurvesDef_772 s h) hinv) := by
  rw [← schemes_curves_eq_lem_936 hinv s h]
  exact schemes_curves_eq_lem_3868 hinv s h hex

theorem schemes_curves_prop_lem_1488 (hinv : IdealSchemeStruct56.{u}) (s : SchemesCurvesDataNs p I m E) :
    s.SchemesCurvesInvariantsNs (schemesCurvesDef_266 hinv s) := by
  rw [schemes_curves_eq_lem_3448]
  have h := schemes_curves_prop_of_ideal_lem_352 hinv s (Nat.zero_le (absDef_308 hinv s))
  rwa [schemes_curves_eq_lem_2918] at h

end CoreArithmeticNs872

end SchemesCurvesDataNs

section h_step_hyp_42114

variable {k : Type u} [Field k] {X : Scheme.{u}}

theorem schemes_curves_eq_of_ideal_lem_32 (hinv : IdealSchemeStruct56.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    idealDef_200 hinv p I m E =
      SchemesCurvesDataNs.absDef_308 hinv (idealSchemeDef_94 p I m E) :=
  rfl

theorem schemes_curves_eq_of_ideal_lem_460 (hinv : IdealSchemeStruct56.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    idealDef_186 hinv p I m E =
      SchemesCurvesDataNs.schemesCurvesDef_266 hinv (idealSchemeDef_94 p I m E) :=
  rfl

theorem schemes_curves_eq_of_ideal_lem_226 (hinv : IdealSchemeStruct56.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData)
    (h : SchemesCurvesDataNs.IsIdealSuppExistsPred (idealSchemeDef_94 p I m E))
    (hex : ∃ n : ℕ, SchemesCurvesDataNs.IsIdealSchemeEqPred4 hinv (idealSchemeDef_94 p I m E) n) :
    idealDef_186 hinv p I m E =
      SchemesCurvesDataNs.schemesCurvesDef_266 hinv
        ((idealSchemeDef_94 p I m E).schemesCurvesDef_40
          (SchemesCurvesDataNs.schemesCurvesDef_772 (idealSchemeDef_94 p I m E) h) hinv) := by
  rw [schemes_curves_eq_of_ideal_lem_460]
  exact SchemesCurvesDataNs.schemes_curves_eq_lem_2718 hinv (idealSchemeDef_94 p I m E) h hex

theorem schemes_curves_eq_of_ideal_lem_140 (hinv : IdealSchemeStruct56.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData)
    (h : ¬ SchemesCurvesDataNs.IsIdealSuppExistsPred (idealSchemeDef_94 p I m E)) :
    idealDef_186 hinv p I m E = idealSchemeDef_94 p I m E := by
  rw [schemes_curves_eq_of_ideal_lem_460]
  exact SchemesCurvesDataNs.schemes_curves_eq_lem_2482 hinv (idealSchemeDef_94 p I m E) h

theorem schemes_curves_eq_of_ideal_lem_262 (hinv : IdealSchemeStruct56.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData)
    (h : SchemesCurvesDataNs.idealDef_252 (idealSchemeDef_94 p I m E) = ⊤) :
    idealDef_186 hinv p I m E = idealSchemeDef_94 p I m E :=
  schemes_curves_eq_of_ideal_lem_140 hinv p I m E
    (SchemesCurvesDataNs.schemes_curves_not_lem_8 (idealSchemeDef_94 p I m E) h)

end h_step_hyp_42114

end SchemesCurvesNs936

end
