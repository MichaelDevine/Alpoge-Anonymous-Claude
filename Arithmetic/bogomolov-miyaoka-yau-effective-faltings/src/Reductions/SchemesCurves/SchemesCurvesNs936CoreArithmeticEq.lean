import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

theorem SchemesCurvesNs742.core_arithmetic_eq_lem_216 {A A' B B' : Scheme.{u}} {π : A ⟶ B} {J : B.IdealSheafData}
    (h : SchemesCurvesNs742 π J) (hA : A = A') (hB : B = B') :
    SchemesCurvesNs742 (eqToHom hA.symm ≫ π ≫ eqToHom hB) (J.comap (eqToHom hB.symm)) := by
  subst hA
  subst hB
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id] using h

namespace SchemesCurvesNs430

variable {X : Scheme.{u}}

theorem convex_measure_eq_of_closed_lem_2 (d : SchemesCurvesNs430 X) {n n' : ℕ} (h : n = n') :
    proj d n = eqToHom (congrArg d.obj h) ≫ proj d n' := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

variable (s : SchemesCurvesNs430 X) (t : SchemesCurvesNs430 (s.obj s.length))

def IsSchemeLePred6 (i : ℕ) : Scheme.{u} :=
  if i ≤ s.length then s.obj i else t.obj (i - s.length)

theorem schemes_curves_lt_lem_146 {i : ℕ} (h : i ≤ s.length) : IsSchemeLePred6 s t i = s.obj i := if_pos h

theorem schemes_curves_eq_lem_588 {i : ℕ} (h : s.length < i) :
    IsSchemeLePred6 s t i = t.obj (i - s.length) := if_neg (not_le.2 h)

theorem schemes_curves_lt_lem_82 : IsSchemeLePred6 s t 0 = s.obj 0 := schemes_curves_lt_lem_146 s t (Nat.zero_le _)

theorem schemes_curves_eq_lem_1840 {i : ℕ} (h : i < s.length) :
    IsSchemeLePred6 s t (i + 1) = s.obj (i + 1) :=
  schemes_curves_lt_lem_146 s t (by omega)

theorem schemes_curves_eq_lem_600 {i : ℕ} (h : i = s.length) : IsSchemeLePred6 s t i = s.obj s.length := by
  subst h
  exact schemes_curves_lt_lem_146 s t le_rfl

theorem schemes_curves_eq_lem_2932 {i : ℕ} (h : i = s.length) :
    IsSchemeLePred6 s t (i + 1) = t.obj 1 := by
  subst h
  have h2 : s.length + 1 - s.length = 1 := by omega
  rw [schemes_curves_eq_lem_588 s t (by omega), h2]

theorem schemes_curves_eq_lem_1332 {i : ℕ} (h : s.length < i) :
    IsSchemeLePred6 s t (i + 1) = t.obj (i - s.length + 1) := by
  have h2 : i + 1 - s.length = i - s.length + 1 := by omega
  rw [schemes_curves_eq_lem_588 s t (by omega), h2]

def IsIdealLtPred6 (i : ℕ) : IsSchemeLePred6 s t (i + 1) ⟶ IsSchemeLePred6 s t i :=
  if h : i < s.length then
    eqToHom (schemes_curves_eq_lem_1840 s t h) ≫ s.map i ≫ eqToHom (schemes_curves_lt_lem_146 s t (le_of_lt h)).symm
  else if h2 : s.length < i then
    eqToHom (schemes_curves_eq_lem_1332 s t h2) ≫ t.map (i - s.length) ≫
      eqToHom (schemes_curves_eq_lem_588 s t h2).symm
  else
    eqToHom (schemes_curves_eq_lem_2932 s t (by omega)) ≫ t.map 0 ≫ t.isoZero.hom ≫
      eqToHom (schemes_curves_eq_lem_600 s t (by omega)).symm

def IsIdealLtPred (i : ℕ) : (IsSchemeLePred6 s t i).IdealSheafData :=
  if h : i < s.length then (s.center i).comap (eqToHom (schemes_curves_lt_lem_146 s t (le_of_lt h)))
  else if h2 : s.length < i then (t.center (i - s.length)).comap (eqToHom (schemes_curves_eq_lem_588 s t h2))
  else ((t.center 0).comap t.isoZero.inv).comap (eqToHom (schemes_curves_eq_lem_600 s t (by omega)))

theorem schemes_curves_prop_lem_796 (i : ℕ) (hi : i < s.length + t.length) :
    SchemesCurvesNs742 (IsIdealLtPred6 s t i) (IsIdealLtPred s t i) := by
  rcases lt_trichotomy i s.length with h | h | h
  · have mvpoly_poly_coeff_eq_lem_106 : IsIdealLtPred6 s t i =
        eqToHom (schemes_curves_eq_lem_1840 s t h) ≫ s.map i ≫
          eqToHom (schemes_curves_lt_lem_146 s t (le_of_lt h)).symm := dif_pos h
    have prop_fld_860 : IsIdealLtPred s t i =
        (s.center i).comap (eqToHom (schemes_curves_lt_lem_146 s t (le_of_lt h))) := dif_pos h
    rw [mvpoly_poly_coeff_eq_lem_106, prop_fld_860]
    exact SchemesCurvesNs742.core_arithmetic_eq_lem_216 (s.prop_fld_1030 i h) (schemes_curves_eq_lem_1840 s t h).symm
      (schemes_curves_lt_lem_146 s t (le_of_lt h)).symm
  · subst h
    have ht : 0 < t.length := by omega
    have mvpoly_poly_coeff_eq_lem_106 : IsIdealLtPred6 s t s.length =
        eqToHom (schemes_curves_eq_lem_2932 s t (rfl : s.length = s.length)) ≫ t.map 0 ≫
          t.isoZero.hom ≫
            eqToHom (schemes_curves_eq_lem_600 s t (rfl : s.length = s.length)).symm :=
      (dif_neg (lt_irrefl s.length)).trans (dif_neg (lt_irrefl s.length))
    have prop_fld_860 : IsIdealLtPred s t s.length =
        ((t.center 0).comap t.isoZero.inv).comap
          (eqToHom (schemes_curves_eq_lem_600 s t (rfl : s.length = s.length))) :=
      (dif_neg (lt_irrefl s.length)).trans (dif_neg (lt_irrefl s.length))
    rw [mvpoly_poly_coeff_eq_lem_106, prop_fld_860, ← Category.assoc (t.map 0) t.isoZero.hom]
    exact SchemesCurvesNs742.core_arithmetic_eq_lem_216 (SchemesCurvesNs742.schemes_curves_prop_of_ideal_scheme_lem_250 (t.prop_fld_1030 0 ht) t.isoZero)
      (schemes_curves_eq_lem_2932 s t (rfl : s.length = s.length)).symm
      (schemes_curves_eq_lem_600 s t (rfl : s.length = s.length)).symm
  · have hlt : i - s.length < t.length := by omega
    have mvpoly_poly_coeff_eq_lem_106 : IsIdealLtPred6 s t i =
        eqToHom (schemes_curves_eq_lem_1332 s t h) ≫             t.map (i - s.length) ≫
          eqToHom (schemes_curves_eq_lem_588 s t h).symm :=
      (dif_neg (not_lt.2 (le_of_lt h))).trans (dif_pos h)
    have prop_fld_860 : IsIdealLtPred s t i =
        (t.center (i - s.length)).comap (eqToHom (schemes_curves_eq_lem_588 s t h)) :=
      (dif_neg (not_lt.2 (le_of_lt h))).trans (dif_pos h)
    rw [mvpoly_poly_coeff_eq_lem_106, prop_fld_860]
    exact SchemesCurvesNs742.core_arithmetic_eq_lem_216 (t.prop_fld_1030 (i - s.length) hlt)
      (schemes_curves_eq_lem_1332 s t h).symm (schemes_curves_eq_lem_588           s t h).symm

def schemesCurvesDef_40 : SchemesCurvesNs430 X where
  length := s.length + t.length
  obj := IsSchemeLePred6 s t
  map := IsIdealLtPred6 s t
  isoZero := eqToIso (schemes_curves_lt_lem_82 s t) ≪≫ s.isoZero
  center := IsIdealLtPred s t
  prop_fld_1030 := fun i hi => schemes_curves_prop_lem_796 s t i hi

@[simp]
theorem schemes_curves_le_lem_390 : (s.schemesCurvesDef_40 t).length = s.length + t.length := rfl

theorem schemes_curves_lt_lem_2 {i : ℕ} (h : i ≤ s.length) : (s.schemesCurvesDef_40 t).obj i = s.obj i :=
  schemes_curves_lt_lem_146 s t h

theorem schemes_curves_eq_lem_602 {i : ℕ} (h : s.length < i) :
    (s.schemesCurvesDef_40 t).obj i = t.obj (i - s.length) :=
  schemes_curves_eq_lem_588 s t h

theorem schemes_curves_lt_lem_122 : (s.schemesCurvesDef_40 t).obj 0 = s.obj 0 := schemes_curves_lt_lem_82 s t

theorem schemes_curves_eq_lem_2320 {i : ℕ} (h : i < s.length) :
    (s.schemesCurvesDef_40 t).obj (i + 1) = s.obj (i + 1) :=
  schemes_curves_eq_lem_1840 s t h

theorem schemes_curves_eq_lem_3232 {i : ℕ} (h : s.length < i) :
    (s.schemesCurvesDef_40 t).obj (i + 1) = t.obj (i - s.length + 1) :=
  schemes_curves_eq_lem_1332 s t h

theorem schemes_curves_lt_lem_132 : (s.schemesCurvesDef_40 t).obj (s.length + 1) = t.obj 1 :=
  schemes_curves_eq_lem_2932 s t rfl

theorem schemes_curves_eq_lem_2702 (h : 0 < t.length) :
    (s.schemesCurvesDef_40 t).obj (s.length + t.length) = t.obj t.length := by
  have h2 : s.length + t.length - s.length = t.length := by omega
  show IsSchemeLePred6 s t (s.length + t.length) = t.obj t.length
  rw [schemes_curves_eq_lem_588 s t (by omega), h2]

theorem schemes_curves_eq_lem_1212 :
    (s.schemesCurvesDef_40 t).isoZero.hom = eqToHom (schemes_curves_lt_lem_122 s t) ≫ s.isoZero.hom := rfl

theorem schemes_curves_eq_lem_240 {i : ℕ} (h : i < s.length) :
    (s.schemesCurvesDef_40 t).map i =
      eqToHom (schemes_curves_eq_lem_2320 s t h) ≫ s.map i ≫
        eqToHom (schemes_curves_lt_lem_2 s t (le_of_lt h)).symm := by
  exact dif_pos h

theorem schemes_curves_eq_lem_3992 {i : ℕ} (h : s.length < i) :
    (s.schemesCurvesDef_40 t).map i =
      eqToHom (schemes_curves_eq_lem_3232 s t h) ≫ t.map (i - s.length) ≫
        eqToHom (schemes_curves_eq_lem_602 s t h).symm := by
  exact (dif_neg (not_lt.2 (le_of_lt h))).trans (dif_pos h)

theorem schemes_curves_eq_lem_378 :
    (s.schemesCurvesDef_40 t).map s.length =
      eqToHom (schemes_curves_lt_lem_132 s t) ≫ t.map 0 ≫ t.isoZero.hom ≫
        eqToHom (schemes_curves_lt_lem_2 s t (le_refl s.length)).symm := by
  exact (dif_neg (lt_irrefl s.length)).trans (dif_neg (lt_irrefl s.length))

theorem schemes_curves_eq_lem_2402 {i : ℕ} (h : i < s.length) :
    (s.schemesCurvesDef_40 t).center i = (s.center i).comap (eqToHom (schemes_curves_lt_lem_2 s t (le_of_lt h))) := by
  exact dif_pos h

theorem schemes_curves_eq_lem_2042 {i : ℕ} (h : s.length < i) :
    (s.schemesCurvesDef_40 t).center i =
      (t.center (i - s.length)).comap (eqToHom (schemes_curves_eq_lem_602 s t h)) := by
  exact (dif_neg (not_lt.2 (le_of_lt h))).trans (dif_pos h)

theorem schemes_curves_eq_lem_2336 :
    (s.schemesCurvesDef_40 t).center s.length =
      ((t.center 0).comap t.isoZero.inv).comap
        (eqToHom (schemes_curves_lt_lem_2 s t (le_refl s.length))) := by
  exact (dif_neg (lt_irrefl s.length)).trans (dif_neg (lt_irrefl s.length))

theorem schemes_curves_eq_lem_236 {i : ℕ} (h : i ≤ s.length) :
    proj (s.schemesCurvesDef_40 t) i = eqToHom (schemes_curves_lt_lem_2 s t h) ≫ proj s i := by
  revert h
  induction i with
  | zero =>
    intro _
    rfl
  | succ n ih =>
    intro h
    have hn : n < s.length := h
    rw [schemes_curves_eq_lem_1588, ih (le_of_lt hn), schemes_curves_eq_lem_240 s t hn, schemes_curves_eq_lem_1588]
    simp

private theorem schemes_curves_eq_of_scheme_lem_1078 {Y : Scheme.{u}} (d : SchemesCurvesNs430 Y) {n n' : ℕ} (h : n = n')
    (e1 : d.obj (n + 1) = d.obj (n' + 1)) (e2 : d.obj n' = d.obj n) :
    d.map n = eqToHom e1 ≫ d.map n' ≫ eqToHom e2 := by
  subst h
  simp

private theorem schemes_curves_eq_of_scheme_lem_616 {Y : Scheme.{u}} (a : SchemesCurvesNs430 Y)
    (b : SchemesCurvesNs430 (a.obj a.length)) (i j : ℕ) (h : i = a.length + j + 1) :
    (a.schemesCurvesDef_40 b).obj i = b.obj (j + 1) := by
  subst h
  have hgt : a.length < a.length + j + 1 := by omega
  have hsub : a.length + j + 1 - a.length = j + 1 := by omega
  rw [schemes_curves_eq_lem_602 a b hgt, hsub]

private theorem schemes_curves_eq_of_scheme_lem_828 {Y : Scheme.{u}} (a : SchemesCurvesNs430 Y)
    (b : SchemesCurvesNs430 (a.obj a.length)) (i j : ℕ) (h : i = a.length + j + 1)
    (e1 : (a.schemesCurvesDef_40 b).obj (i + 1) = b.obj (j + 1 + 1))
    (e2 : b.obj (j + 1) = (a.schemesCurvesDef_40 b).obj i) :
    (a.schemesCurvesDef_40 b).map i = eqToHom e1 ≫ b.map (j + 1) ≫ eqToHom e2 := by
  subst h
  have hgt : a.length < a.length + j + 1 := by omega
  have hsub : a.length + j + 1 - a.length = j + 1 := by omega
  rw [schemes_curves_eq_lem_3992 a b hgt, schemes_curves_eq_of_scheme_lem_1078 b hsub (by rw [hsub]) (by rw [hsub])]
  simp

private theorem schemes_curves_eq_of_scheme_lem_890 {Y : Scheme.{u}} (a : SchemesCurvesNs430 Y)
    (b : SchemesCurvesNs430 (a.obj a.length)) :
    ∀ (j i : ℕ), i = a.length + j + 1 → ∀ (e : (a.schemesCurvesDef_40 b).obj i = b.obj (j + 1)),
      proj (a.schemesCurvesDef_40 b) i = eqToHom e ≫ proj b (j + 1) ≫ proj a a.length := by
  intro j
  induction j with
  | zero =>
      intro i hi e
      have hi' : i = a.length + 1 := by omega
      subst hi'
      rw [schemes_curves_eq_lem_1588 (a.schemesCurvesDef_40 b) a.length, schemes_curves_eq_lem_378 a b,
        schemes_curves_eq_lem_236 a b le_rfl, schemes_curves_eq_lem_1588 b 0, schemes_curves_eq_lem_10 b]
      simp
  | succ n ih =>
      intro i hi e
      have hi' : i = a.length + n + 1 + 1 := by omega
      subst hi'
      rw [schemes_curves_eq_lem_1588 (a.schemesCurvesDef_40 b) (a.length + n + 1),
        schemes_curves_eq_of_scheme_lem_828 a b (a.length + n + 1) n rfl
          (schemes_curves_eq_of_scheme_lem_616 a b (a.length + n + 1 + 1) (n + 1) (by omega))
          (schemes_curves_eq_of_scheme_lem_616 a b (a.length + n + 1) n rfl).symm,
        ih (a.length + n + 1) rfl (schemes_curves_eq_of_scheme_lem_616 a b (a.length + n + 1) n rfl),
        schemes_curves_eq_lem_1588 b (n + 1)]
      simp

theorem schemes_curves_eq_lem_824 {i : ℕ} (h : s.length < i) :
    proj (s.schemesCurvesDef_40 t) i =
      eqToHom (schemes_curves_eq_lem_602 s t h) ≫ proj t (i - s.length) ≫ proj s s.length := by
  obtain ⟨j, rfl⟩ : ∃ j, i = s.length + j + 1 := ⟨i - s.length - 1, by omega⟩
  have hsub : s.length + j + 1 - s.length = j + 1 := by omega
  rw [convex_measure_eq_of_closed_lem_2 t hsub,
    schemes_curves_eq_of_scheme_lem_890 s t j (s.length + j + 1) rfl
      (schemes_curves_eq_of_scheme_lem_616 s t (s.length + j + 1) j rfl)]
  simp

end SchemesCurvesNs430

structure IdealSchemeStruct56 : Prop where
  schemes_curves_eq_of_ideal_scheme_lem_246 : ∀ {X Y : Scheme.{u}} (e : X ≅ Y) (J : Y.IdealSheafData) (n : ℕ),
    IsIdealAbsIdealIffPred2 (J.comap e.hom) n = ⇑e.hom.base ⁻¹' IsIdealAbsIdealIffPred2 J n
  schemes_curves_eq_of_ideal_lem_254 : ∀ {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (Z : Y.IdealSheafData)
    (F : List Y.IdealSheafData), SchemesCurvesBaseNs2 q Z F →
      SchemesCurvesBaseNs2 (e.hom ≫ q) (Z.comap e.hom) (F.map (fun D => D.comap e.hom))
  scheme_fld_2 : ∀ {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (Z : Y.IdealSheafData),
    AlgebraicGeometry.Smooth (Z.subschemeι ≫ q) →
      AlgebraicGeometry.Smooth ((Z.comap e.hom).subschemeι ≫ e.hom ≫ q)
  scheme_fld_16 : ∀ {X X₁ Y : Scheme.{u}} (π : X₁ ⟶ X) (e : X ≅ Y)
    (Z D : Y.IdealSheafData),
    idealIdealSchemeDef_4 (π ≫ e.hom) Z D = idealIdealSchemeDef_4 π (Z.comap e.hom) (D.comap e.hom)

namespace SchemesCurvesDataNs

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

variable (s : SchemesCurvesDataNs p I m E)
  (t : SchemesCurvesDataNs (s.proj s.toSchemesCurvesNs430.length ≫ p) (s.ideal s.toSchemesCurvesNs430.length) m
    (s.boundary s.toSchemesCurvesNs430.length))

def schemesCurvesDef_854 : SchemesCurvesNs430 X := s.toSchemesCurvesNs430.schemesCurvesDef_40 t.toSchemesCurvesNs430

@[simp]
theorem schemes_curves_eq_lem_1306 :
    (s.schemesCurvesDef_854 t).length = s.toSchemesCurvesNs430.length + t.toSchemesCurvesNs430.length := rfl

theorem schemes_curves_eq_lem_2416 {i : ℕ} (h : i ≤ s.toSchemesCurvesNs430.length) :
    (s.schemesCurvesDef_854 t).obj i = s.toSchemesCurvesNs430.obj i :=
  SchemesCurvesNs430.schemes_curves_lt_lem_2 s.toSchemesCurvesNs430 t.toSchemesCurvesNs430 h

theorem schemes_curves_eq_lem_2308 {i : ℕ} (h : s.toSchemesCurvesNs430.length < i) :
    (s.schemesCurvesDef_854 t).obj i = t.toSchemesCurvesNs430.obj (i - s.toSchemesCurvesNs430.length) :=
  SchemesCurvesNs430.schemes_curves_eq_lem_602 s.toSchemesCurvesNs430 t.toSchemesCurvesNs430 h

theorem schemes_curves_lt_lem_30 : (s.schemesCurvesDef_854 t).obj 0 = s.toSchemesCurvesNs430.obj 0 :=
  SchemesCurvesNs430.schemes_curves_lt_lem_122 s.toSchemesCurvesNs430 t.toSchemesCurvesNs430

theorem schemes_curves_eq_lem_1438 {i : ℕ} (h : i < s.toSchemesCurvesNs430.length) :
    (s.schemesCurvesDef_854 t).obj (i + 1) = s.toSchemesCurvesNs430.obj (i + 1) :=
  SchemesCurvesNs430.schemes_curves_eq_lem_2320 s.toSchemesCurvesNs430 t.toSchemesCurvesNs430 h

theorem schemes_curves_eq_lem_3202 {i : ℕ} (h : s.toSchemesCurvesNs430.length < i) :
    (s.schemesCurvesDef_854 t).obj (i + 1) =
      t.toSchemesCurvesNs430.obj (i - s.toSchemesCurvesNs430.length + 1) :=
  SchemesCurvesNs430.schemes_curves_eq_lem_3232 s.toSchemesCurvesNs430 t.toSchemesCurvesNs430 h

theorem schemes_curves_eq_lem_2770 :
    (s.schemesCurvesDef_854 t).obj (s.toSchemesCurvesNs430.length + 1) = t.toSchemesCurvesNs430.obj 1 :=
  SchemesCurvesNs430.schemes_curves_lt_lem_132 s.toSchemesCurvesNs430 t.toSchemesCurvesNs430

theorem schemes_curves_eq_lem_1520 (h : 0 < t.toSchemesCurvesNs430.length) :
    (s.schemesCurvesDef_854 t).obj (s.toSchemesCurvesNs430.length + t.toSchemesCurvesNs430.length) =
      t.toSchemesCurvesNs430.obj t.toSchemesCurvesNs430.length :=
  SchemesCurvesNs430.schemes_curves_eq_lem_2702 s.toSchemesCurvesNs430 t.toSchemesCurvesNs430 h

theorem schemes_curves_eq_lem_2072 :
    (s.schemesCurvesDef_854 t).isoZero.hom =
      eqToHom (schemes_curves_lt_lem_30 s t) ≫ s.toSchemesCurvesNs430.isoZero.hom := rfl

theorem schemes_curves_eq_lem_84 {i : ℕ} (h : i < s.toSchemesCurvesNs430.length) :
    (s.schemesCurvesDef_854 t).map i =
      eqToHom (schemes_curves_eq_lem_1438 s t h) ≫ s.toSchemesCurvesNs430.map i ≫
        eqToHom (schemes_curves_eq_lem_2416 s t (le_of_lt h)).symm :=
  SchemesCurvesNs430.schemes_curves_eq_lem_240 s.toSchemesCurvesNs430 t.toSchemesCurvesNs430 h

theorem schemes_curves_eq_lem_126 {i : ℕ} (h : s.toSchemesCurvesNs430.length < i) :
    (s.schemesCurvesDef_854 t).map i =
      eqToHom (schemes_curves_eq_lem_3202 s t h) ≫
        t.toSchemesCurvesNs430.map (i - s.toSchemesCurvesNs430.length) ≫
        eqToHom (schemes_curves_eq_lem_2308 s t h).symm :=
  SchemesCurvesNs430.schemes_curves_eq_lem_3992 s.toSchemesCurvesNs430 t.toSchemesCurvesNs430 h

theorem schemes_curves_eq_lem_888 :
    (s.schemesCurvesDef_854 t).map s.toSchemesCurvesNs430.length =
      eqToHom (schemes_curves_eq_lem_2770 s t) ≫ t.toSchemesCurvesNs430.map 0 ≫
        t.toSchemesCurvesNs430.isoZero.hom ≫
        eqToHom (schemes_curves_eq_lem_2416 s t (le_refl s.toSchemesCurvesNs430.length)).symm :=
  SchemesCurvesNs430.schemes_curves_eq_lem_378 s.toSchemesCurvesNs430 t.toSchemesCurvesNs430

theorem schemes_curves_eq_lem_1248 {i : ℕ} (h : i < s.toSchemesCurvesNs430.length) :
    (s.schemesCurvesDef_854 t).center i =
      (s.toSchemesCurvesNs430.center i).comap (eqToHom (schemes_curves_eq_lem_2416 s t (le_of_lt h))) :=
  SchemesCurvesNs430.schemes_curves_eq_lem_2402 s.toSchemesCurvesNs430 t.toSchemesCurvesNs430 h

theorem schemes_curves_eq_lem_1592 {i : ℕ} (h : s.toSchemesCurvesNs430.length < i) :
    (s.schemesCurvesDef_854 t).center i =
      (t.toSchemesCurvesNs430.center (i - s.toSchemesCurvesNs430.length)).comap
        (eqToHom (schemes_curves_eq_lem_2308 s t h)) :=
  SchemesCurvesNs430.schemes_curves_eq_lem_2042 s.toSchemesCurvesNs430 t.toSchemesCurvesNs430 h

theorem schemes_curves_eq_lem_3292 :
    (s.schemesCurvesDef_854 t).center s.toSchemesCurvesNs430.length =
      ((t.toSchemesCurvesNs430.center 0).comap t.toSchemesCurvesNs430.isoZero.inv).comap
        (eqToHom (schemes_curves_eq_lem_2416 s t (le_refl s.toSchemesCurvesNs430.length))) :=
  SchemesCurvesNs430.schemes_curves_eq_lem_2336 s.toSchemesCurvesNs430 t.toSchemesCurvesNs430

def IsSchemesCurvesLePred32 (i : ℕ) : (s.schemesCurvesDef_854 t).obj i ⟶ X :=
  if h : i ≤ s.toSchemesCurvesNs430.length then
    eqToHom (schemes_curves_eq_lem_2416 s t h) ≫ s.proj i
  else
    eqToHom (schemes_curves_eq_lem_2308 s t (not_le.1 h)) ≫ t.proj (i - s.toSchemesCurvesNs430.length) ≫
      s.proj s.toSchemesCurvesNs430.length

theorem schemes_curves_eq_lem_306 {i : ℕ} (h : i ≤ s.toSchemesCurvesNs430.length) :
    s.IsSchemesCurvesLePred32 t i = eqToHom (schemes_curves_eq_lem_2416 s t h) ≫ s.proj i :=
  dif_pos h

theorem schemes_curves_eq_lem_376 {i : ℕ} (h : s.toSchemesCurvesNs430.length < i) :
    s.IsSchemesCurvesLePred32 t i =
      eqToHom (schemes_curves_eq_lem_2308 s t h) ≫ t.proj (i - s.toSchemesCurvesNs430.length) ≫
        s.proj s.toSchemesCurvesNs430.length :=
  dif_neg (not_le.2 h)

def IsIdealLePred6 (i : ℕ) : ((s.schemesCurvesDef_854 t).obj i).IdealSheafData :=
  if h : i ≤ s.toSchemesCurvesNs430.length then
    (s.ideal i).comap (eqToHom (schemes_curves_eq_lem_2416 s t h))
  else
    (t.ideal (i - s.toSchemesCurvesNs430.length)).comap (eqToHom (schemes_curves_eq_lem_2308 s t (not_le.1 h)))

theorem schemes_curves_eq_lem_1996 {i : ℕ} (h : i ≤ s.toSchemesCurvesNs430.length) :
    s.IsIdealLePred6 t i = (s.ideal i).comap (eqToHom (schemes_curves_eq_lem_2416 s t h)) :=
  dif_pos h

theorem schemes_curves_eq_lem_3022 {i : ℕ} (h : s.toSchemesCurvesNs430.length < i) :
    s.IsIdealLePred6 t i =
      (t.ideal (i - s.toSchemesCurvesNs430.length)).comap (eqToHom (schemes_curves_eq_lem_2308 s t h)) :=
  dif_neg (not_le.2 h)

private theorem schemes_curves_eq_of_ideal_scheme_lem_1000 {A : Scheme.{u}} (F : ℕ → Scheme.{u})
    (G : ∀ n : ℕ, (F n).IdealSheafData) {i j : ℕ} (hij : i = j)
    (hi : A = F i) (hj : A = F j) :
    (G i).comap (eqToHom hi) = (G j).comap (eqToHom hj) := by
  subst hij
  rfl

theorem schemes_curves_eq_lem_2220 :
    s.IsIdealLePred6 t (s.toSchemesCurvesNs430.length + 1) =
      (t.ideal 1).comap (eqToHom (schemes_curves_eq_lem_2770 s t)) := by
  have hlt : s.toSchemesCurvesNs430.length < s.toSchemesCurvesNs430.length + 1 := Nat.lt_succ_self _
  refine (schemes_curves_eq_lem_3022 s t hlt).trans ?_
  exact schemes_curves_eq_of_ideal_scheme_lem_1000 (fun n => t.toSchemesCurvesNs430.obj n)
    (fun n => t.ideal n) (by omega) (schemes_curves_eq_lem_2308 s t hlt)
    (schemes_curves_eq_lem_2770 s t)

def IsIdealLePred4 (i : ℕ) : List ((s.schemesCurvesDef_854 t).obj i).IdealSheafData :=
  if h : i ≤ s.toSchemesCurvesNs430.length then
    (s.boundary i).map (fun D => D.comap (eqToHom (schemes_curves_eq_lem_2416 s t h)))
  else
    (t.boundary (i - s.toSchemesCurvesNs430.length)).map
      (fun D => D.comap (eqToHom (schemes_curves_eq_lem_2308 s t (not_le.1 h))))

theorem schemes_curves_eq_lem_1628 {i : ℕ} (h : i ≤ s.toSchemesCurvesNs430.length) :
    s.IsIdealLePred4 t i =
      (s.boundary i).map (fun D => D.comap (eqToHom (schemes_curves_eq_lem_2416 s t h))) :=
  dif_pos h

theorem schemes_curves_eq_lem_1050 {i : ℕ} (h : s.toSchemesCurvesNs430.length < i) :
    s.IsIdealLePred4 t i =
      (t.boundary (i - s.toSchemesCurvesNs430.length)).map
        (fun D => D.comap (eqToHom (schemes_curves_eq_lem_2308 s t h))) :=
  dif_neg (not_le.2 h)

private theorem schemes_curves_eq_of_ideal_scheme_lem_266 {A : Scheme.{u}}
    {F : ℕ → Scheme.{u}} (B : ∀ n : ℕ, List (F n).IdealSheafData) (i j : ℕ) (hij : i = j)
    (e : A = F i) (e' : A = F j) :
    (B i).map (fun D => D.comap (eqToHom e)) = (B j).map (fun D => D.comap (eqToHom e')) := by
  subst hij
  rfl

theorem schemes_curves_eq_lem_944 :
    s.IsIdealLePred4 t (s.toSchemesCurvesNs430.length + 1) =
      (t.boundary 1).map (fun D => D.comap (eqToHom (schemes_curves_eq_lem_2770 s t))) := by
  have hlt : s.toSchemesCurvesNs430.length < s.toSchemesCurvesNs430.length + 1 := Nat.lt_succ_self _
  refine (schemes_curves_eq_lem_1050 s t hlt).trans ?_
  exact schemes_curves_eq_of_ideal_scheme_lem_266
    (A := (s.schemesCurvesDef_854 t).obj (s.toSchemesCurvesNs430.length + 1))
    (F := fun n => t.toSchemesCurvesNs430.obj n) (fun n => t.boundary n)
    (s.toSchemesCurvesNs430.length + 1 - s.toSchemesCurvesNs430.length) 1 (by omega)
    (schemes_curves_eq_lem_2308 s t hlt) (schemes_curves_eq_lem_2770 s t)

theorem schemes_curves_eq_lem_2334 : s.IsSchemesCurvesLePred32 t 0 = (s.schemesCurvesDef_854 t).isoZero.hom := by
  rw [schemes_curves_eq_lem_306 s t (Nat.zero_le _), schemes_curves_eq_lem_2072, s.proj_zero]

private theorem schemes_curves_eq_lem_468 (d : SchemesCurvesDataNs p I m E) {i j : ℕ} (h : i = j) :
    d.proj i = eqToHom (congrArg d.toSchemesCurvesNs430.obj h) ≫ d.proj j := by
  subst h
  simp

theorem schemes_curves_eq_lem_76 (i : ℕ) :
    s.IsSchemesCurvesLePred32 t (i + 1) = (s.schemesCurvesDef_854 t).map i ≫ s.IsSchemesCurvesLePred32 t i := by
  rcases lt_trichotomy i s.toSchemesCurvesNs430.length with h | h | h
  · have h1 : i + 1 ≤ s.toSchemesCurvesNs430.length := by omega
    rw [schemes_curves_eq_lem_306 s t h1, schemes_curves_eq_lem_84 s t             h, schemes_curves_eq_lem_306 s t (le_of_lt h),
      s.schemes_curves_eq_lem_1588 i]
    simp
  · subst h
    have hlt : s.toSchemesCurvesNs430.length < s.toSchemesCurvesNs430.length + 1 := by omega
    have hsub : s.toSchemesCurvesNs430.length + 1 - s.toSchemesCurvesNs430.length = 1 := by omega
    have hp1 : t.proj 1 = t.toSchemesCurvesNs430.map 0 ≫ t.proj 0 := t.schemes_curves_eq_lem_1588 0
    rw [schemes_curves_eq_lem_376 s t hlt, schemes_curves_eq_lem_888 s t,
      schemes_curves_eq_lem_306 s t (le_refl s.toSchemesCurvesNs430.length),
      schemes_curves_eq_lem_468 t hsub, hp1, t.proj_zero]
    simp
  · have h1 : s.toSchemesCurvesNs430.length < i + 1 := by omega
    have hsub : i + 1 - s.toSchemesCurvesNs430.length = (i - s.toSchemesCurvesNs430.length) + 1 := by omega
    have hp1 : t.proj (i - s.toSchemesCurvesNs430.length + 1) =
        t.toSchemesCurvesNs430.map (i - s.toSchemesCurvesNs430.length) ≫ t.proj (i - s.toSchemesCurvesNs430.length) :=
      t.schemes_curves_eq_lem_1588 _
    rw [schemes_curves_eq_lem_376 s t h1, schemes_curves_eq_lem_126 s t             h, schemes_curves_eq_lem_376 s t h,
      schemes_curves_eq_lem_468 t hsub, hp1]
    simp

theorem ideal_scheme_eq_lem_18 : s.IsIdealLePred6 t 0 = I.comap (s.schemesCurvesDef_854 t).isoZero.hom := by
  rw [schemes_curves_eq_lem_1996 s t (Nat.zero_le _), s.matrix_linear_eq_zero_of_mvpoly_poly_lem_48, schemes_curves_eq_lem_2072]
  exact (AlgebraicGeometry.Scheme.IdealSheafData.comap_comp ..).symm

private theorem ideal_eq_of_scheme_lem_98 {A B C : Scheme.{u}} (h : A = B) (g : B ⟶ C)
    (L : List C.IdealSheafData) :
    (L.map (fun D => D.comap g)).map (fun D => D.comap (eqToHom h)) =
      L.map (fun D => D.comap (eqToHom h ≫ g)) := by
  subst h
  simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

theorem schemes_curves_eq_lem_74 :
    s.IsIdealLePred4 t 0 = E.map (fun D => D.comap (s.schemesCurvesDef_854 t).isoZero.hom) := by
  rw [schemes_curves_eq_lem_1628 s t (Nat.zero_le _), schemes_curves_eq_lem_2072, s.boundary_zero]
  exact ideal_eq_of_scheme_lem_98 (schemes_curves_eq_lem_2416 s t (Nat.zero_le _))
    s.toSchemesCurvesNs430.isoZero.hom E

theorem supp_subset_lem_24 (hinv : IdealSchemeStruct56.{u}) (i : ℕ)
    (hi : i < (s.schemesCurvesDef_854 t).length) :
    (((s.schemesCurvesDef_854 t).center i).support : Set ↥((s.schemesCurvesDef_854 t).obj i)) ⊆
      IsIdealAbsIdealIffPred2 (s.IsIdealLePred6 t i) m := by
  have hi' : i < s.toSchemesCurvesNs430.length + t.toSchemesCurvesNs430.length := hi
  have hcomp : ∀ (V W T : Scheme.{u}) (f : V ⟶ W) (g : W ⟶ T) (J : T.IdealSheafData),
      J.comap (f ≫ g) = (J.comap g).comap f := by
    intro V W T f g J
    simp only [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp]
  have key : ∀ (A B : Scheme.{u}) (hAB : A = B) (C K : B.IdealSheafData),
      ((C.support : Set ↥B) ⊆ IsIdealAbsIdealIffPred2 K m) →
      (((C.comap (eqToHom hAB)).support : Set ↥A) ⊆ IsIdealAbsIdealIffPred2 (K.comap (eqToHom hAB)) m) := by
    intro A B hAB C K h
    subst hAB
    simpa only [eqToHom_refl, AlgebraicGeometry.Scheme.IdealSheafData.comap_id] using h
  have h_step_hyp_21044 : ∀ (A B : Scheme.{u}) (e : A ≅ B) (C : A.IdealSheafData) (K : B.IdealSheafData),
      ((C.support : Set ↥A) ⊆ IsIdealAbsIdealIffPred2 (K.comap e.hom) m) →
      (((C.comap e.inv).support : Set ↥B) ⊆ IsIdealAbsIdealIffPred2 K m) := by
    intro A B e C K h
    have hK : (K.comap e.hom).comap e.inv = K := by
      rw [← hcomp, e.inv_hom_id, AlgebraicGeometry.Scheme.IdealSheafData.comap_id]
    have h2 : IsIdealAbsIdealIffPred2 ((K.comap e.hom).comap e.inv) m
        = ⇑e.inv.base ⁻¹' IsIdealAbsIdealIffPred2 (K.comap e.hom) m :=
      hinv.schemes_curves_eq_of_ideal_scheme_lem_246 e.symm (K.comap e.hom) m
    rw [hK] at h2
    have hsupp : ((C.comap e.inv).support : Set ↥B) = ⇑e.inv.base ⁻¹' (C.support : Set ↥A) := by
      simp [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
    rw [hsupp, h2]
    exact Set.preimage_mono h
  rcases lt_trichotomy i s.toSchemesCurvesNs430.length with h | h | h
  · rw [schemes_curves_eq_lem_1248 s t h, schemes_curves_eq_lem_1996 s t (le_of_lt h)]
    exact key _ _ (schemes_curves_eq_lem_2416 s t (le_of_lt h)) (s.toSchemesCurvesNs430.center i) (s.ideal i)
      (s.prop_fld_1038 i h)
  · subst h
    have matrix_linear_exists_lem_1318 : 0 < t.toSchemesCurvesNs430.length := by omega
    have hb := t.prop_fld_1038 0 matrix_linear_exists_lem_1318
    rw [t.matrix_linear_eq_zero_of_mvpoly_poly_lem_48] at hb
    have hbase := h_step_hyp_21044 _ _ t.toSchemesCurvesNs430.isoZero (t.toSchemesCurvesNs430.center 0)
      (s.ideal s.toSchemesCurvesNs430.length) hb
    rw [schemes_curves_eq_lem_3292 s t,
      schemes_curves_eq_lem_1996 s t (le_refl s.toSchemesCurvesNs430.length)]
    exact key _ _ (schemes_curves_eq_lem_2416 s t (le_refl s.toSchemesCurvesNs430.length))
      ((t.toSchemesCurvesNs430.center 0).comap t.toSchemesCurvesNs430.isoZero.inv)
      (s.ideal s.toSchemesCurvesNs430.length) hbase
  · have hsub : i - s.toSchemesCurvesNs430.length < t.toSchemesCurvesNs430.length := by omega
    rw [schemes_curves_eq_lem_1592 s t h, schemes_curves_eq_lem_3022 s t h]
    exact key _ _ (schemes_curves_eq_lem_2308 s t h)
      (t.toSchemesCurvesNs430.center (i - s.toSchemesCurvesNs430.length))
      (t.ideal (i - s.toSchemesCurvesNs430.length))
      (t.prop_fld_1038 (i - s.toSchemesCurvesNs430.length) hsub)

private theorem schemes_curves_prop_lem_1614 (hinv : IdealSchemeStruct56.{u}) (i : ℕ)
    (hi : i < (s.schemesCurvesDef_854 t).length) :
    AlgebraicGeometry.Smooth
      (((s.schemesCurvesDef_854 t).center i).subschemeι ≫ s.IsSchemesCurvesLePred32 t i ≫ p) := by
  have hi' : i < s.toSchemesCurvesNs430.length + t.toSchemesCurvesNs430.length := hi
  rcases lt_trichotomy i s.toSchemesCurvesNs430.length with h | h | h
  · rw [schemes_curves_eq_lem_306 s t (le_of_lt h), schemes_curves_eq_lem_1248 s t h]
    have hA := hinv.scheme_fld_2 (s.proj i ≫ p)
      (eqToIso (schemes_curves_eq_lem_2416 s t (le_of_lt h))) (s.toSchemesCurvesNs430.center i)
      (s.schemes_curves_subset_lem_8 i h)
    simpa only [eqToIso.hom, Category.assoc] using hA
  · subst h
    have matrix_linear_exists_lem_1318 : 0 < t.toSchemesCurvesNs430.length := by omega
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 := t.schemes_curves_subset_lem_8 0 matrix_linear_exists_lem_1318
    rw [t.proj_zero] at polynomial_rings_eq_of_mvpoly_poly_lem_560
    have hT := hinv.scheme_fld_2
      (t.toSchemesCurvesNs430.isoZero.hom ≫ s.proj s.toSchemesCurvesNs430.length ≫ p)
      t.toSchemesCurvesNs430.isoZero.symm (t.toSchemesCurvesNs430.center 0) polynomial_rings_eq_of_mvpoly_poly_lem_560
    simp only [Iso.symm_hom, Iso.inv_hom_id_assoc] at hT
    rw [schemes_curves_eq_lem_306 s t (le_refl s.toSchemesCurvesNs430.length), schemes_curves_eq_lem_3292 s t]
    have hB := hinv.scheme_fld_2 (s.proj s.toSchemesCurvesNs430.length ≫ p)
      (eqToIso (schemes_curves_eq_lem_2416 s t (le_refl s.toSchemesCurvesNs430.length)))
      ((t.toSchemesCurvesNs430.center 0).comap t.toSchemesCurvesNs430.isoZero.inv) hT
    simpa only [eqToIso.hom, Category.assoc] using hB
  · rw [schemes_curves_eq_lem_376 s t h, schemes_curves_eq_lem_1592 s t h]
    have hC := hinv.scheme_fld_2
      (t.proj (i - s.toSchemesCurvesNs430.length) ≫ s.proj s.toSchemesCurvesNs430.length ≫ p)
      (eqToIso (schemes_curves_eq_lem_2308 s t h))
      (t.toSchemesCurvesNs430.center (i - s.toSchemesCurvesNs430.length))
      (t.schemes_curves_subset_lem_8 (i - s.toSchemesCurvesNs430.length) (by omega))
    simpa only [eqToIso.hom, Category.assoc] using hC

private theorem schemes_curves_eq_of_ideal_scheme_lem_1012 {A B : Scheme.{u}} (e : A ≅ B)
    (D : B.IdealSheafData) : (D.comap e.hom).comap e.inv = D := by
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, e.inv_hom_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

private theorem schemes_curves_eq_of_ideal_scheme_lem_486 {A B : Scheme.{u}} (e : A ≅ B)
    (F : List B.IdealSheafData) :
    ((F.map fun D => D.comap e.hom).map fun D => D.comap e.inv) = F := by
  induction F with
  | nil => rfl
  | cons D L ih => simp only [List.map_cons, ih, schemes_curves_eq_of_ideal_scheme_lem_1012]

private theorem schemes_curves_eq_of_ideal_scheme_lem_1150 {K : Type u} [Field K] {A B : Scheme.{u}}
    (h : A = B) (q : B ⟶ Spec (CommRingCat.of K)) (Z : B.IdealSheafData)
    (F : List B.IdealSheafData) (IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 q Z F) :
    SchemesCurvesBaseNs2 (eqToHom h ≫ q) (Z.comap (eqToHom h))
      (F.map fun D => D.comap (eqToHom h)) := by
  subst h
  simpa [AlgebraicGeometry.Scheme.IdealSheafData.comap_id] using IsConvexMeasureExistsPred82

private theorem schemes_curves_prop_of_ideal_scheme_lem_318 {K : Type u} [Field K] {A B : Scheme.{u}}
    (hinv : IdealSchemeStruct56.{u}) (e : A ≅ B) (q : B ⟶ Spec (CommRingCat.of K))
    (Z : A.IdealSheafData) (F : List B.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 (e.hom ≫ q) Z (F.map fun D => D.comap e.hom)) :
    SchemesCurvesBaseNs2 q (Z.comap e.inv) F := by
  have h2 := hinv.schemes_curves_eq_of_ideal_lem_254 (e.hom ≫ q) e.symm Z (F.map fun D => D.comap e.hom) IsConvexMeasureExistsPred82
  rw [Iso.symm_hom, Iso.inv_hom_id_assoc, schemes_curves_eq_of_ideal_scheme_lem_486 e F] at h2
  exact h2

private theorem schemes_curves_prop_lem_374 (hinv : IdealSchemeStruct56.{u}) (i : ℕ)
    (hi : i < (s.schemesCurvesDef_854 t).length) :
    SchemesCurvesBaseNs2 (s.IsSchemesCurvesLePred32 t i ≫ p) ((s.schemesCurvesDef_854 t).center i)
      (s.IsIdealLePred4 t i) := by
  have hlen : i < s.toSchemesCurvesNs430.length + t.toSchemesCurvesNs430.length := hi
  rcases lt_trichotomy i s.toSchemesCurvesNs430.length with h | h | h
  · rw [schemes_curves_eq_lem_306 s t (le_of_lt h), schemes_curves_eq_lem_1248 s t h,
      schemes_curves_eq_lem_1628 s t (le_of_lt h)]
    simp only [Category.assoc]
    exact schemes_curves_eq_of_ideal_scheme_lem_1150 (schemes_curves_eq_lem_2416 s t (le_of_lt h)) (s.proj i ≫ p)
      (s.toSchemesCurvesNs430.center i) (s.boundary i) (s.schemes_curves_subset_lem i h)
  · subst h
    have ht : 0 < t.toSchemesCurvesNs430.length := by omega
    have H0 := t.schemes_curves_subset_lem 0 ht
    rw [t.proj_zero, t.boundary_zero] at H0
    have H1 := schemes_curves_prop_of_ideal_scheme_lem_318 hinv t.toSchemesCurvesNs430.isoZero
      (s.proj s.toSchemesCurvesNs430.length ≫ p) (t.toSchemesCurvesNs430.center 0)
      (s.boundary s.toSchemesCurvesNs430.length) H0
    rw [schemes_curves_eq_lem_306 s t (le_refl s.toSchemesCurvesNs430.length), schemes_curves_eq_lem_3292 s t,
      schemes_curves_eq_lem_1628 s t (le_refl s.toSchemesCurvesNs430.length)]
    simp only [Category.assoc]
    exact schemes_curves_eq_of_ideal_scheme_lem_1150
      (schemes_curves_eq_lem_2416 s t (le_refl s.toSchemesCurvesNs430.length))
      (s.proj s.toSchemesCurvesNs430.length ≫ p)
      ((t.toSchemesCurvesNs430.center 0).comap t.toSchemesCurvesNs430.isoZero.inv)
      (s.boundary s.toSchemesCurvesNs430.length) H1
  · have hsub : i - s.toSchemesCurvesNs430.length < t.toSchemesCurvesNs430.length := by omega
    rw [schemes_curves_eq_lem_376 s t h, schemes_curves_eq_lem_1592 s t h, schemes_curves_eq_lem_1050                      s t h]
    simp only [Category.assoc]
    exact schemes_curves_eq_of_ideal_scheme_lem_1150 (schemes_curves_eq_lem_2308 s t h)
      (t.proj (i - s.toSchemesCurvesNs430.length) ≫ s.proj s.toSchemesCurvesNs430.length ≫ p)
      (t.toSchemesCurvesNs430.center (i - s.toSchemesCurvesNs430.length))
      (t.boundary (i - s.toSchemesCurvesNs430.length))
      (t.schemes_curves_subset_lem (i - s.toSchemesCurvesNs430.length) hsub)

private theorem schemes_curves_eq_of_ideal_scheme_lem_674 {A B : Scheme.{u}} (e : A ≅ B) (D : A.IdealSheafData) :
    (D.comap e.inv).comap e.hom = D := by
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, e.hom_inv_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

private theorem schemes_curves_eq_of_ideal_scheme_lem_736 {A A' B B' : Scheme.{u}} (eA : A = A')
    (eB : B = B') (g : A' ⟶ B') (Z J : B'.IdealSheafData) (J' : A'.IdealSheafData) (n : ℕ)
    (h : idealIdealSchemeDef_24 g Z ^ n * J' = J.comap g) :
    idealIdealSchemeDef_24 (eqToHom eA ≫ g ≫ eqToHom eB.symm) (Z.comap (eqToHom eB)) ^ n *
        J'.comap (eqToHom eA) =
      (J.comap (eqToHom eB)).comap (eqToHom eA ≫ g ≫ eqToHom eB.symm) := by
  subst eA
  subst eB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id]
  exact h

theorem schemes_curves_eq_lem_2864 (h_step_hyp_28510 : IdealSchemeStruct56.{u}) (i : ℕ)
    (hi : i < (s.schemesCurvesDef_854 t).length) :
    idealIdealSchemeDef_24 ((s.schemesCurvesDef_854 t).map i) ((s.schemesCurvesDef_854 t).center i) ^ m *
        s.IsIdealLePred6 t (i + 1) =
      (s.IsIdealLePred6 t i).comap ((s.schemesCurvesDef_854 t).map i) := by
  have hi' : i < s.toSchemesCurvesNs430.length + t.toSchemesCurvesNs430.length := hi
  rcases lt_trichotomy i s.toSchemesCurvesNs430.length with h | h | h
  · have h1 : i + 1 ≤ s.toSchemesCurvesNs430.length := h
    rw [schemes_curves_eq_lem_84 s t h, schemes_curves_eq_lem_1248 s t h, schemes_curves_eq_lem_1996 s t h1,
      schemes_curves_eq_lem_1996 s t (le_of_lt h)]
    exact schemes_curves_eq_of_ideal_scheme_lem_736 (schemes_curves_eq_lem_1438 s t h)
      (schemes_curves_eq_lem_2416 s t (le_of_lt h)) (s.toSchemesCurvesNs430.map i) (s.toSchemesCurvesNs430.center i)
      (s.ideal i) (s.ideal (i + 1)) m (s.prop_fld_1732 i h)
  · subst h
    have matrix_linear_exists_lem_1318 : 0 < t.toSchemesCurvesNs430.length := by omega
    have h_norm_lt_hyp_26 : idealIdealSchemeDef_24 (t.toSchemesCurvesNs430.map 0 ≫ t.toSchemesCurvesNs430.isoZero.hom)
        ((t.toSchemesCurvesNs430.center 0).comap t.toSchemesCurvesNs430.isoZero.inv) ^ m * t.ideal 1 =
        (s.ideal s.toSchemesCurvesNs430.length).comap
          (t.toSchemesCurvesNs430.map 0 ≫ t.toSchemesCurvesNs430.isoZero.hom) := by
      rw [schemes_curves_eq_of_ideal_scheme_lem_404,
        AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
        AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
        schemes_curves_eq_of_ideal_scheme_lem_674 t.toSchemesCurvesNs430.isoZero (t.toSchemesCurvesNs430.center 0),
        ← t.matrix_linear_eq_zero_of_mvpoly_poly_lem_48]
      simpa only [schemes_curves_eq_of_ideal_scheme_lem_404, zero_add] using t.prop_fld_1732 0 matrix_linear_exists_lem_1318
    rw [schemes_curves_eq_lem_888 s t, schemes_curves_eq_lem_3292 s t,
      schemes_curves_eq_lem_2220 s t, schemes_curves_eq_lem_1996 s t (le_refl s.toSchemesCurvesNs430.length),
      ← Category.assoc (t.toSchemesCurvesNs430.map 0) t.toSchemesCurvesNs430.isoZero.hom]
    exact schemes_curves_eq_of_ideal_scheme_lem_736 (schemes_curves_eq_lem_2770 s t)
      (schemes_curves_eq_lem_2416 s t (le_refl s.toSchemesCurvesNs430.length))
      (t.toSchemesCurvesNs430.map 0 ≫ t.toSchemesCurvesNs430.isoZero.hom)
      ((t.toSchemesCurvesNs430.center 0).comap t.toSchemesCurvesNs430.isoZero.inv)
      (s.ideal s.toSchemesCurvesNs430.length) (t.ideal 1) m h_norm_lt_hyp_26
  · have h1 : s.toSchemesCurvesNs430.length < i + 1 := by omega
    have hsub : i - s.toSchemesCurvesNs430.length < t.toSchemesCurvesNs430.length := by omega
    have hidx : s.IsIdealLePred6 t (i + 1) =
        (t.ideal (i - s.toSchemesCurvesNs430.length + 1)).comap
          (eqToHom (schemes_curves_eq_lem_3202 s t h))             := by
      rw [schemes_curves_eq_lem_3022 s t h1]
      exact schemes_curves_eq_of_ideal_scheme_lem_1000 (fun n => t.toSchemesCurvesNs430.obj   n)
        (fun n => t.ideal n) (by omega) (schemes_curves_eq_lem_2308 s t h1)
        (schemes_curves_eq_lem_3202 s t h)
    rw [schemes_curves_eq_lem_126 s t h, schemes_curves_eq_lem_1592                  s t h, hidx, schemes_curves_eq_lem_3022 s t h]
    exact schemes_curves_eq_of_ideal_scheme_lem_736 (schemes_curves_eq_lem_3202                      s t h)
      (schemes_curves_eq_lem_2308 s t h)
      (t.toSchemesCurvesNs430.map (i - s.toSchemesCurvesNs430.length))
      (t.toSchemesCurvesNs430.center (i - s.toSchemesCurvesNs430.length))
      (t.ideal (i - s.toSchemesCurvesNs430.length))
      (t.ideal (i - s.toSchemesCurvesNs430.length + 1)) m
      (t.prop_fld_1732 (i - s.toSchemesCurvesNs430.length) hsub)

private theorem schemes_curves_eq_of_ideal_scheme_lem_504 {A A' B B' : Scheme.{u}}
    (hA : A = A') (hB : B = B') (f : A' ⟶ B') (Z : B'.IdealSheafData)
    (ArtinGaloisNs144 : List B'.IdealSheafData) (h_ideal_hyp_100 : List A'.IdealSheafData)
    (hL : h_ideal_hyp_100 = ArtinGaloisNs144.map (idealIdealSchemeDef_4 f Z) ++ [idealIdealSchemeDef_24 f Z]) :
    h_ideal_hyp_100.map (fun D => D.comap (eqToHom hA)) =
      (ArtinGaloisNs144.map (fun D => D.comap (eqToHom hB))).map
          (idealIdealSchemeDef_4 (eqToHom hA ≫ f ≫ eqToHom hB.symm) (Z.comap (eqToHom hB))) ++
        [idealIdealSchemeDef_24 (eqToHom hA ≫ f ≫ eqToHom hB.symm) (Z.comap (eqToHom hB))] := by
  subst hA
  subst hB
  subst hL
  simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

private theorem schemes_curves_eq_of_ideal_scheme_lem_124 (hinv : IdealSchemeStruct56.{u}) {A B C : Scheme.{u}}
    (f : A ⟶ B) (e : B ≅ C) (Z : B.IdealSheafData) (ArtinGaloisNs144 : List C.IdealSheafData)
    (h_ideal_hyp_100 : List A.IdealSheafData)
    (val_fld_5668 : h_ideal_hyp_100 = (ArtinGaloisNs144.map (fun D => D.comap e.hom)).map (idealIdealSchemeDef_4 f Z) ++
      [idealIdealSchemeDef_24 f Z]) :
    h_ideal_hyp_100 = ArtinGaloisNs144.map (idealIdealSchemeDef_4 (f ≫ e.hom) (Z.comap e.inv)) ++
      [idealIdealSchemeDef_24 (f ≫ e.hom) (Z.comap e.inv)] := by
  have IsConvexMeasureExistsPred82 : (Z.comap e.inv).comap e.hom = Z := by
    rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, e.hom_inv_id,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_id]
  have h_eq_hyp_9734 : (idealIdealSchemeDef_4 f Z) ∘ (fun D : C.IdealSheafData => D.comap e.hom) =
      idealIdealSchemeDef_4 (f ≫ e.hom) (Z.comap e.inv) := by
    funext D
    show idealIdealSchemeDef_4 f Z (D.comap e.hom) =
      idealIdealSchemeDef_4 (f ≫ e.hom) (Z.comap e.inv) D
    rw [hinv.scheme_fld_16 f e (Z.comap e.inv) D, IsConvexMeasureExistsPred82]
  have h_step_hyp_41356 : idealIdealSchemeDef_24 (f ≫ e.hom) (Z.comap e.inv) = idealIdealSchemeDef_24 f Z := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_404, schemes_curves_eq_of_ideal_scheme_lem_404,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, IsConvexMeasureExistsPred82]
  rw [val_fld_5668, List.map_map, h_eq_hyp_9734, h_step_hyp_41356]

private theorem schemes_curves_eq_lem_3118 (hinv : IdealSchemeStruct56.{u}) (i : ℕ)
    (hi : i < (s.schemesCurvesDef_854 t).length) :
    s.IsIdealLePred4 t (i + 1) =
      (s.IsIdealLePred4 t i).map
          (idealIdealSchemeDef_4 ((s.schemesCurvesDef_854 t).map i) ((s.schemesCurvesDef_854 t).center i)) ++
        [idealIdealSchemeDef_24 ((s.schemesCurvesDef_854 t).map i) ((s.schemesCurvesDef_854 t).center i)] := by
  have hi' : i < s.toSchemesCurvesNs430.length + t.toSchemesCurvesNs430.length := hi
  rcases lt_trichotomy i s.toSchemesCurvesNs430.length with h | h | h
  · have h1 : i + 1 ≤ s.toSchemesCurvesNs430.length := by omega
    rw [schemes_curves_eq_lem_1628 s t h1, schemes_curves_eq_lem_1628                 s t (le_of_lt h),
      schemes_curves_eq_lem_84 s t h, schemes_curves_eq_lem_1248                    s t h]
    exact schemes_curves_eq_of_ideal_scheme_lem_504 (schemes_curves_eq_lem_1438                      s t h)
      (schemes_curves_eq_lem_2416 s t (le_of_lt h)) (s.toSchemesCurvesNs430.map i) (s.toSchemesCurvesNs430.center i)
      (s.boundary i) (s.boundary (i + 1)) (s.prop_fld_34 i h)
  · subst h
    have matrix_linear_exists_lem_1318 : 0 < t.toSchemesCurvesNs430.length := by omega
    have hbs : t.boundary 1 =
        (t.boundary 0).map
            (idealIdealSchemeDef_4 (t.toSchemesCurvesNs430.map 0) (t.toSchemesCurvesNs430.center 0)) ++
          [idealIdealSchemeDef_24 (t.toSchemesCurvesNs430.map 0) (t.toSchemesCurvesNs430.center 0)] :=
      t.prop_fld_34 0 matrix_linear_exists_lem_1318
    have val_fld_5668 : t.boundary 1 =
        ((s.boundary s.toSchemesCurvesNs430.length).map
            (fun D => D.comap t.toSchemesCurvesNs430.isoZero.hom)).map
            (idealIdealSchemeDef_4 (t.toSchemesCurvesNs430.map 0) (t.toSchemesCurvesNs430.center 0)) ++
          [idealIdealSchemeDef_24 (t.toSchemesCurvesNs430.map 0) (t.toSchemesCurvesNs430.center 0)] := by
      rw [hbs, t.boundary_zero]
    have hb1 := schemes_curves_eq_of_ideal_scheme_lem_124 hinv (t.toSchemesCurvesNs430.map 0) t.toSchemesCurvesNs430.isoZero
      (t.toSchemesCurvesNs430.center 0) (s.boundary s.toSchemesCurvesNs430.length) (t.boundary 1) val_fld_5668
    rw [schemes_curves_eq_lem_944 s t,
      schemes_curves_eq_lem_1628 s t (le_refl s.toSchemesCurvesNs430.length),
      schemes_curves_eq_lem_888 s t, schemes_curves_eq_lem_3292 s t,
      ← Category.assoc (t.toSchemesCurvesNs430.map 0) t.toSchemesCurvesNs430.isoZero.hom]
    exact schemes_curves_eq_of_ideal_scheme_lem_504 (schemes_curves_eq_lem_2770 s t)
      (schemes_curves_eq_lem_2416 s t (le_refl s.toSchemesCurvesNs430.length))
      (t.toSchemesCurvesNs430.map 0 ≫ t.toSchemesCurvesNs430.isoZero.hom)
      ((t.toSchemesCurvesNs430.center 0).comap t.toSchemesCurvesNs430.isoZero.inv)
      (s.boundary s.toSchemesCurvesNs430.length) (t.boundary 1) hb1
  · have hlt : i - s.toSchemesCurvesNs430.length < t.toSchemesCurvesNs430.length := by omega
    have hsucc : s.toSchemesCurvesNs430.length < i + 1 := by omega
    have hidx : i + 1 - s.toSchemesCurvesNs430.length = i - s.toSchemesCurvesNs430.length + 1 := by omega
    rw [schemes_curves_eq_lem_1050 s t hsucc, schemes_curves_eq_lem_1050 s t h,
      schemes_curves_eq_lem_126 s t h, schemes_curves_eq_lem_1592 s t h,
      schemes_curves_eq_of_ideal_scheme_lem_266 (A := (s.schemesCurvesDef_854 t).obj (i + 1))
        (F := t.toSchemesCurvesNs430.obj) t.boundary
        (i + 1 - s.toSchemesCurvesNs430.length) (i - s.toSchemesCurvesNs430.length + 1) hidx
        (schemes_curves_eq_lem_2308 s t hsucc) (schemes_curves_eq_lem_3202 s t h)]
    exact schemes_curves_eq_of_ideal_scheme_lem_504 (schemes_curves_eq_lem_3202 s                                      t h)
      (schemes_curves_eq_lem_2308 s t h) (t.toSchemesCurvesNs430.map (i - s.toSchemesCurvesNs430.length))
      (t.toSchemesCurvesNs430.center (i - s.toSchemesCurvesNs430.length))
      (t.boundary (i - s.toSchemesCurvesNs430.length))
      (t.boundary (i - s.toSchemesCurvesNs430.length + 1))
      (t.prop_fld_34 (i - s.toSchemesCurvesNs430.length) hlt)

def schemesCurvesDef_40 (hinv : IdealSchemeStruct56.{u}) : SchemesCurvesDataNs p I m E where
  toSchemesCurvesNs430 := s.schemesCurvesDef_854 t
  proj := s.IsSchemesCurvesLePred32 t
  proj_zero := schemes_curves_eq_lem_2334 s t
  schemes_curves_eq_lem_1588 := schemes_curves_eq_lem_76 s t
  ideal := s.IsIdealLePred6 t
  boundary := s.IsIdealLePred4 t
  matrix_linear_eq_zero_of_mvpoly_poly_lem_48 := ideal_scheme_eq_lem_18 s t
  boundary_zero := schemes_curves_eq_lem_74 s t
  prop_fld_1038 := fun i hi => supp_subset_lem_24 s t hinv i hi
  schemes_curves_subset_lem_8 := fun i hi => schemes_curves_prop_lem_1614 s t hinv i hi
  schemes_curves_subset_lem := fun i hi => schemes_curves_prop_lem_374 s t hinv i hi
  prop_fld_1732 := fun i hi => schemes_curves_eq_lem_2864 s t hinv i hi
  prop_fld_34 := fun i hi => schemes_curves_eq_lem_3118 s t hinv i hi

@[simp]
theorem schemes_curves_eq_lem_806 (hinv : IdealSchemeStruct56.{u}) :
    (s.schemesCurvesDef_40 t hinv).toSchemesCurvesNs430 = s.schemesCurvesDef_854 t := rfl

@[simp]
theorem schemes_curves_le_lem_390 (hinv : IdealSchemeStruct56.{u}) :
    (s.schemesCurvesDef_40 t hinv).toSchemesCurvesNs430.length =
      s.toSchemesCurvesNs430.length + t.toSchemesCurvesNs430.length := rfl

@[simp]
theorem schemes_curves_eq_lem_3972 (hinv : IdealSchemeStruct56.{u}) :
    (s.schemesCurvesDef_40 t hinv).schemesCurvesDef_138.toSchemesCurvesNs174.length =
      s.toSchemesCurvesNs430.length + t.toSchemesCurvesNs430.length := rfl

theorem schemes_curves_eq_lem_1532 (hinv : IdealSchemeStruct56.{u}) (i : ℕ) :
    (s.schemesCurvesDef_40 t hinv).proj i = s.IsSchemesCurvesLePred32 t i := rfl

theorem schemes_curves_eq_lem_3920 (hinv : IdealSchemeStruct56.{u}) (i : ℕ) :
    (s.schemesCurvesDef_40 t hinv).ideal i = s.IsIdealLePred6 t i := rfl

theorem schemes_curves_eq_lem_90 (hinv : IdealSchemeStruct56.{u}) (i : ℕ) :
    (s.schemesCurvesDef_40 t hinv).boundary i = s.IsIdealLePred4 t i := rfl

theorem schemes_curves_lt_lem_2 (hinv : IdealSchemeStruct56.{u}) {i : ℕ} (h : i ≤ s.toSchemesCurvesNs430.length) :
    (s.schemesCurvesDef_40 t hinv).toSchemesCurvesNs430.obj i = s.toSchemesCurvesNs430.obj i :=
  schemes_curves_eq_lem_2416 s t h

theorem schemes_curves_eq_lem_602 (hinv : IdealSchemeStruct56.{u}) {i : ℕ} (h : s.toSchemesCurvesNs430.length < i) :
    (s.schemesCurvesDef_40 t hinv).toSchemesCurvesNs430.obj i =
      t.toSchemesCurvesNs430.obj (i - s.toSchemesCurvesNs430.length) :=
  schemes_curves_eq_lem_2308 s t h

theorem schemes_curves_eq_lem_2702 (hinv : IdealSchemeStruct56.{u}) (h : 0 < t.toSchemesCurvesNs430.length) :
    (s.schemesCurvesDef_40 t hinv).toSchemesCurvesNs430.obj
        (s.toSchemesCurvesNs430.length + t.toSchemesCurvesNs430.length) =
      t.toSchemesCurvesNs430.obj t.toSchemesCurvesNs430.length :=
  schemes_curves_eq_lem_1520 s t h

theorem schemes_curves_eq_lem_3858 (hinv : IdealSchemeStruct56.{u}) (h : 0 < t.toSchemesCurvesNs430.length) :
    (s.schemesCurvesDef_40 t hinv).ideal (s.toSchemesCurvesNs430.length + t.toSchemesCurvesNs430.length) =
      (t.ideal t.toSchemesCurvesNs430.length).comap (eqToHom (schemes_curves_eq_lem_1520 s t h)) := by
  have hgt : s.toSchemesCurvesNs430.length < s.toSchemesCurvesNs430.length + t.toSchemesCurvesNs430.length := by omega
  have key : s.IsIdealLePred6 t (s.toSchemesCurvesNs430.length + t.toSchemesCurvesNs430.length) =
      (t.ideal t.toSchemesCurvesNs430.length).comap (eqToHom (schemes_curves_eq_lem_1520 s t h)) := by
    rw [schemes_curves_eq_lem_3022 s t hgt]
    exact schemes_curves_eq_of_ideal_scheme_lem_1000 (fun n => t.toSchemesCurvesNs430.obj n)
      (fun n => t.ideal n) (by omega) (schemes_curves_eq_lem_2308 s t hgt)
      (schemes_curves_eq_lem_1520 s t h)
  exact key

theorem schemes_curves_eq_lem_972 (hinv : IdealSchemeStruct56.{u}) (h : 0 < t.toSchemesCurvesNs430.length) :
    (s.schemesCurvesDef_40 t hinv).boundary (s.toSchemesCurvesNs430.length + t.toSchemesCurvesNs430.length) =
      (t.boundary t.toSchemesCurvesNs430.length).map
        (fun D => D.comap (eqToHom (schemes_curves_eq_lem_1520 s t h))) := by
  have hgt : s.toSchemesCurvesNs430.length < s.toSchemesCurvesNs430.length + t.toSchemesCurvesNs430.length := by omega
  show s.IsIdealLePred4 t (s.toSchemesCurvesNs430.length + t.toSchemesCurvesNs430.length) =
      (t.boundary t.toSchemesCurvesNs430.length).map
        (fun D => D.comap (eqToHom (schemes_curves_eq_lem_1520 s t h)))
  refine (schemes_curves_eq_lem_1050 s t hgt).trans ?_
  exact schemes_curves_eq_of_ideal_scheme_lem_266
    (A := (s.schemesCurvesDef_854 t).obj (s.toSchemesCurvesNs430.length + t.toSchemesCurvesNs430.length))
    (F := fun n => t.toSchemesCurvesNs430.obj n) (fun n => t.boundary n)
    (s.toSchemesCurvesNs430.length + t.toSchemesCurvesNs430.length - s.toSchemesCurvesNs430.length)
    t.toSchemesCurvesNs430.length (by omega)
    (schemes_curves_eq_lem_2308 s t hgt) (schemes_curves_eq_lem_1520 s t h)

end SchemesCurvesDataNs

end SchemesCurvesNs936

end
