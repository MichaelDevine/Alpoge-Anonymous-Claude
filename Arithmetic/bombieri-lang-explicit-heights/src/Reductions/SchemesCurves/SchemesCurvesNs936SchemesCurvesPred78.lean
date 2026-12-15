import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppSchemePart5
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme52
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936CenterSchemesCurvesNs646
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SplittingIdealIdeal52
import Reductions.SchemesCurves.SchemesCurvesNs936BaseSuppSubsetIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart10
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart7
import Reductions.SchemesCurves.SchemesCurvesNs936AppendIdealIdealLe
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs356
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart11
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

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs246

def IsSchemesCurvesPropPred78 (S : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary) (n : ℕ) : Prop :=
  ∀ (i : ℕ), i < n → ∀ hi : i < (s.boundary s.length).length,
    IsIdealAbsIdealIffPred2 (s.ideal s.length) S.mult ∩
        ((((s.boundary s.length).get ⟨i, hi⟩).support : Set ↥(s.obj s.length))) = ∅

def SchemesCurvesNs510 (S : SchemesCurvesNs932.{u}) (H : S.scheme.IdealSheafData)
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary) (n : ℕ) : Prop :=
  IsSchemesCurvesPropPred78 S s n ∧ (∀ i < s.length, s.center i ≠ ⊤) ∧
    SchemesCurvesNs108 (s.proj 0 ≫ S.schemesCurvesDef_52) [SchemesCurvesNs346.idealAbsDef_30 s H 0]

theorem SchemesCurvesNs510.schemes_curves_prop_of_ideal_lem_148 {S : SchemesCurvesNs932.{u}} {H : S.scheme.IdealSheafData}
    {s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary} {n : ℕ}
    (h : SchemesCurvesNs510 S H s n) : IsSchemesCurvesPropPred78 S s n := h.1

theorem SchemesCurvesNs510.schemes_curves_ne_of_scheme_lem_2 {S : SchemesCurvesNs932.{u}} {H : S.scheme.IdealSheafData}
    {s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary} {n : ℕ}
    (h : SchemesCurvesNs510 S H s n) : ∀ i < s.length, s.center i ≠ ⊤ := h.2.1

theorem SchemesCurvesNs510.schemes_curves_prop_of_ideal_lem_198 {S : SchemesCurvesNs932.{u}}
    {H : S.scheme.IdealSheafData}
    {s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary} {n : ℕ}
    (h : SchemesCurvesNs510 S H s n) :
    SchemesCurvesNs108 (s.proj 0 ≫ S.schemesCurvesDef_52) [SchemesCurvesNs346.idealAbsDef_30 s H 0] := h.2.2

private theorem schemes_curves_ne_of_ideal_supp_lem_4 {X : Scheme.{u}} {J : X.IdealSheafData}
    (h : ((J.support : Set ↥X)).Nonempty) : J ≠ ⊤ := by
  intro hc
  obtain ⟨x, hx⟩ := h
  rw [hc] at hx
  have h1 : (1 : ℕ∞) ≤ idealIdealDef_62 (⊤ : X.IdealSheafData) x :=
    (supp_iff_of_ideal_lem_12 (⊤ : X.IdealSheafData) x).2 hx
  rw [ideal_eq_zero_lem_46] at h1
  exact absurd h1 (by simp)

private theorem schemes_curves_ne_of_ideal_scheme_lem_6 {X Y : Scheme.{u}} (e : X ≅ Y) (J : Y.IdealSheafData)
    (matrix_eq_zero_lem_168 : J ≠ ⊤) : J.comap e.hom ≠ ⊤ := by
  have hs : ((J.support : Set ↥Y)).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hc
    exact matrix_eq_zero_lem_168 ((AlgebraicGeometry.Scheme.IdealSheafData.supp_iff_of_ideal_scheme_lem_10 J).2 hc)
  obtain ⟨y, hy⟩ := hs
  have h2 : e.hom (e.inv y) = y := by simp
  have h3 : e.hom.base (e.inv.base y) ∈ J.support := by
    rw [show e.hom.base (e.inv.base y) = y from h2]
    exact hy
  have h4 : e.inv.base y ∈ (J.comap e.hom).support :=
    AlgebraicGeometry.Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.2 h3
  exact schemes_curves_ne_of_ideal_supp_lem_4 ⟨e.inv.base y, h4⟩

private theorem schemes_curves_ne_of_ideal_scheme_lem_8 {X Y : Scheme.{u}} (h : X = Y)
    (J : Y.IdealSheafData) (matrix_eq_zero_lem_168 : J ≠ ⊤) : J.comap (eqToHom h) ≠ ⊤ :=
  schemes_curves_ne_of_ideal_scheme_lem_6 (eqToIso h) J matrix_eq_zero_lem_168

private theorem schemes_curves_ne_of_ideal_scheme_lem_14 {X Y : Scheme.{u}} (e : X ≅ Y)
    (J : X.IdealSheafData) (matrix_eq_zero_lem_168 : J ≠ ⊤) : J.comap e.inv ≠ ⊤ :=
  schemes_curves_ne_of_ideal_scheme_lem_6 e.symm J matrix_eq_zero_lem_168

private theorem supp_eq_of_ideal_lem {X : Scheme.{u}} {I I' D D' : X.IdealSheafData}
    {m : ℕ} (hI : I = I') (hD : D = D')
    (h : IsIdealAbsIdealIffPred2 I' m ∩ (D'.support : Set ↥X) = ∅) :
    IsIdealAbsIdealIffPred2 I m ∩ (D.support : Set ↥X) = ∅ := by
  subst hI
  subst hD
  exact h

private theorem supp_eq_of_ideal_lem_6 {X Y : Scheme.{u}} (hinv : IdealSchemeStruct56.{u})
    (e : X ≅ Y) (I D : Y.IdealSheafData) (m : ℕ)
    (h : IsIdealAbsIdealIffPred2 I m ∩ (D.support : Set ↥Y) = ∅) :
    IsIdealAbsIdealIffPred2 (I.comap e.hom) m ∩ ((D.comap e.hom).support : Set ↥X) = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hx1, hx2⟩
  rw [hinv.schemes_curves_eq_of_ideal_scheme_lem_246 e I m] at hx1
  have h_mem_hyp_1910 : x ∈ (D.comap e.hom).support := hx2
  have h_supp_mem_hyp_6 : e.hom.base x ∈ D.support :=
    AlgebraicGeometry.Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.1 h_mem_hyp_1910
  have hmem : e.hom.base x ∈ IsIdealAbsIdealIffPred2 I m ∩ (D.support : Set ↥Y) := ⟨hx1, h_supp_mem_hyp_6⟩
  rw [h] at hmem
  exact hmem

private theorem supp_eq_of_ideal_lem_2 {X Y : Scheme.{u}} (hinv : IdealSchemeStruct56.{u})
    (h : X = Y) (I D : Y.IdealSheafData) (m : ℕ)
    (hsep : IsIdealAbsIdealIffPred2 I m ∩ (D.support : Set ↥Y) = ∅) :
    IsIdealAbsIdealIffPred2 (I.comap (eqToHom h)) m ∩ ((D.comap (eqToHom h)).support : Set ↥X) = ∅ :=
  supp_eq_of_ideal_lem_6 hinv (eqToIso h) I D m hsep

private theorem supp_eq_of_ideal_lem_4 {X Y : Scheme.{u}} (hinv : IdealSchemeStruct56.{u})
    (e : X ≅ Y) (I D : Y.IdealSheafData) (m : ℕ)
    (h : IsIdealAbsIdealIffPred2 (I.comap e.hom) m ∩ ((D.comap e.hom).support : Set ↥X) = ∅) :
    IsIdealAbsIdealIffPred2 I m ∩ (D.support : Set ↥Y) = ∅ := by
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hy1, hy2⟩
  have h2 : e.hom (e.inv y) = y := by simp
  have linear_recurrence_eq_lem_486 : e.inv.base y ∈ IsIdealAbsIdealIffPred2 (I.comap e.hom) m := by
    rw [hinv.schemes_curves_eq_of_ideal_scheme_lem_246 e I m]
    show e.hom.base (e.inv.base y) ∈ IsIdealAbsIdealIffPred2 I m
    rw [show e.hom.base (e.inv.base y) = y from h2]
    exact hy1
  have linear_recurrence_eq_lem_500 : e.inv.base y ∈ ((D.comap e.hom).support : Set ↥X) := by
    have h_step_hyp_36740 : e.hom.base (e.inv.base y) ∈ D.support := by
      rw [show e.hom.base (e.inv.base y) = y from h2]
      exact hy2
    exact AlgebraicGeometry.Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.2 h_step_hyp_36740
  have hmem : e.inv.base y ∈
      IsIdealAbsIdealIffPred2 (I.comap e.hom) m ∩ ((D.comap e.hom).support : Set ↥X) := ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩
  rw [h] at hmem
  exact hmem

private theorem schemes_curves_eq_lem_1626 {α : Type*} {L L' : List α} (h : L = L') (n : ℕ)
    (hn : n < L.length) (hn' : n < L'.length) : L[n]'hn = L'[n]'hn' := by
  subst h
  rfl

private theorem schemes_curves_lt_lem_150 {α β : Type*} (f : α → β) :
    ∀ (L : List α) (n : ℕ) (hn : n < L.length) (hn' : n < (L.map f).length),
      (L.map f)[n]'hn' = f (L[n]'hn) := by
  intro L
  induction L with
  | nil =>
      intro n hn _
      exact absurd hn (Nat.not_lt_zero n)
  | cons a L ih =>
      intro n hn hn'
      cases n with
      | zero => rfl
      | succ r =>
          have h1 : r < L.length := by
            simp only [List.length_cons] at hn
            omega
          have h2 : r < (L.map f).length := by
            simp only [List.length_map, List.length_cons] at hn' ⊢
            omega
          exact ih r h1 h2

private theorem schemes_curves_lt_lem_98 {α β : Type*} (f : α → β) :
    ∀ (L : List α) (R : List β) (n : ℕ) (hn : n < L.length)
      (hn' : n < (L.map f ++ R).length), (L.map f ++ R)[n]'hn' = f (L[n]'hn) := by
  intro L
  induction L with
  | nil =>
      intro R n hn _
      exact absurd hn (Nat.not_lt_zero n)
  | cons a L ih =>
      intro R n hn hn'
      cases n with
      | zero => rfl
      | succ r =>
          have h1 : r < L.length := by
            simp only [List.length_cons] at hn
            omega
          have h2 : r < (L.map f ++ R).length := by
            simp only [List.length_append, List.length_map, List.length_cons] at hn' ⊢
            omega
          exact ih R r h1 h2

private theorem schemes_curves_eq_of_ideal_scheme_lem_980 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (u : SchemesCurvesDataNs p I m E) (i : ℕ) (hi : i ≤ u.length) (n : ℕ) (hn : n < E.length)
    (hn' : n < (u.boundary i).length) :
    (u.boundary i)[n]'hn' = u.convex_measure_le_lem_14 i (E[n]'hn) := by
  have h1 : u.boundary i = E.map (u.convex_measure_le_lem_14 i) ++ u.idealAbsDef_24 ([] : List X.IdealSheafData) i := by
    rw [← SchemesCurvesDataNs.schemes_curves_eq_lem_1266 u i hi]
    exact SchemesCurvesNs430.ideal_eq_of_scheme_lem_108 u.toSchemesCurvesNs430 E i
  have h2 : n < (E.map (u.convex_measure_le_lem_14 i) ++ u.idealAbsDef_24 ([] : List X.IdealSheafData) i).length := by
    rw [← h1]
    exact hn'
  rw [schemes_curves_eq_lem_1626 h1 n hn' h2]
  exact schemes_curves_lt_lem_98 (u.convex_measure_le_lem_14 i) E
    (u.idealAbsDef_24 ([] : List X.IdealSheafData) i) n hn h2

private theorem schemes_curves_subset_of_ideal_scheme_lem_22 (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) {k : Type u} [Field k]
    {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : SchemesCurvesDataNs p I m E)
    (t : SchemesCurvesDataNs (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : IdealSchemeStruct56.{u}) (r : ℕ) (hr : r < (s.schemesCurvesDef_40 t hinv).length) :
    IsIdealAbsIdealIffPred2 ((s.schemesCurvesDef_40 t hinv).ideal (r + 1)) m ⊆
      ⇑((s.schemesCurvesDef_40 t hinv).map r) ⁻¹' IsIdealAbsIdealIffPred2 ((s.schemesCurvesDef_40 t hinv).ideal r) m := by
  have hlen := SchemesCurvesDataNs.schemes_curves_le_lem_390 s t hinv
  have h_lt_hyp_1348 : r < (s.schemesCurvesDef_854 t).length := by
    rw [SchemesCurvesDataNs.schemes_curves_eq_lem_1306]
    omega
  have hb : SchemesCurvesNs742 ((s.schemesCurvesDef_40 t hinv).map r) ((s.schemesCurvesDef_40 t hinv).center r) :=
    (s.schemesCurvesDef_40 t hinv).prop_fld_1030 r hr
  have heq : idealIdealSchemeDef_24 ((s.schemesCurvesDef_40 t hinv).map r) ((s.schemesCurvesDef_40 t hinv).center r) ^ m *
      (s.schemesCurvesDef_40 t hinv).ideal (r + 1)
        = ((s.schemesCurvesDef_40 t hinv).ideal r).comap ((s.schemesCurvesDef_40 t hinv).map r) :=
    SchemesCurvesDataNs.schemes_curves_eq_lem_2864 s t hinv r h_lt_hyp_1348
  have hsupp : (((s.schemesCurvesDef_40 t hinv).center r).support : Set ↥((s.schemesCurvesDef_40 t hinv).obj r)) ⊆
      IsIdealAbsIdealIffPred2 ((s.schemesCurvesDef_40 t hinv).ideal r) m :=
    SchemesCurvesDataNs.supp_subset_lem_24 s t hinv r h_lt_hyp_1348
  exact h_eq_hyp_2502.val_fld_592 ((s.schemesCurvesDef_40 t hinv).map r) ((s.schemesCurvesDef_40 t hinv).center r) hb
    ((s.schemesCurvesDef_40 t hinv).ideal r) ((s.schemesCurvesDef_40 t hinv).ideal (r + 1)) m heq hsupp

private theorem schemes_curves_prop_of_ideal_lem_248 (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (hinv : IdealSchemeStruct56.{u})
    (S : SchemesCurvesNs932.{u}) (H : S.scheme.IdealSheafData) (hH : SchemesCurvesNs108 S.schemesCurvesDef_52 [H])
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (t : SchemesCurvesDataNs (s.proj s.length ≫ S.schemesCurvesDef_52) (s.ideal s.length) S.mult
      (s.boundary s.length))
    (j : ℕ) (hj : j < S.boundary.length) (hbj : j < (s.boundary s.length).length)
    (h_step_hyp_52744 : SchemesCurvesNs510 S H s j)
    (hN : ∀ i, i ≤ t.length → AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (K : ∀ r : ℕ, (t.obj r).IdealSheafData)
    (h0 : K 0 = ((s.boundary s.length)[j]'hbj).comap t.isoZero.hom)
    (core_arithmetic_exists_lem_630 : ∀ r, r < t.length →
      K (r + 1) = idealIdealSchemeDef_4 (t.map r) (t.center r) (K r) ∨
        K (r + 1) = (K r).comap (t.map r))
    (h_separable_hyp_22 : ∀ r, r = t.length →
      IsIdealAbsIdealIffPred2 (t.ideal r) S.mult ∩ ((K r).support : Set ↥(t.obj r)) = ∅)
    (h_step_hyp_60468 : ∀ r, r < t.length → t.center r ≠ ⊤) :
    SchemesCurvesNs510 S H (s.schemesCurvesDef_40 t hinv) (j + 1) := by
  have hsub : ∀ r, r ≤ t.length →
      ((t.convex_measure_le_lem_14 r ((s.boundary s.length)[j]'hbj)).support : Set ↥(t.obj r)) ⊆
        ((K r).support : Set ↥(t.obj r)) := by
    intro r hr
    exact SchemesCurvesNs430.supp_subset_of_ideal_scheme_lem_22 t.toSchemesCurvesNs430 hN
      ((s.boundary s.length)[j]'hbj) K h0 core_arithmetic_exists_lem_630 r hr
  have h_le_hyp_9210 : ∀ r, r ≤ t.length →
      IsIdealAbsIdealIffPred2 (t.ideal r) S.mult ∩ ((K r).support : Set ↥(t.obj r)) = ∅ →
      IsIdealAbsIdealIffPred2 (t.ideal r) S.mult ∩
        ((t.convex_measure_le_lem_14 r ((s.boundary s.length)[j]'hbj)).support : Set ↥(t.obj r)) = ∅ := by
    intro r hr hsep
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hx1, hx2⟩
    have hmem : x ∈ IsIdealAbsIdealIffPred2 (t.ideal r) S.mult ∩ ((K r).support : Set ↥(t.obj r)) :=
      ⟨hx1, hsub r hr hx2⟩
    rw [hsep] at hmem
    exact hmem
  have h_eq_hyp_3970 : (s.schemesCurvesDef_40 t hinv).length = s.length + t.length :=
    SchemesCurvesDataNs.schemes_curves_le_lem_390 s t hinv
  have hsle : s.length ≤ (s.schemesCurvesDef_40 t hinv).length := by omega
  have hdesc : ∀ r, r < (s.schemesCurvesDef_40 t hinv).length →
      IsIdealAbsIdealIffPred2 ((s.schemesCurvesDef_40 t hinv).ideal (r + 1)) S.mult ⊆
        ⇑((s.schemesCurvesDef_40 t hinv).map r) ⁻¹' IsIdealAbsIdealIffPred2 ((s.schemesCurvesDef_40 t hinv).ideal r) S.mult :=
    fun r hr => schemes_curves_subset_of_ideal_scheme_lem_22 h_eq_hyp_2502 s t hinv r hr
  have h_le_hyp_5746 : ∀ r, r ≤ (s.schemesCurvesDef_40 t hinv).length →
      ((s.schemesCurvesDef_40 t hinv).boundary r).length = S.boundary.length + r :=
    fun r hr => SchemesCurvesDataNs.schemes_curves_eq_lem_14 (s.schemesCurvesDef_40 t hinv) r hr
  have h_eq_hyp_3474 : (s.schemesCurvesDef_854 t).obj s.length = s.obj s.length :=
    SchemesCurvesDataNs.schemes_curves_eq_lem_2416 s t (le_refl s.length)
  have h_eq_hyp_4574 : (s.schemesCurvesDef_40 t hinv).ideal s.length = (s.ideal s.length).comap (eqToHom h_eq_hyp_3474) := by
    rw [SchemesCurvesDataNs.schemes_curves_eq_lem_3920 s t hinv s.length,
      SchemesCurvesDataNs.schemes_curves_eq_lem_1996 s t (le_refl s.length)]
  have h_step_hyp_45490 : (s.schemesCurvesDef_40 t hinv).boundary s.length
      = (s.boundary s.length).map (fun D => D.comap (eqToHom h_eq_hyp_3474)) := by
    rw [SchemesCurvesDataNs.schemes_curves_eq_lem_90 s t hinv s.length,
      SchemesCurvesDataNs.schemes_curves_eq_lem_1628 s t (le_refl s.length)]
  have h_step_hyp_5292 : ∀ (i : ℕ) (hiS : i < (s.boundary s.length).length)
      (hiU : i < ((s.schemesCurvesDef_40 t hinv).boundary s.length).length),
      IsIdealAbsIdealIffPred2 (s.ideal s.length) S.mult ∩
          (((s.boundary s.length)[i]'hiS).support : Set ↥(s.obj s.length)) = ∅ →
        IsIdealAbsIdealIffPred2 ((s.schemesCurvesDef_40 t hinv).ideal s.length) S.mult ∩
          ((((s.schemesCurvesDef_40 t hinv).boundary s.length)[i]'hiU).support :
            Set ↥((s.schemesCurvesDef_40 t hinv).obj s.length)) = ∅ := by
    intro i hiS hiU hsep
    have h_lt_hyp_10 : i < ((s.boundary s.length).map
        (fun D => D.comap (eqToHom h_eq_hyp_3474))).length := by simpa using hiS
    have h_step_hyp_14202 : ((s.schemesCurvesDef_40 t hinv).boundary s.length)[i]'hiU
        = ((s.boundary s.length)[i]'hiS).comap (eqToHom h_eq_hyp_3474) :=
      (schemes_curves_eq_lem_1626 h_step_hyp_45490 i hiU h_lt_hyp_10).trans
        (schemes_curves_lt_lem_150
          (fun D : (s.obj s.length).IdealSheafData => D.comap (eqToHom h_eq_hyp_3474))
          (s.boundary s.length) i hiS h_lt_hyp_10)
    exact supp_eq_of_ideal_lem h_eq_hyp_4574 h_step_hyp_14202
      (supp_eq_of_ideal_lem_2 hinv h_eq_hyp_3474 (s.ideal s.length)
        ((s.boundary s.length)[i]'hiS) S.mult hsep)
  have hmid : ∀ (h_lt_hyp_728 : j < ((s.schemesCurvesDef_40 t hinv).boundary (s.length + t.length)).length),
      IsIdealAbsIdealIffPred2 ((s.schemesCurvesDef_40 t hinv).ideal (s.length + t.length)) S.mult ∩
        ((((s.schemesCurvesDef_40 t hinv).boundary (s.length + t.length))[j]'h_lt_hyp_728).support :
          Set ↥((s.schemesCurvesDef_40 t hinv).obj (s.length + t.length))) = ∅ := by
    intro h_lt_hyp_728
    rcases Nat.eq_zero_or_pos t.length with hz | hpos
    · have hI0 : t.ideal 0 = (s.ideal s.length).comap t.isoZero.hom := t.matrix_linear_eq_zero_of_mvpoly_poly_lem_48
      have h_step_hyp_37864 : IsIdealAbsIdealIffPred2 (s.ideal s.length) S.mult ∩
          (((s.boundary s.length)[j]'hbj).support : Set ↥(s.obj s.length)) = ∅ := by
        refine supp_eq_of_ideal_lem_4 hinv t.isoZero (s.ideal s.length)
          ((s.boundary s.length)[j]'hbj) S.mult ?_
        have h1 := h_le_hyp_9210 0 (Nat.zero_le _) (h_separable_hyp_22 0 hz.symm)
        rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_216] at h1
        exact supp_eq_of_ideal_lem hI0.symm rfl h1
      have h_lt_hyp_1090 : j < ((s.schemesCurvesDef_40 t hinv).boundary s.length).length := by
        have h := h_le_hyp_5746 s.length hsle
        omega
      exact (s.schemesCurvesDef_40 t hinv).supp_le_lem_34 hdesc hj hsle
        (h_step_hyp_5292 j hbj h_lt_hyp_1090 h_step_hyp_37864) (s.length + t.length) (Nat.le_add_right _ _)
        (le_of_eq h_eq_hyp_3970.symm)
    · have h_eq_hyp_3402 : (s.schemesCurvesDef_854 t).obj (s.length + t.length) = t.obj t.length :=
        SchemesCurvesDataNs.schemes_curves_eq_lem_1520 s t hpos
      have h_step_hyp_28112 : (s.schemesCurvesDef_40 t hinv).ideal (s.length + t.length)
          = (t.ideal t.length).comap (eqToHom h_eq_hyp_3402) :=
        SchemesCurvesDataNs.schemes_curves_eq_lem_3858 s t hinv hpos
      have h_step_hyp_46494 : (s.schemesCurvesDef_40 t hinv).boundary (s.length + t.length)
          = (t.boundary t.length).map (fun D => D.comap (eqToHom h_eq_hyp_3402)) :=
        SchemesCurvesDataNs.schemes_curves_eq_lem_972 s t hinv hpos
      have h_lt_hyp_1858 : j < (t.boundary t.length).length := by
        have h := SchemesCurvesDataNs.schemes_curves_eq_lem_14 t t.length (le_refl t.length)
        omega
      have h_lt_hyp_1636 : j < ((t.boundary t.length).map
          (fun D => D.comap (eqToHom h_eq_hyp_3402))).length := by simpa using h_lt_hyp_1858
      have h_step_hyp_14624 : ((s.schemesCurvesDef_40 t hinv).boundary (s.length + t.length))[j]'h_lt_hyp_728
          = ((t.boundary t.length)[j]'h_lt_hyp_1858).comap (eqToHom h_eq_hyp_3402) :=
        (schemes_curves_eq_lem_1626 h_step_hyp_46494 j h_lt_hyp_728 h_lt_hyp_1636).trans
          (schemes_curves_lt_lem_150
            (fun D : (t.obj t.length).IdealSheafData => D.comap (eqToHom h_eq_hyp_3402))
            (t.boundary t.length) j h_lt_hyp_1858 h_lt_hyp_1636)
      have h_subset_hyp_228 : (t.boundary t.length)[j]'h_lt_hyp_1858
          = t.convex_measure_le_lem_14 t.length ((s.boundary s.length)[j]'hbj) :=
        schemes_curves_eq_of_ideal_scheme_lem_980 t t.length (le_refl t.length) j hbj h_lt_hyp_1858
      refine supp_eq_of_ideal_lem h_step_hyp_28112 h_step_hyp_14624 ?_
      refine supp_eq_of_ideal_lem_2 hinv h_eq_hyp_3402 (t.ideal t.length)
        ((t.boundary t.length)[j]'h_lt_hyp_1858) S.mult ?_
      exact supp_eq_of_ideal_lem rfl h_subset_hyp_228
        (h_le_hyp_9210 t.length (le_refl t.length) (h_separable_hyp_22 t.length rfl))
  have htop : ∀ (h_lt_hyp_728 : j < ((s.schemesCurvesDef_40 t hinv).boundary ((s.schemesCurvesDef_40 t hinv).length)).length),
      IsIdealAbsIdealIffPred2 ((s.schemesCurvesDef_40 t hinv).ideal ((s.schemesCurvesDef_40 t hinv).length)) S.mult ∩
        ((((s.schemesCurvesDef_40 t hinv).boundary ((s.schemesCurvesDef_40 t hinv).length))[j]'h_lt_hyp_728).support :
          Set ↥((s.schemesCurvesDef_40 t hinv).obj ((s.schemesCurvesDef_40 t hinv).length))) = ∅ := by
    intro h_lt_hyp_728
    have h_lt_hyp_864 : j < ((s.schemesCurvesDef_40 t hinv).boundary (s.length + t.length)).length := by
      have h := h_le_hyp_5746 (s.length + t.length) (le_of_eq h_eq_hyp_3970.symm)
      omega
    exact (s.schemesCurvesDef_40 t hinv).supp_le_lem_34 hdesc hj (le_of_eq h_eq_hyp_3970.symm)
      (hmid h_lt_hyp_864) ((s.schemesCurvesDef_40 t hinv).length) (le_of_eq h_eq_hyp_3970.symm) (le_refl _)
  refine ⟨?_, ?_, schemes_curves_prop_of_ideal_lem_168 S (s.schemesCurvesDef_40 t hinv) H hH⟩
  · intro i hi hii
    simp only [List.get_eq_getElem]
    rcases Nat.lt_or_ge i j with hij | hij
    · have h_lt_hyp_1496 : i < S.boundary.length := lt_trans hij hj
      have h_lt_hyp_1474 : i < ((s.schemesCurvesDef_40 t hinv).boundary s.length).length := by
        have h := h_le_hyp_5746 s.length hsle
        omega
      have hiS : i < (s.boundary s.length).length := by
        have h := SchemesCurvesDataNs.schemes_curves_eq_lem_14 s s.length (le_refl s.length)
        omega
      have hbase : IsIdealAbsIdealIffPred2 (s.ideal s.length) S.mult ∩
          (((s.boundary s.length)[i]'hiS).support : Set ↥(s.obj s.length)) = ∅ := by
        have h := h_step_hyp_52744.1 i hij hiS
        simp only [List.get_eq_getElem] at h
        exact h
      exact (s.schemesCurvesDef_40 t hinv).supp_le_lem_34 hdesc h_lt_hyp_1496 hsle
        (h_step_hyp_5292 i hiS h_lt_hyp_1474 hbase) ((s.schemesCurvesDef_40 t hinv).length) hsle (le_refl _)
    · have h_step_hyp_4188 : i = j := by omega
      subst h_step_hyp_4188
      exact htop hii
  · intro r hr
    rw [SchemesCurvesDataNs.schemes_curves_eq_lem_806]
    rcases lt_trichotomy r s.length with h | h | h
    · rw [SchemesCurvesDataNs.schemes_curves_eq_lem_1248 s t h]
      exact schemes_curves_ne_of_ideal_scheme_lem_8 _ _ (h_step_hyp_52744.2.1 r h)
    · subst h
      rw [SchemesCurvesDataNs.schemes_curves_eq_lem_3292 s t]
      have hpos : 0 < t.length := by omega
      exact schemes_curves_ne_of_ideal_scheme_lem_8 _ _
        (schemes_curves_ne_of_ideal_scheme_lem_14 t.isoZero (t.center 0) (h_step_hyp_60468 0 hpos))
    · rw [SchemesCurvesDataNs.schemes_curves_eq_lem_1592 s t h]
      have hlt : r - s.length < t.length := by omega
      exact schemes_curves_ne_of_ideal_scheme_lem_8 _ _ (h_step_hyp_60468 (r - s.length) hlt)

theorem schemes_curves_prop_of_ideal_lem_302 (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (hinv : IdealSchemeStruct56.{u})
    (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → SchemesCurvesNs54.{u})
    (B : SchemesCurvesNs54.{u}) (hspec : ∀ j : ℕ, SchemesCurvesNs880 P j (A j) B)
    (T : SchemesCurvesNs932.{u}) (h_step_hyp_50318 : P T.dim) (S : SchemesCurvesNs932.{u}) (hV : S.CoreArithmeticModelNs)
    (hO : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ (S.mult : ℕ∞)) (h_step_hyp_34806 : S.dim ≤ T.dim)
    (H : S.scheme.IdealSheafData) (hH : SchemesCurvesNs108 S.schemesCurvesDef_52 [H])
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (j : ℕ) (hj : j < S.boundary.length) (h_step_hyp_52744 : SchemesCurvesNs510 S H s j) :
    SchemesCurvesNs510 S H
      (SchemesCurvesNs346.idealDef_188 hinv T (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T) S s [] 0 j) (j + 1) := by
  classical
  have hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52) :=
    schemes_curves_finite_lem_52 h_eq_hyp_2502 S hV s s.length (le_refl s.length)
  have hm : 1 ≤ S.mult := hV.one_le_mult
  have hbj : j < (s.boundary s.length).length := by
    have h := SchemesCurvesDataNs.schemes_curves_eq_lem_14 s s.length (le_refl s.length)
    omega
  have h_step_hyp_11314 : SchemesCurvesNs108 (s.proj s.length ≫ S.schemesCurvesDef_52) (s.boundary s.length) := by
    have h := (h_eq_hyp_2502.val_fld_2082 S hV s.schemesCurvesDef_138 s.length (le_refl s.length)).val_fld_1686
    simp at h
    with_unfolding_all exact h
  have h_step_hyp_47574 : SchemesCurvesNs108 (s.proj s.length ≫ S.schemesCurvesDef_52)
      (([] : List ((s.obj s.length)).IdealSheafData) ++ (s.boundary s.length).drop 0) := by
    simpa using h_step_hyp_11314
  have hVc : (SchemesCurvesNs504.idealDef_54 S s hft [] 0).CoreArithmeticModelNs :=
    schemes_curves_prop_of_ideal_lem_18 h_eq_hyp_2502 S hV s hft [] 0 h_step_hyp_47574
  have h_le_hyp_13746 : (SchemesCurvesNs504.idealDef_54 S s hft [] 0).dim ≤ T.dim := by
    have h1 := h_eq_hyp_2502.val_fld_4482 S hV s.schemesCurvesDef_138 s.length (le_refl s.length)
    have h2 : (SchemesCurvesNs504.idealDef_54 S s hft [] 0).dim ≤ S.dim := by
      with_unfolding_all exact h1
    exact le_trans h2 h_step_hyp_34806
  have h_step_hyp_33864 : P (SchemesCurvesNs504.idealDef_54 S s hft [] 0).dim := hmono _ _ h_le_hyp_13746 h_step_hyp_50318
  have h_mem_hyp_3060 := SchemesCurvesNs182.schemes_curves_prop_of_ideal_lem_58 h_eq_hyp_2502 S hV hm hO s hft [] 0 hVc
  have h_step_hyp_8570 := SchemesCurvesNs182.schemes_curves_prop_of_ideal_lem_244 h_eq_hyp_2502 S hV hm hO s hft [] 0 hVc
  have h_eq_hyp_2508 : (SchemesCurvesNs504.idealDef_54 S s hft [] 0).boundary = s.boundary s.length := by
    rw [SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_4]
    simp
  have h_lt_hyp_1822 : j < (SchemesCurvesNs504.idealDef_54 S s hft [] 0).boundary.length := by
    rw [h_eq_hyp_2508]
    exact hbj
  have h_step_hyp_21996 : j < (([] : List ((s.obj s.length)).IdealSheafData)
      ++ (s.boundary s.length).drop 0).length := by simpa using hbj
  have h_mem_hyp_842 : ∀ D ∈ (s.boundary s.length).take 0,
      IsIdealAbsIdealIffPred2 (s.ideal s.length) S.mult ∩ (D.support : Set ↥(s.obj s.length)) = ∅ := by
    intro D hD
    simp at hD
  obtain ⟨artin_galois_eq_lem_782, h_step_hyp_13646, hcos⟩ := SchemesCurvesNs182.schemes_curves_prop_lem_126 h_eq_hyp_2502 hinv T P A B j (hspec j)
    (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T) (fun _ _ _ => rfl) S hV hm hO s [] 0 hft h_le_hyp_13746 h_step_hyp_33864 hVc
    h_step_hyp_21996 h_mem_hyp_842
  obtain ⟨CoreArithmeticNs1746, bv, _, val_fld_1540, _, val_fld_4990, val_fld_3622, h_le_hyp_4848, _⟩ :=
    (hspec j).shape (SchemesCurvesNs504.idealDef_54 S s hft [] 0) hVc h_step_hyp_33864 h_mem_hyp_3060 h_step_hyp_8570 h_lt_hyp_1822
  have h_eq_hyp_5016 : ((SchemesCurvesNs504.idealDef_54 S s hft [] 0).boundary.get ⟨j, h_lt_hyp_1822⟩)
      = (s.boundary s.length)[j]'hbj := by
    simp only [List.get_eq_getElem]
    exact schemes_curves_eq_lem_1626 h_eq_hyp_2508 j h_lt_hyp_1822 hbj
  rw [h_step_hyp_13646]
  refine schemes_curves_prop_of_ideal_lem_248 h_eq_hyp_2502 hinv S H hH s _ j hj hbj h_step_hyp_52744 ?_ CoreArithmeticNs1746 ?_ ?_ ?_ ?_
  · intro i hi
    exact schemes_curves_prop_of_ideal_lem_208 h_eq_hyp_2502 S hV s hft [] 0 hVc
      (A j (SchemesCurvesNs504.idealDef_54 S s hft [] 0)) i hi
  · rw [val_fld_1540, h_eq_hyp_5016]
    with_unfolding_all rfl
  · intro r hr
    by_cases hb : bv = true ∧ r = 0
    · obtain ⟨hb1, hb2⟩ := hb
      subst hb2
      exact Or.inr (val_fld_4990 hb1).2.2
    · exact Or.inl (val_fld_3622 r hr hb)
  · intro r h_eq_hyp_2206
    have hrr' : r = (A j (SchemesCurvesNs504.idealDef_54 S s hft [] 0)).length := h_eq_hyp_2206
    subst hrr'
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hx1, hx2⟩
    have hc := hcos ((A j (SchemesCurvesNs504.idealDef_54 S s hft [] 0)).length) (le_refl _)
    have h_step_hyp_8388 : x ∈ IsIdealAbsIdealIffPred2
        ((SchemesCurvesNs430.schemesCurvesDef_538 (A j (SchemesCurvesNs504.idealDef_54 S s hft [] 0)).toSchemesCurvesNs174).idealAbsDef_8
          (s.ideal s.length) S.mult ((A j (SchemesCurvesNs504.idealDef_54 S s hft [] 0)).length))
        S.mult := hx1
    rw [hc] at h_step_hyp_8388
    have hmem : x ∈ IsIdealAbsIdealIffPred2
        (SchemesCurvesNs590.idealDef_48 (A j (SchemesCurvesNs504.idealDef_54 S s hft [] 0)))
        (SchemesCurvesNs504.idealDef_54 S s hft [] 0).mult ∩
        (((CoreArithmeticNs1746 ((A j (SchemesCurvesNs504.idealDef_54 S s hft [] 0)).length)).support) :
          Set ↥((A j (SchemesCurvesNs504.idealDef_54 S s hft [] 0)).IsAbsEqPred4
            ((A j (SchemesCurvesNs504.idealDef_54 S s hft [] 0)).length))) := ⟨h_step_hyp_8388, hx2⟩
    rw [h_le_hyp_4848] at hmem
    exact hmem
  · intro r hr htop
    exact ((hspec j).center_nonempty (SchemesCurvesNs504.idealDef_54 S s hft [] 0) hVc h_step_hyp_33864 h_mem_hyp_3060 h_step_hyp_8570
      h_lt_hyp_1822 r hr).ne_empty
      ((AlgebraicGeometry.Scheme.IdealSheafData.supp_iff_of_ideal_scheme_lem_10 _).1 htop)

abbrev schemesCurvesDef_800 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) (hinv : IdealSchemeStruct56.{u})
    (A : ℕ → SchemesCurvesNs54.{u}) (j : ℕ) :
    SchemesCurvesDataNs (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).schemesCurvesDef_52
      (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).ideal (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).mult
      (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).boundary :=
  SchemesCurvesNs346.idealAbsDef_2 hinv T (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T)
    (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176) j

abbrev schemesCurvesDef_316 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) (hinv : IdealSchemeStruct56.{u})
    (A : ℕ → SchemesCurvesNs54.{u}) :
    SchemesCurvesDataNs (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).schemesCurvesDef_52
      (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).ideal (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).mult
      (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).boundary :=
  schemesCurvesDef_800 T core_arithmetic_eq_lem_15176 hinv A (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).boundary.length

abbrev schemesCurvesDef_804 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) (hinv : IdealSchemeStruct56.{u})
    (A : ℕ → SchemesCurvesNs54.{u})
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((schemesCurvesDef_316 T core_arithmetic_eq_lem_15176 hinv A).proj (schemesCurvesDef_316 T core_arithmetic_eq_lem_15176 hinv A).length ≫
        (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).schemesCurvesDef_52)) : SchemesCurvesNs932.{u} :=
  SchemesCurvesNs504.idealDef_54 (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176) (schemesCurvesDef_316 T core_arithmetic_eq_lem_15176 hinv A) hft
    [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T core_arithmetic_eq_lem_15176 hinv A) (SchemesCurvesNs504.idealDef_108 T core_arithmetic_eq_lem_15176)]
    (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).boundary.length

theorem schemes_curves_prop_lem_518 (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (hinv : IdealSchemeStruct56.{u})
    (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → SchemesCurvesNs54.{u})
    (B : SchemesCurvesNs54.{u}) (hspec : ∀ j : ℕ, SchemesCurvesNs880 P j (A j) B)
    (T : SchemesCurvesNs932.{u}) (h : SchemesCurvesNs308.MatrixLinearNs104 P T)
    (j : ℕ) (hj : j ≤ (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length) :
    SchemesCurvesNs510 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid)
      (SchemesCurvesNs504.idealDef_108 T h.valid) (schemesCurvesDef_800 T h.valid hinv A j) j := by
  revert hj
  induction j with
  | zero =>
      intro _
      have h0 : schemesCurvesDef_800 T h.valid hinv A 0
          = idealSchemeDef_94 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).schemesCurvesDef_52
              (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).ideal
              (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).mult
              (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary :=
        SchemesCurvesNs504.schemes_curves_eq_lem_340 hinv T (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T)
          (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid)
      refine And.intro ?_ (And.intro ?_ ?_)
      · intro i hi
        exact absurd hi (Nat.not_lt_zero i)
      · rw [h0]
        intro i hi
        exact absurd hi (Nat.not_lt_zero i)
      · exact schemes_curves_prop_of_ideal_lem_168 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid)
          (schemesCurvesDef_800 T h.valid hinv A 0) (SchemesCurvesNs504.idealDef_108 T h.valid)
          (schemes_curves_prop_lem_562 h_eq_hyp_2502 P T h)
  | succ n ih =>
      intro hj
      have hn : n < (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length := hj
      have h_step_hyp_52744 := ih (Nat.le_of_succ_le hj)
      have hsucc : schemesCurvesDef_800 T h.valid hinv A (n + 1)
          = SchemesCurvesNs346.idealDef_188 hinv T (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T)
              (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid) (schemesCurvesDef_800 T h.valid hinv A n) [] 0 n :=
        SchemesCurvesNs504.schemes_curves_eq_lem_2236 hinv T (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T)
          (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid) n
      rw [hsucc]
      exact schemes_curves_prop_of_ideal_lem_302 h_eq_hyp_2502 hinv P hmono A B hspec T h.val_fld_4430
        (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid) (schemes_curves_prop_lem_782 h_eq_hyp_2502 P T h)
        (schemes_curves_le_lem_210 h_eq_hyp_2502 P T h) (h_eq_hyp_2502.schemes_curves_le_lem_278 T h.valid)
        (SchemesCurvesNs504.idealDef_108 T h.valid) (schemes_curves_prop_lem_562 h_eq_hyp_2502 P T h)
        (schemesCurvesDef_800 T h.valid hinv A n) n hn h_step_hyp_52744

private theorem schemes_curves_lt_lem_48 {α : Type*} (Q : α → Prop) :
    ∀ (L : List α) (n : ℕ),
      (∀ i : ℕ, i < n → ∀ hi : i < L.length, Q (L.get ⟨i, hi⟩)) → ∀ a ∈ L.take n, Q a := by
  intro L
  induction L with
  | nil =>
      intro n _ a ha
      simp at ha
  | cons b L ih =>
      intro n hQ a ha
      cases n with
      | zero => simp at ha
      | succ m =>
          have ha' : a ∈ b :: L.take m := ha
          rcases List.mem_cons.mp ha' with rfl | ha''
          · exact hQ 0 (Nat.succ_pos m) (by simp)
          · exact ih m
              (fun i core_arithmetic_eq_of_has_deriv_lem hi => hQ (i + 1) (Nat.succ_lt_succ core_arithmetic_eq_of_has_deriv_lem) (Nat.succ_lt_succ hi)) a ha''

theorem schemes_curves_prop_lem_784 (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (hinv : IdealSchemeStruct56.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → SchemesCurvesNs54.{u})
    (B : SchemesCurvesNs54.{u}) (hspec : ∀ j : ℕ, SchemesCurvesNs880 P j (A j) B)
    (T : SchemesCurvesNs932.{u}) (h : SchemesCurvesNs308.MatrixLinearNs104 P T) :
    ∃ hft : AlgebraicGeometry.LocallyOfFiniteType
        ((schemesCurvesDef_316 T h.valid hinv A).proj (schemesCurvesDef_316 T h.valid hinv A).length ≫
          (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).schemesCurvesDef_52),
      ∃ _hV : (schemesCurvesDef_804 T h.valid hinv A hft).CoreArithmeticModelNs,
        P (schemesCurvesDef_804 T h.valid hinv A hft).dim ∧
        ∃ artin_galois_eq_lem_782 : (SchemesCurvesNs430.schemesCurvesDef_538
            (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).toSchemesCurvesNs174).SchemesCurvesNs808
            ((schemesCurvesDef_316 T h.valid hinv A).proj (schemesCurvesDef_316 T h.valid hinv A).length ≫
              (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).schemesCurvesDef_52)
            ((schemesCurvesDef_316 T h.valid hinv A).ideal (schemesCurvesDef_316 T h.valid hinv A).length)
            (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).mult
            ((schemesCurvesDef_316 T h.valid hinv A).boundary
              (schemesCurvesDef_316 T h.valid hinv A).length),
          SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T) =
              (schemesCurvesDef_316 T h.valid hinv A).schemesCurvesDef_40
                (idealDef_96 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid)
                  (schemesCurvesDef_316 T h.valid hinv A)
                  hft
                  [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
                    (SchemesCurvesNs504.idealDef_108 T h.valid)]
                  (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length
                  (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)) artin_galois_eq_lem_782) hinv ∧
            ∀ i ≤ (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).toSchemesCurvesNs174.length,
              IsIdealAbsIdealIffPred2
                  ((SchemesCurvesNs430.schemesCurvesDef_538
                      (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).toSchemesCurvesNs174).idealAbsDef_8
                    ((schemesCurvesDef_316 T h.valid hinv A).ideal
                      (schemesCurvesDef_316 T h.valid hinv A).length)
                    (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).mult i)
                  (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).mult =
                IsIdealAbsIdealIffPred2 ((A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).ideal i)
                  (IsSchemesCurvesLePred40 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).mult) := by
  have hV : (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).CoreArithmeticModelNs := schemes_curves_prop_lem_782 h_eq_hyp_2502 P T h
  have hO : ∀ x : ↥(SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).scheme,
      idealIdealDef_62 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).ideal x ≤
        ((SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).mult : ℕ∞) :=
    schemes_curves_le_lem_210 h_eq_hyp_2502 P T h
  have hft : AlgebraicGeometry.LocallyOfFiniteType
      ((schemesCurvesDef_316 T h.valid hinv A).proj (schemesCurvesDef_316 T h.valid hinv A).length ≫
        (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).schemesCurvesDef_52) :=
    schemes_curves_finite_lem_52 h_eq_hyp_2502 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid) hV
      (schemesCurvesDef_316 T h.valid hinv A) (schemesCurvesDef_316 T h.valid hinv A).length (le_refl _)
  have hadm := schemes_curves_prop_lem_1280 h_eq_hyp_2502 P T h
  have witt_subspace_eq_zero_lem_174 := schemes_curves_prop_of_ideal_lem_168 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid)
    (schemesCurvesDef_316 T h.valid hinv A) (SchemesCurvesNs504.idealDef_108 T h.valid)
    (schemes_curves_prop_lem_562 h_eq_hyp_2502 P T h)
  have h_step_hyp_59650 := schemes_curves_prop_of_ideal_lem_108 h_eq_hyp_2502 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid)
    hV hO (SchemesCurvesNs504.idealDef_108 T h.valid) hadm (schemesCurvesDef_316 T h.valid hinv A) witt_subspace_eq_zero_lem_174
    (schemesCurvesDef_316 T h.valid hinv A).length (le_refl _)
  have h_step_hyp_952 : SchemesCurvesNs108
      ((schemesCurvesDef_316 T h.valid hinv A).proj (schemesCurvesDef_316 T h.valid hinv A).length ≫
        (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).schemesCurvesDef_52)
      ([SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
          (SchemesCurvesNs504.idealDef_108 T h.valid)] ++
        ((schemesCurvesDef_316 T h.valid hinv A).boundary
          (schemesCurvesDef_316 T h.valid hinv A).length).drop
            (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length) := by
    exact h_step_hyp_59650
  have hVc : (schemesCurvesDef_804 T h.valid hinv A hft).CoreArithmeticModelNs :=
    schemes_curves_prop_of_ideal_lem_18 h_eq_hyp_2502 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid) hV
      (schemesCurvesDef_316 T h.valid hinv A) hft
      [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
        (SchemesCurvesNs504.idealDef_108 T h.valid)]
      (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length h_step_hyp_952
  have hdim : (schemesCurvesDef_804 T h.valid hinv A hft).dim ≤ T.dim := by
    have h1 := h_eq_hyp_2502.val_fld_4482 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid) hV
      (schemesCurvesDef_316 T h.valid hinv A).schemesCurvesDef_138 (schemesCurvesDef_316 T h.valid hinv A).length
      (le_refl _)
    have h2 := h_eq_hyp_2502.schemes_curves_le_lem_278 T h.valid
    have h3 : (schemesCurvesDef_804 T h.valid hinv A hft).dim ≤
        (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).dim := by
      with_unfolding_all exact h1
    exact le_trans h3 h2
  have hP : P (schemesCurvesDef_804 T h.valid hinv A hft).dim := hmono _ _ hdim h.val_fld_4430
  have hj : 0 < ([SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
        (SchemesCurvesNs504.idealDef_108 T h.valid)] ++
      ((schemesCurvesDef_316 T h.valid hinv A).boundary
        (schemesCurvesDef_316 T h.valid hinv A).length).drop
          (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length).length := by
    rw [List.singleton_append, List.length_cons]
    omega
  have h_step_hyp_52744 := schemes_curves_prop_lem_518 h_eq_hyp_2502 hinv P hmono A B hspec T h
    (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length (le_refl _)
  have htop : IsSchemesCurvesPropPred78 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid) (schemesCurvesDef_316 T h.valid hinv A)
      (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length := And.left h_step_hyp_52744
  have hsep : ∀ D ∈ ((schemesCurvesDef_316 T h.valid hinv A).boundary
        (schemesCurvesDef_316 T h.valid hinv A).length).take
          (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length,
      IsIdealAbsIdealIffPred2 ((schemesCurvesDef_316 T h.valid hinv A).ideal
            (schemesCurvesDef_316 T h.valid hinv A).length)
          (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).mult ∩
        ((D.support : Set ↥((schemesCurvesDef_316 T h.valid hinv A).obj
          (schemesCurvesDef_316 T h.valid hinv A).length))) = ∅ :=
    schemes_curves_lt_lem_48 _ _ _ htop
  obtain ⟨artin_galois_eq_lem_782, heq, hcos⟩ := SchemesCurvesNs182.schemes_curves_prop_lem_126 h_eq_hyp_2502 hinv T P A B 0 (hspec 0)
    (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T) (fun _ _ _ => rfl)
    (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid) hV hV.one_le_mult hO
    (schemesCurvesDef_316 T h.valid hinv A)
    [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
      (SchemesCurvesNs504.idealDef_108 T h.valid)]
    (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length hft hdim hP hVc hj hsep
  have hcover : SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T) =
      SchemesCurvesNs346.idealDef_188 hinv T (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T)
        (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid) (schemesCurvesDef_316 T h.valid hinv A)
        [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
          (SchemesCurvesNs504.idealDef_108 T h.valid)]
        (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length 0 :=
    SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_112 hinv T (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T)
      (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid) (SchemesCurvesNs504.idealDef_108 T h.valid)
  refine ⟨hft, hVc, hP, artin_galois_eq_lem_782, ?_, hcos⟩
  rw [hcover]
  exact heq

end SchemesCurvesNs246

end SchemesCurvesNs936

end
