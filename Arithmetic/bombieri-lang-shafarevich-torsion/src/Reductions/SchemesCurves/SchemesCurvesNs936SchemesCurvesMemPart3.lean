import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves532
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart8
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SuppSubsetIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart18
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme52
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart13
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesDvd
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart9
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

private theorem schemes_curves_mem_of_scheme_lem_34 {X : Scheme.{u}} (x : X) :
    ∃ U : X.affineOpens, x ∈ U.1.1 := by
  have hx : x ∈ (⨆ U : X.affineOpens, (U : X.Opens)) := by
    rw [AlgebraicGeometry.iSup_affineOpens_eq_top X]
    trivial
  obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact ⟨U, hU⟩

private theorem schemes_curves_le_of_ideal_scheme_lem_150 {X : Scheme.{u}} {ι : Type}
    (F : ι → X.IdealSheafData) (x : X) (absDef_316 : Ideal (X.presheaf.stalk x))
    (h : ∀ i, IsIdealPrimeAbsExistsPred4 (F i) x ≤ absDef_316) : IsIdealPrimeAbsExistsPred4 (iSup F) x ≤ absDef_316 := by
  obtain ⟨U, h_mem_hyp_3344⟩ := schemes_curves_mem_of_scheme_lem_34 x
  have hxU : x ∈ U.1 := h_mem_hyp_3344
  have h_eq_hyp_3798 : (iSup F).ideal U = ⨆ i, (F i).ideal U := by
    simp only [Scheme.IdealSheafData.ideal_iSup, iSup_apply]
  rw [ideal_eq_lem_140 _ x U hxU, h_eq_hyp_3798, (Ideal.gc_map_comap _).l_iSup]
  refine iSup_le fun i => ?_
  rw [← ideal_eq_lem_140 (F i) x U hxU]
  exact h i

private theorem sum_mem_lem_1562 (w : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map w).sum = ∑ j ∈ Finset.range n, w j := by
  induction n with
  | zero => simp
  | succ t ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      simp

private theorem schemes_curves_eq_zero_of_ideal_scheme_lem_14 {X : Scheme.{u}} (f : ℕ → X.IdealSheafData) (s n : ℕ) :
    ((List.range (n + 1)).map (fun j => f j ^ (if j = 0 then s else 0))).prod = f 0 ^ s := by
  induction n with
  | zero => simp
  | succ t ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih]
      simp

private theorem schemes_curves_mem_of_ideal_scheme_lem_12 {X : Scheme.{u}} (x : X)
    (g : ℕ → X.IdealSheafData) (w : ℕ → ℕ) (h : ∀ j, x ∈ IsIdealAbsIdealIffPred2 (g j) (w j)) (l : List ℕ) :
    x ∈ IsIdealAbsIdealIffPred2 ((l.map g).prod) ((l.map w).sum) := by
  induction l with
  | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      rw [ideal_supp_iff_lem_2]
      exact Set.mem_univ x
  | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      exact schemes_curves_subset_of_ideal_lem_8 _ _ _ _ ⟨h a, ih⟩

theorem schemes_curves_subset_of_ideal_scheme_lem_12 (k : Type u) [Field k] [IsNoetherianRing k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (A : Y.IdealSheafData) (m n : ℕ) :
    IsIdealAbsIdealIffPred2 A m ⊆ IsIdealAbsIdealIffPred2 (idealIdealSchemeDef_10 k p A m n) n := by
  intro x hx
  rw [ideal_iff_lem_34, sum_le_of_ideal_scheme_lem]
  refine schemes_curves_le_of_ideal_scheme_lem_150 _ x _ ?_
  rintro ⟨c, hc⟩
  refine (ideal_iff_lem_34 _ n x).mp ?_
  have key := schemes_curves_mem_of_ideal_scheme_lem_12 x (fun j => idealAbsDef_28 k p j A ^ c j)
      (fun j => c j * (m - j))
      (fun j => schemes_curves_subset_of_ideal_lem_6 _ _ _
        (schemes_curves_subset_of_ideal_scheme_lem_4 k p A j m hx)) (List.range m)
  have hn : n ≤ ((List.range m).map (fun j => c j * (m - j))).sum := by
    rw [sum_mem_lem_1562]
    refine le_trans hc (le_of_eq ?_)
    exact Finset.sum_congr rfl fun j _ => Nat.mul_comm _ _
  exact schemes_curves_subset_of_ideal_lem _ hn key

theorem schemes_curves_eq_of_ideal_scheme_lem_542 (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (A : X.IdealSheafData)
    (m : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    IsIdealAbsIdealIffPred2 (A ^ s) (m * s) = IsIdealAbsIdealIffPred2 A m := by
  rw [mul_comm]
  exact schemes_curves_eq_of_ideal_scheme_lem_576 k p A hs m

theorem schemes_curves_eq_of_ideal_scheme_lem_44 (k : Type u) [Field k] [CharZero k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (I J : X.IdealSheafData) (m : ℕ)
    {s : ℕ} (hs : 1 ≤ s) (h1 : I ^ s ≤ J) (h2 : J ≤ idealIdealSchemeDef_10 k p I m (m * s)) :
    IsIdealAbsIdealIffPred2 J (m * s) = IsIdealAbsIdealIffPred2 I m := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [← schemes_curves_eq_of_ideal_scheme_lem_542 k p I m hs]
    exact schemes_curves_subset_of_ideal_lem_2 h1 (m * s)
  · exact fun x hx => schemes_curves_subset_of_ideal_lem_2 h2 (m * s)
      (schemes_curves_subset_of_ideal_scheme_lem_12 k p I m (m * s) hx)

theorem schemes_curves_le_of_ideal_scheme_lem_10 (k : Type u) [Field k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    {m : ℕ} (hm : 1 ≤ m) (s : ℕ) :
    I ^ s ≤ idealIdealSchemeDef_10 k p I m (m * s) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hsum : (m' + 1) * s ≤
      ∑ j ∈ Finset.range (m' + 1), (m' + 1 - j) * (if j = 0 then s else 0) := by
    have h := Finset.sum_eq_single_of_mem (s := Finset.range (m' + 1))
      (f := fun j => (m' + 1 - j) * (if j = 0 then s else 0)) 0
      (Finset.mem_range.mpr (Nat.succ_pos m'))
      (fun b _ hb => by simp [hb])
    rw [h]
    simp
  have hle := le_iSup
    (fun c : {c : ℕ → ℕ // (m' + 1) * s ≤ ∑ j ∈ Finset.range (m' + 1), (m' + 1 - j) * c j} =>
      ((List.range (m' + 1)).map (fun j => idealAbsDef_28 k p j I ^ (c.1 j))).prod)
    ⟨fun j => if j = 0 then s else 0, hsum⟩
  rw [sum_le_of_ideal_scheme_lem]
  refine le_trans (le_of_eq ?_) hle
  have := schemes_curves_eq_zero_of_ideal_scheme_lem_14 (fun j => idealAbsDef_28 k p j I) s m'
  rw [this]
  simp

theorem schemes_curves_le_lem_242 {m : ℕ} (hm : 1 ≤ m) :
    ∃ r s : ℕ, m - 1 ≤ r ∧ IsSchemesCurvesLePred40 m = r * schemesCurvesDef_484 m ∧ 1 ≤ s ∧ IsSchemesCurvesLePred40 m = m * s := by
  rcases Nat.lt_or_ge m 2 with h | h
  · have hm1 : m = 1 := by omega
    subst hm1
    refine ⟨1, 1, by omega, ?_, le_rfl, ?_⟩
    · rw [ideal_scheme_eq_lem_50, schemes_curves_eq_lem_2408]
    · rw [ideal_scheme_eq_lem_50]
  · obtain ⟨t, ht⟩ := abs_lt_lem_90 m m (by omega) le_rfl
    have h_lt_hyp_462 : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · rw [h0, Nat.mul_zero] at ht
        have hpos := schemes_curves_le_lem_400 m
        omega
      · exact h0
    refine ⟨m - 1, (m - 1) * t, le_rfl, schemes_curves_le_lem_338 h, ?_, ?_⟩
    · have : 0 < (m - 1) * t := Nat.mul_pos (by omega) h_lt_hyp_462
      omega
    · rw [schemes_curves_le_lem_338 h, ht]
      ring

private theorem schemes_curves_le_of_ideal_scheme_lem_142 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (E : List X.IdealSheafData) (d : SchemesCurvesNs430 X)
    (hiso : AlgebraicGeometry.Smooth d.isoZero.hom)
    (h_step_hyp_59650 : ∀ i, i < d.length → SchemesCurvesBaseNs2 (d.proj i ≫ p) (d.center i) (d.idealAbsDef_24 E i)) :
    ∀ i, i ≤ d.length → AlgebraicGeometry.Smooth (d.proj i ≫ p) := by
  intro i
  induction i with
  | zero =>
      intro _
      have := hiso
      rw [SchemesCurvesNs430.schemes_curves_eq_lem_10]
      infer_instance
  | succ j ih =>
      intro hj
      have := ih (Nat.le_of_succ_le hj)
      have hb := schemes_curves_prop_lem_546 (h_step_hyp_59650 j hj) (d.prop_fld_1030 j hj)
      rw [SchemesCurvesNs430.schemes_curves_eq_lem_1588, Category.assoc]
      exact hb

private theorem schemes_curves_le_of_ideal_scheme_lem_74 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (E : List X.IdealSheafData) (d : SchemesCurvesNs430 X)
    (hiso : AlgebraicGeometry.Smooth d.isoZero.hom)
    (h_step_hyp_59650 : ∀ i, i < d.length → SchemesCurvesBaseNs2 (d.proj i ≫ p) (d.center i) (d.idealAbsDef_24 E i)) :
    ∀ i, i ≤ d.length → LocallyOfFiniteType (d.proj i ≫ p) := by
  intro i hi
  have := schemes_curves_le_of_ideal_scheme_lem_142 k p E d hiso h_step_hyp_59650 i hi
  infer_instance

private theorem schemes_curves_prop_of_ideal_scheme_lem_294 (k : Type u) [Field k] [CharZero k]
    [IsNoetherianRing k] {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (π : P₁ ⟶ P)
    (p₁ : P₁ ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p₁] (hp₁ : p₁ = π ≫ p)
    (Z : P.IdealSheafData) (E : List P.IdealSheafData) (IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 p Z E)
    (hπ : SchemesCurvesNs742 π Z) (m s : ℕ) (A B : P.IdealSheafData) (A' B' : P₁.IdealSheafData)
    (hA : A ≤ Z ^ m)
    (hA' : idealIdealSchemeDef_24 π Z ^ m * A' = A.comap π)
    (hB' : idealIdealSchemeDef_24 π Z ^ (m * s) * B' = B.comap π)
    (h1 : A ^ s ≤ B) (h2 : B ≤ idealIdealSchemeDef_10 k p A m (m * s)) :
    A' ^ s ≤ B' ∧ B' ≤ idealIdealSchemeDef_10 k p₁ A' m (m * s) := by
  have : IsLocallyNoetherian P₁ := LocallyOfFiniteType.isLocallyNoetherian p₁
  have : LocallyOfFiniteType (π ≫ p) := by
    rw [← hp₁]
    infer_instance
  have hF : SchemesCurvesNs714 (idealIdealSchemeDef_24 π Z) := schemes_curves_prop_of_ideal_scheme_lem_522 hπ
  constructor
  · refine hF.schemes_curves_le_of_ideal_scheme_lem_40 (m * s) ?_
    have abs_eq_lem_1044 : (A.comap π) ^ s ≤ B.comap π := by
      rw [← AlgebraicGeometry.Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36]
      exact Scheme.IdealSheafData.comap_mono π h1
    calc idealIdealSchemeDef_24 π Z ^ (m * s) * A' ^ s
        = (idealIdealSchemeDef_24 π Z ^ m * A') ^ s := by rw [mul_pow, ← pow_mul]
      _ = (A.comap π) ^ s := by rw [hA']
      _ ≤ B.comap π := abs_eq_lem_1044
      _ = idealIdealSchemeDef_24 π Z ^ (m * s) * B' := hB'.symm
  · refine hF.schemes_curves_le_of_ideal_scheme_lem_40 (m * s) ?_
    have hct : A' = idealIdealDef_22 π Z A m hπ hA :=
      schemes_curves_eq_of_ideal_lem_38 π Z A m hπ hA A' hA'
    calc idealIdealSchemeDef_24 π Z ^ (m * s) * B' = B.comap π := hB'
      _ ≤ (idealIdealSchemeDef_10 k p A m (m * s)).comap π := Scheme.IdealSheafData.comap_mono π h2
      _ ≤ idealIdealSchemeDef_24 π Z ^ (m * s) *
            idealIdealSchemeDef_10 k p₁ (idealIdealDef_22 π Z A m hπ hA) m (m * s) :=
          schemes_curves_prop_of_ideal_scheme_lem_426 k p π p₁ hp₁ Z E IsConvexMeasureExistsPred82 hπ A m hA (m * s)
      _ = idealIdealSchemeDef_24 π Z ^ (m * s) * idealIdealSchemeDef_10 k p₁ A' m (m * s) := by rw [hct]

private theorem schemes_curves_prop_of_ideal_scheme_lem_136 (k : Type u) [Field k] [CharZero k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (I J : X.IdealSheafData) (m s : ℕ)
    (hs : 1 ≤ s) (h1 : I ^ s ≤ J) (h2 : J ≤ idealIdealSchemeDef_10 k p I m (m * s))
    (E : List X.IdealSheafData) (d : SchemesCurvesNs430 X)
    (hiso : AlgebraicGeometry.Smooth d.isoZero.hom)
    (hft : ∀ i, i ≤ d.length → LocallyOfFiniteType (d.proj i ≫ p))
    (h_step_hyp_59650 : ∀ i, i < d.length → SchemesCurvesBaseNs2 (d.proj i ≫ p) (d.center i) (d.idealAbsDef_24 E i))
    (h_step_hyp_30152 : ∀ i, i < d.length →
      IsIdealAbsIdealIffPred2 (d.idealAbsDef_8 J (m * s) i) (m * s) = IsIdealAbsIdealIffPred2 (d.idealAbsDef_8 I m i) m →
      ((d.center i).support : Set ↥(d.obj i)) ⊆ IsIdealAbsIdealIffPred2 (d.idealAbsDef_8 I m i) m) :
    (∀ i, i ≤ d.length →
        IsIdealAbsIdealIffPred2 (d.idealAbsDef_8 J (m * s) i) (m * s) = IsIdealAbsIdealIffPred2 (d.idealAbsDef_8 I m i) m) ∧
    (∀ i, i < d.length → ∃ B : (d.obj (i + 1)).IdealSheafData,
        idealIdealSchemeDef_24 (d.map i) (d.center i) ^ m * B = (d.idealAbsDef_8 I m i).comap (d.map i)) ∧
    (∀ i, i < d.length → ∃ B : (d.obj (i + 1)).IdealSheafData,
        idealIdealSchemeDef_24 (d.map i) (d.center i) ^ (m * s) * B =
          (d.idealAbsDef_8 J (m * s) i).comap (d.map i)) := by
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ i, i ≤ d.length → AlgebraicGeometry.Smooth (d.proj i ≫ p) :=
    schemes_curves_le_of_ideal_scheme_lem_142 k p E d hiso h_step_hyp_59650
  have key : ∀ i, i ≤ d.length →
      (d.idealAbsDef_8 I m i) ^ s ≤ d.idealAbsDef_8 J (m * s) i ∧
      ∀ [_hq : LocallyOfFiniteType (d.proj i ≫ p)],
        d.idealAbsDef_8 J (m * s) i ≤
          idealIdealSchemeDef_10 k (d.proj i ≫ p) (d.idealAbsDef_8 I m i) m (m * s) := by
    intro i
    induction i with
    | zero =>
        intro _
        constructor
        · simp only [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_1130]
          rw [← AlgebraicGeometry.Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36]
          exact Scheme.IdealSheafData.comap_mono _ h1
        · intro polynomial_rings_eq_lem_1442
          have := polynomial_rings_eq_lem_1442
          have := hiso
          simp only [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_1130]
          have heq : (idealIdealSchemeDef_10 k p I m (m * s)).comap d.isoZero.hom
              = idealIdealSchemeDef_10 k (d.proj 0 ≫ p) (I.comap d.isoZero.hom) m (m * s) :=
            schemes_curves_eq_of_ideal_scheme_lem_730 k p d.isoZero.hom (d.proj 0 ≫ p) rfl I m (m * s)
          rw [← heq]
          exact Scheme.IdealSheafData.comap_mono _ h2
    | succ j ih =>
        intro hj
        have hj' : j < d.length := hj
        have h_le_hyp_950 : j ≤ d.length := Nat.le_of_succ_le hj
        obtain ⟨ih1, ih2⟩ := ih h_le_hyp_950
        have := polynomial_rings_eq_of_mvpoly_poly_lem_560 j h_le_hyp_950
        have := hft j h_le_hyp_950
        have := hft (j + 1) hj
        have h_step_hyp_42656 : IsIdealAbsIdealIffPred2 (d.idealAbsDef_8 J (m * s) j) (m * s)
            = IsIdealAbsIdealIffPred2 (d.idealAbsDef_8 I m j) m :=
          schemes_curves_eq_of_ideal_scheme_lem_44 k (d.proj j ≫ p) _ _ m hs ih1 ih2
        have h_eq_hyp_1454 := h_step_hyp_30152 j hj' h_step_hyp_42656
        have h_card_le_hyp_46 : d.idealAbsDef_8 I m j ≤ d.center j ^ m :=
          schemes_curves_le_of_ideal_supp_lem_8 (d.proj j ≫ p) (d.center j) _ (d.idealAbsDef_24 E j) (h_step_hyp_59650 j hj') m h_eq_hyp_1454
        have h_step_hyp_11636 : d.idealAbsDef_8 J (m * s) j ≤ d.center j ^ (m * s) := by
          refine schemes_curves_le_of_ideal_supp_lem_8 (d.proj j ≫ p) (d.center j) _ (d.idealAbsDef_24 E j)
            (h_step_hyp_59650 j hj') (m * s) ?_
          rw [h_step_hyp_42656]
          exact h_eq_hyp_1454
        have : IsLocallyNoetherian (d.obj (j + 1)) :=
          LocallyOfFiniteType.isLocallyNoetherian (d.proj (j + 1) ≫ p)
        obtain ⟨A1, hA1, -⟩ := ideal_eq_lem_192 (d.map j) (d.center j)
          (d.idealAbsDef_8 I m j) m (d.prop_fld_1030 j hj') h_card_le_hyp_46
        obtain ⟨WittSubspaceNs1172, hB1, -⟩ := ideal_eq_lem_192 (d.map j) (d.center j)
          (d.idealAbsDef_8 J (m * s) j) (m * s) (d.prop_fld_1030 j hj') h_step_hyp_11636
        have h_step_hyp_56554 : idealIdealSchemeDef_24 (d.map j) (d.center j) ^ m * d.idealAbsDef_8 I m (j + 1)
            = (d.idealAbsDef_8 I m j).comap (d.map j) :=
          d.schemes_curves_eq_of_ideal_scheme_lem_278 I m j ⟨A1, hA1⟩
        have h_eq_hyp_8044 : idealIdealSchemeDef_24 (d.map j) (d.center j) ^ (m * s) *
              d.idealAbsDef_8 J (m * s) (j + 1)
            = (d.idealAbsDef_8 J (m * s) j).comap (d.map j) :=
          d.schemes_curves_eq_of_ideal_scheme_lem_278 J (m * s) j ⟨WittSubspaceNs1172, hB1⟩
        have hp1 : d.proj (j + 1) ≫ p = d.map j ≫ (d.proj j ≫ p) := by
          rw [SchemesCurvesNs430.schemes_curves_eq_lem_1588, Category.assoc]
        obtain ⟨r1, r2⟩ := schemes_curves_prop_of_ideal_scheme_lem_294 k (d.proj j ≫ p) (d.map j)
          (d.proj (j + 1) ≫ p) hp1
          (d.center j) (d.idealAbsDef_24 E j) (h_step_hyp_59650 j hj') (d.prop_fld_1030 j hj') m s
          (d.idealAbsDef_8 I m j) (d.idealAbsDef_8 J (m * s) j) (d.idealAbsDef_8 I m (j + 1))
          (d.idealAbsDef_8 J (m * s) (j + 1)) h_card_le_hyp_46 h_step_hyp_56554 h_eq_hyp_8044 ih1 ih2
        refine ⟨r1, ?_⟩
        intro _
        exact r2
  have hcos : ∀ i, i ≤ d.length →
      IsIdealAbsIdealIffPred2 (d.idealAbsDef_8 J (m * s) i) (m * s) = IsIdealAbsIdealIffPred2 (d.idealAbsDef_8 I m i) m := by
    intro i hi
    have := polynomial_rings_eq_of_mvpoly_poly_lem_560 i hi
    have := hft i hi
    exact schemes_curves_eq_of_ideal_scheme_lem_44 k (d.proj i ≫ p) _ _ m hs
      (key i hi).1 (key i hi).2
  have log_height_le_lem_26 : ∀ i, i < d.length →
      (d.idealAbsDef_8 I m i ≤ d.center i ^ m) ∧
        (d.idealAbsDef_8 J (m * s) i ≤ d.center i ^ (m * s)) := by
    intro i hi
    have := polynomial_rings_eq_of_mvpoly_poly_lem_560 i (Nat.le_of_succ_le hi)
    have h_eq_hyp_3540 := h_step_hyp_30152 i hi (hcos i (Nat.le_of_succ_le hi))
    constructor
    · exact schemes_curves_le_of_ideal_supp_lem_8 (d.proj i ≫ p) (d.center i) _ (d.idealAbsDef_24 E i) (h_step_hyp_59650 i hi) m h_eq_hyp_3540
    · refine schemes_curves_le_of_ideal_supp_lem_8 (d.proj i ≫ p) (d.center i) _ (d.idealAbsDef_24 E i)
        (h_step_hyp_59650 i hi) (m * s) ?_
      rw [hcos i (Nat.le_of_succ_le hi)]
      exact h_eq_hyp_3540
  refine ⟨hcos, ?_, ?_⟩
  · intro i hi
    have := hft (i + 1) hi
    have : IsLocallyNoetherian (d.obj (i + 1)) :=
      LocallyOfFiniteType.isLocallyNoetherian (d.proj (i + 1) ≫ p)
    obtain ⟨B, hB, -⟩ := ideal_eq_lem_192 (d.map i) (d.center i)
      (d.idealAbsDef_8 I m i) m (d.prop_fld_1030 i hi) (log_height_le_lem_26 i hi).1
    exact ⟨B, hB⟩
  · intro i hi
    have := hft (i + 1) hi
    have : IsLocallyNoetherian (d.obj (i + 1)) :=
      LocallyOfFiniteType.isLocallyNoetherian (d.proj (i + 1) ≫ p)
    obtain ⟨B, hB, -⟩ := ideal_eq_lem_192 (d.map i) (d.center i)
      (d.idealAbsDef_8 J (m * s) i) (m * s) (d.prop_fld_1030 i hi) (log_height_le_lem_26 i hi).2
    exact ⟨B, hB⟩

theorem schemes_curves_eq_lem_3506 : IdealSchemeStruct30.{u} := by
  intro k schemes_curves_mem_lem_272 core_arithmetic_eq_lem_1694 prop_fld_1940 X p hp1 hp2 I m _hm h_step_hyp_48224 s hs J h1 h2 E d
  have hiso : AlgebraicGeometry.Smooth d.isoZero.hom := inferInstance
  constructor
  · constructor
    · intro hI
      have hft := schemes_curves_le_of_ideal_scheme_lem_74 k p E d hiso hI.schemes_curves_subset_lem
      obtain ⟨hc, -, h_step_hyp_10444⟩ := schemes_curves_prop_of_ideal_scheme_lem_136 k p I J m s hs h1 h2 E d
        hiso hft hI.schemes_curves_subset_lem (fun i hi _ => hI.prop_fld_1038 i hi)
      exact { schemes_curves_exists_lem_46 := h_step_hyp_10444
              prop_fld_1038 := fun i hi => by
                rw [hc i (Nat.le_of_succ_le hi)]
                exact hI.prop_fld_1038 i hi
              schemes_curves_subset_lem_8 := hI.schemes_curves_subset_lem_8
              schemes_curves_subset_lem := hI.schemes_curves_subset_lem }
    · intro matrix_eq_zero_lem_168
      have hft := schemes_curves_le_of_ideal_scheme_lem_74 k p E d hiso matrix_eq_zero_lem_168.schemes_curves_subset_lem
      obtain ⟨hc, h_step_hyp_36486, -⟩ := schemes_curves_prop_of_ideal_scheme_lem_136 k p I J m s hs h1 h2 E d
        hiso hft matrix_eq_zero_lem_168.schemes_curves_subset_lem
        (fun i hi heq => by
          rw [← heq]
          exact matrix_eq_zero_lem_168.prop_fld_1038 i hi)
      exact { schemes_curves_exists_lem_46 := h_step_hyp_36486
              prop_fld_1038 := fun i hi => by
                rw [← hc i (Nat.le_of_succ_le hi)]
                exact matrix_eq_zero_lem_168.prop_fld_1038 i hi
              schemes_curves_subset_lem_8 := matrix_eq_zero_lem_168.schemes_curves_subset_lem_8
              schemes_curves_subset_lem := matrix_eq_zero_lem_168.schemes_curves_subset_lem }
  · intro hI i hi
    have hft := schemes_curves_le_of_ideal_scheme_lem_74 k p E d hiso hI.schemes_curves_subset_lem
    obtain ⟨hc, -, -⟩ := schemes_curves_prop_of_ideal_scheme_lem_136 k p I J m s hs h1 h2 E d
      hiso hft hI.schemes_curves_subset_lem (fun i hi _ => hI.prop_fld_1038 i hi)
    exact hc i hi

theorem schemes_curves_eq_lem_2784 : IdealSchemeStruct12.{u} := by
  intro k schemes_curves_mem_lem_272 core_arithmetic_eq_lem_1694 prop_fld_1940 X p hp1 hp2 I m hm hmax E d
  obtain ⟨r, s, hr, core_arithmetic_eq_of_has_deriv_lem_2, hs, hms⟩ := schemes_curves_le_lem_242 hm
  have h_eq_hyp_1750 : idealIdealSchemeDef_16 k p I m = idealIdealSchemeDef_10 k p I m (m * s) := by rw [schemes_curves_eq_of_ideal_scheme_lem_424, hms]
  have h1 : I ^ s ≤ idealIdealSchemeDef_16 k p I m := by
    rw [h_eq_hyp_1750]
    exact schemes_curves_le_of_ideal_scheme_lem_10 k p I hm s
  have h2 : idealIdealSchemeDef_16 k p I m ≤ idealIdealSchemeDef_10 k p I m (m * s) := le_of_eq h_eq_hyp_1750
  have h_le_hyp_11280 := schemes_curves_eq_lem_3506.{u} k X p I m hm hmax s hs
    (idealIdealSchemeDef_16 k p I m) h1 h2 E d
  rw [← hms] at h_le_hyp_11280
  have he1 : 1 ≤ IsSchemesCurvesLePred40 m := by
    rw [hms]
    exact Nat.mul_pos hm hs
  refine ⟨h_le_hyp_11280.1, h_le_hyp_11280.2, ?_, ?_⟩
  · have h5 := schemes_curves_prop_lem_1446.{u} k X p I m hm hmax
      (IsSchemesCurvesLePred40 m) he1
    rw [schemes_curves_eq_of_ideal_scheme_lem_424]
    exact h5
  · have h_dvd_hyp_98 := ideal_scheme_eq_lem_2.{u} k X p I m hm hmax r hr
    rw [← core_arithmetic_eq_of_has_deriv_lem_2] at h_dvd_hyp_98
    rw [schemes_curves_eq_of_ideal_scheme_lem_424]
    exact h_dvd_hyp_98

theorem schemes_curves_prop_lem_1068 (h1 : IdealSchemeStruct8.{u}) (h2 : IdealSchemeStruct32.{u}) :
    SchemesCurvesStruct16.{u} where
  schemes_curves_eq_lem_2784 := schemes_curves_eq_lem_2784.{u}
  schemes_curves_eq_lem_402 := h1
  sum_le_lem_508 := h2
  schemes_curves_le_lem_320 := schemes_curves_le_lem_320.{u}
  schemes_curves_eq_lem_2986 := schemes_curves_eq_lem_2986.{u}
  schemes_curves_prop_lem_1446 :=
    schemes_curves_prop_lem_1446.{u}
  ideal_scheme_eq_lem_58 := ideal_scheme_eq_lem_58.{u}
  ideal_scheme_eq_lem_46 := ideal_scheme_eq_lem_46.{u}
  ideal_scheme_eq_lem_2 := ideal_scheme_eq_lem_2.{u}
  schemes_curves_eq_lem_1250 := schemes_curves_eq_lem_1250.{u}
  schemes_curves_eq_lem_3506 := schemes_curves_eq_lem_3506.{u}

end SchemesCurvesNs936
