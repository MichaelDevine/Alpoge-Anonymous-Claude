import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart21
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart8
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SuppSubsetIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart18
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme52
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.IsOpenMapSchemesCurvesMem
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936CombinatoricsIdealIdeal14
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme92
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransportPart2
import Reductions.CoreArithmetic.SchemesCurvesNs936CoreArithmeticLe
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs462
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart27
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

theorem closed_prop_of_ideal_scheme_lem_2 {Y : Scheme.{u}} {L : List Y.IdealSheafData}
    {J : Finset (Fin L.length)} {C : Set ↥Y} (hC : C ∈ mvpoly_poly_ideal_eq_lem_2 L J) : IsClosed C := by
  have h : SchemesCurvesNs172 C (↑(idealIdealDef_14 L J).support : Set ↥Y) :=
    (supp_iff_of_ideal_scheme_lem_4 L J C).1 hC
  have hclosed : IsClosed (↑(idealIdealDef_14 L J).support : Set ↥Y) :=
    (idealIdealDef_14 L J).support.2
  have polynomial_rings_eq_lem_148 : closure C = C :=
    h.2.2 (closure C) h.1.closure subset_closure (closure_minimal h.2.1 hclosed)
  exact isClosed_of_closure_subset polynomial_rings_eq_lem_148.subset

theorem irred_prop_of_ideal_scheme_lem {Y : Scheme.{u}} {L : List Y.IdealSheafData}
    {J : Finset (Fin L.length)} {C : Set ↥Y} (hC : C ∈ mvpoly_poly_ideal_eq_lem_2 L J) : IsIrreducible C := by
  have h : SchemesCurvesNs172 C (↑(idealIdealDef_14 L J).support : Set ↥Y) :=
    (supp_iff_of_ideal_scheme_lem_4 L J C).1 hC
  exact h.1

theorem schemes_curves_prop_of_ideal_scheme_lem_190 {Y : Scheme.{u}}
    {L : List Y.IdealSheafData} {J : Finset (Fin L.length)} {C : Set ↥Y}
    (hC : C ∈ mvpoly_poly_ideal_eq_lem_2 L J) :
    IsGenericPoint (irred_prop_of_ideal_scheme_lem hC).genericPoint C := by
  have polynomial_rings_eq_lem_148 : closure C = C := (closed_prop_of_ideal_scheme_lem_2 hC).closure_eq
  have h : closure {(irred_prop_of_ideal_scheme_lem hC).genericPoint} = closure C := by
    simp
  exact h.trans polynomial_rings_eq_lem_148

theorem schemes_curves_eq_of_ideal_scheme_lem_948 {Y : Scheme.{u}} (I : Y.IdealSheafData)
    {L : List Y.IdealSheafData} {J : Finset (Fin L.length)} {C : Set ↥Y}
    (hC : C ∈ mvpoly_poly_ideal_eq_lem_2 L J) :
    idealIrredIdealDef_2 I C = idealIdealDef_62 I (irred_prop_of_ideal_scheme_lem hC).genericPoint := by
  unfold idealIrredIdealDef_2
  exact dif_pos (irred_prop_of_ideal_scheme_lem hC)

theorem schemes_curves_eq_of_ideal_irred_lem_2 {Y : Scheme.{u}} (I : Y.IdealSheafData)
    {C : Set ↥Y} (h : IsIrreducible C) : idealIrredIdealDef_2 I C = idealIdealDef_62 I h.genericPoint := by
  unfold idealIrredIdealDef_2
  exact dif_pos h

theorem schemes_curves_eq_of_ideal_irred_lem_6 {Y : Scheme.{u}} (I : Y.IdealSheafData) {S : Set ↥Y}
    (hS : IsIrreducible S) {C : Set ↥Y} (hC : IsIrreducible C)
    (polynomial_rings_eq_lem_148 : closure S = closure C) : idealIrredIdealDef_2 I S = idealIrredIdealDef_2 I C := by
  rw [schemes_curves_eq_of_ideal_irred_lem_2 I hS, schemes_curves_eq_of_ideal_irred_lem_2 I hC]
  have e1 : closure ({hS.genericPoint} : Set ↥Y) = closure S := by simp
  have e2 : closure ({hC.genericPoint} : Set ↥Y) = closure C := by simp
  have h1 : closure ({hS.genericPoint} : Set ↥Y) = closure ({hC.genericPoint} : Set ↥Y) := by
    rw [e1, e2, polynomial_rings_eq_lem_148]
  rw [(inseparable_iff_closure_eq.mpr h1).eq]

private theorem ideal_supp_mem_of_scheme_lem {Y : Scheme.{u}} (x : ↥Y) :
    x ∈ (⊥ : Y.IdealSheafData).support := by
  rw [ideal_supp_iff_lem, ideal_eq_of_scheme_lem_90]
  exact bot_le

private theorem supp_mem_of_ideal_lem {Y : Scheme.{u}} {I J : Y.IdealSheafData} {x : ↥Y}
    (hI : x ∈ I.support) (matrix_eq_zero_lem_168 : x ∈ J.support) : x ∈ (I ⊔ J).support := by
  rw [ideal_supp_iff_lem] at hI matrix_eq_zero_lem_168 ⊢
  rw [schemes_curves_eq_of_ideal_lem_468]
  exact sup_le hI matrix_eq_zero_lem_168

private theorem supp_mem_of_ideal_lem_12 {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (x : ↥Y) (S : Finset (Fin L.length)) (hx : ∀ j ∈ S, x ∈ (L.get j).support) :
    x ∈ (S.sup fun j => L.get j).support := by
  revert hx
  refine Finset.induction_on S ?_ ?_
  · intro _
    rw [Finset.sup_empty]
    exact ideal_supp_mem_of_scheme_lem x
  · intro a s ha ih hS
    rw [Finset.sup_insert]
    exact supp_mem_of_ideal_lem (hS a (Finset.mem_insert_self a s))
      (ih fun j hj => hS j (Finset.mem_insert_of_mem hj))

theorem supp_mem_of_ideal_lem_24 {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (x : ↥Y) (hx : ∀ j ∈ J, x ∈ (L.get j).support) :
    x ∈ (idealIdealDef_14 L J).support := by
  have he : idealIdealDef_14 L J = J.sup fun j => L.get j :=
    (schemes_curves_mem_of_ideal_lem_32 L J).trans (Finset.sup_eq_iSup J fun j => L.get j).symm
  rw [he]
  exact supp_mem_of_ideal_lem_12 L x J hx

theorem supp_iff_lem_46 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    {T : SchemesCurvesNs932.{u}} (hT : SchemesCurvesNs122.SchemesCurvesNs50 T)
    {J : Finset (Fin T.boundary.length)} {C : Set ↥T.scheme}
    (hC : C ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary J) (i : Fin T.boundary.length) :
    C ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) ↔ i ∈ J :=
  h_step_hyp_854.supp_iff_lem_26 T hT.valid J C hC i

theorem supp_iff_lem_52 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    {T : SchemesCurvesNs932.{u}} (hT : SchemesCurvesNs122.SchemesCurvesNs50 T)
    {J : Finset (Fin T.boundary.length)} {C : Set ↥T.scheme}
    (hC : C ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary J) (i : Fin T.boundary.length) :
    (irred_prop_of_ideal_scheme_lem hC).genericPoint ∈ (T.boundary.get i).support ↔ i ∈ J := by
  have hgen : closure {(irred_prop_of_ideal_scheme_lem hC).genericPoint} = C :=
    schemes_curves_prop_of_ideal_scheme_lem_190 hC
  have hsub := supp_iff_lem_46 h_step_hyp_854 hT hC i
  have polynomial_rings_eq_lem_148 : IsClosed (↑(T.boundary.get i).support : Set ↥T.scheme) :=
    (T.boundary.get i).support.2
  constructor
  · intro hx
    refine hsub.1 ?_
    have hx' : ({(irred_prop_of_ideal_scheme_lem hC).genericPoint} : Set ↥T.scheme) ⊆
        (↑(T.boundary.get i).support : Set ↥T.scheme) := Set.singleton_subset_iff.2 hx
    have h_step_hyp_48002 := polynomial_rings_eq_lem_148.closure_subset_iff.2 hx'
    rwa [hgen] at h_step_hyp_48002
  · intro hi
    have hmem : (irred_prop_of_ideal_scheme_lem hC).genericPoint ∈
        closure ({(irred_prop_of_ideal_scheme_lem hC).genericPoint} : Set ↥T.scheme) :=
      subset_closure rfl
    rw [hgen] at hmem
    exact hsub.2 hi hmem

theorem schemes_curves_subset_lem_22 {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs)
    {J : Finset (Fin T.boundary.length)} {C : Set ↥T.scheme}
    (hC : C ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary J) (c : ℕ) (hc : (c : ℕ∞) ≤ idealIrredIdealDef_2 T.ideal C) :
    C ⊆ IsIdealAbsIdealIffPred2 T.ideal c := by
  have : CharZero T.base := hT.charZero
  have : AlgebraicGeometry.Smooth T.schemesCurvesDef_52 := hT.smooth
  have hmem : (irred_prop_of_ideal_scheme_lem hC).genericPoint ∈ IsIdealAbsIdealIffPred2 T.ideal c := by
    rw [schemes_curves_iff_of_ideal_lem_38, ← schemes_curves_eq_of_ideal_scheme_lem_948 T.ideal hC]
    exact hc
  have hclosed : IsClosed (IsIdealAbsIdealIffPred2 T.ideal c) :=
    closed_prop_of_ideal_scheme_lem T.base T.schemesCurvesDef_52 T.ideal c
  have h2 : closure ({(irred_prop_of_ideal_scheme_lem hC).genericPoint} : Set ↥T.scheme) = C :=
    schemes_curves_prop_of_ideal_scheme_lem_190 hC
  have hsub :
      closure ({(irred_prop_of_ideal_scheme_lem hC).genericPoint} : Set ↥T.scheme) ⊆
        IsIdealAbsIdealIffPred2 T.ideal c :=
    closure_minimal (Set.singleton_subset_iff.2 hmem) hclosed
  rw [← h2]
  exact hsub

def idealSchemeDef_70 {Y : Scheme.{u}} (L : List Y.IdealSheafData) (x : ↥Y) :
    Finset (Fin L.length) :=
  @Finset.filter _ (fun j => x ∈ (L.get j).support) (Classical.decPred _) Finset.univ

theorem supp_iff_of_ideal_scheme_lem_30 {Y : Scheme.{u}} (L : List Y.IdealSheafData) (x : ↥Y)
    (j : Fin L.length) : j ∈ idealSchemeDef_70 L x ↔ x ∈ (L.get j).support := by
  simp [idealSchemeDef_70]

theorem schemes_curves_eq_of_ideal_scheme_lem_938 (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (x : ↥X) (L : List X.IdealSheafData) :
    idealIdealDef_62 (L.foldr (· * ·) ⊤) x = (L.map (fun I => idealIdealDef_62 I x)).sum := by
  induction L with
  | nil => simp [ideal_eq_zero_lem_46]
  | cons I L ih => simp [schemes_curves_eq_of_ideal_scheme_lem_602 k p, ih]

theorem supp_prop_of_sum_lem (h_step_hyp_854 : SchemesCurvesNs584.{u}) {T : SchemesCurvesNs932.{u}}
    (hT : SchemesCurvesNs122.SchemesCurvesNs50 T) (U : T.scheme.Opens)
    (a : Fin T.boundary.length → ℕ)
    (h_step_hyp_18768 : T.ideal.comap U.ι =
      (List.ofFn fun i : Fin T.boundary.length =>
        (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤)
    (x : ↥T.scheme) (hx : x ∈ U) :
    idealIdealDef_62 T.ideal x =
      ∑ j : Fin T.boundary.length,
        (a j : ℕ∞) *
          (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) x := by
  classical
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth T.schemesCurvesDef_52 := hT.valid.smooth
  have : AlgebraicGeometry.Smooth U.ι := inferInstance
  have : AlgebraicGeometry.Smooth (U.ι ≫ T.schemesCurvesDef_52) := inferInstance
  have h1 : idealIdealDef_62 (T.ideal.comap U.ι) ⟨x, hx⟩ = idealIdealDef_62 T.ideal x :=
    schemes_curves_eq_of_ideal_scheme_lem_772 T.base T.schemesCurvesDef_52 U.ι T.ideal ⟨x, hx⟩
  have h2 : idealIdealDef_62 (T.ideal.comap U.ι) ⟨x, hx⟩
      = ∑ i : Fin T.boundary.length,
          idealIdealDef_62 ((T.boundary.get i).comap U.ι ^ a i) ⟨x, hx⟩ := by
    rw [h_step_hyp_18768, schemes_curves_eq_of_ideal_scheme_lem_938 T.base (U.ι ≫ T.schemesCurvesDef_52) ⟨x, hx⟩]
    simp [List.map_ofFn, List.sum_ofFn]
  have h3 : ∀ i : Fin T.boundary.length,
      idealIdealDef_62 ((T.boundary.get i).comap U.ι ^ a i) ⟨x, hx⟩
        = (a i : ℕ∞) *
            (↑(T.boundary.get i).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) x := by
    intro i
    have h_mem_hyp_4034 : T.boundary.get i ∈ T.boundary := by simp
    have hcomap : idealIdealDef_62 ((T.boundary.get i).comap U.ι) ⟨x, hx⟩
        = idealIdealDef_62 (T.boundary.get i) x :=
      schemes_curves_eq_of_ideal_scheme_lem_772 T.base T.schemesCurvesDef_52 U.ι (T.boundary.get i) ⟨x, hx⟩
    rw [schemes_curves_eq_of_ideal_scheme_lem_968 T.base (U.ι ≫ T.schemesCurvesDef_52) ((T.boundary.get i).comap U.ι) (a i) ⟨x, hx⟩,
      hcomap]
    by_cases hmem : x ∈ (T.boundary.get i).support
    · have h_closed_hyp_32 : x ∈ (↑(T.boundary.get i).support : Set ↥T.scheme) := hmem
      rw [h_step_hyp_854.supp_mem_lem_74 T hT.valid (T.boundary.get i) h_mem_hyp_4034 x hmem,
        Set.indicator_of_mem h_closed_hyp_32]
    · have h_closed_hyp_32 : x ∉ (↑(T.boundary.get i).support : Set ↥T.scheme) := hmem
      rw [(supp_iff_of_ideal_lem_4 (T.boundary.get i) x).2 hmem,
        Set.indicator_apply, if_neg h_closed_hyp_32]
  calc idealIdealDef_62 T.ideal x = idealIdealDef_62 (T.ideal.comap U.ι) ⟨x, hx⟩ := h1.symm
    _ = ∑ i : Fin T.boundary.length,
          idealIdealDef_62 ((T.boundary.get i).comap U.ι ^ a i) ⟨x, hx⟩ := h2
    _ = ∑ j : Fin T.boundary.length,
          (a j : ℕ∞) *
            (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) x :=
        Finset.sum_congr rfl fun i _ => h3 i

private theorem schemes_curves_eq_zero_lem_62 {α : Type u} (s : Set α) (x : α) (h : x ∉ s) :
    s.indicator (fun _ => (1 : ℕ∞)) x = 0 := by
  simp [Set.indicator, h]

private theorem schemes_curves_eq_lem_688 {α : Type u} (s : Set α) (x : α) (h : x ∈ s) :
    s.indicator (fun _ => (1 : ℕ∞)) x = 1 := by
  simp [Set.indicator, h]

theorem sum_mem_lem_1046 (h_step_hyp_854 : SchemesCurvesNs584.{u}) {T : SchemesCurvesNs932.{u}}
    (hT : SchemesCurvesNs122.SchemesCurvesNs50 T) {J : Finset (Fin T.boundary.length)}
    {C : Set ↥T.scheme} (hC : C ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary J) {x : ↥T.scheme} (hxC : x ∈ C)
    (U : T.scheme.Opens) (hxU : x ∈ U) (a : Fin T.boundary.length → ℕ)
    (h_step_hyp_18768 : T.ideal.comap U.ι =
      (List.ofFn fun i : Fin T.boundary.length =>
        (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤) :
    idealIrredIdealDef_2 T.ideal C = ((∑ j ∈ J, a j : ℕ) : ℕ∞) := by
  have hgen : closure ({(irred_prop_of_ideal_scheme_lem hC).genericPoint} : Set ↥T.scheme) = C :=
    schemes_curves_prop_of_ideal_scheme_lem_190 hC
  have h_mem_hyp_2036 : (irred_prop_of_ideal_scheme_lem hC).genericPoint ∈ U := by
    by_contra hnot
    have h2 : C ⊆ (↑U : Set ↥T.scheme)ᶜ := by
      rw [← hgen]
      exact closure_minimal (Set.singleton_subset_iff.2 hnot)
        (TopologicalSpace.Opens.isOpen U).isClosed_compl
    exact h2 hxC hxU
  obtain ⟨ξ, h_step_hyp_30152, h_mem_hyp_1244, h_step_hyp_62314⟩ :
      ∃ ξ : ↥T.scheme, idealIrredIdealDef_2 T.ideal C = idealIdealDef_62 T.ideal ξ ∧ ξ ∈ U ∧
        ∀ j : Fin T.boundary.length, (ξ ∈ (T.boundary.get j).support ↔ j ∈ J) :=
    ⟨(irred_prop_of_ideal_scheme_lem hC).genericPoint,
      schemes_curves_eq_of_ideal_scheme_lem_948 T.ideal hC, h_mem_hyp_2036,
      fun j => supp_iff_lem_52 h_step_hyp_854 hT hC j⟩
  rw [h_step_hyp_30152, supp_prop_of_sum_lem h_step_hyp_854 hT U a h_step_hyp_18768 ξ h_mem_hyp_1244]
  have witt_subspace_eq_zero_lem_174 : ∀ j ∈ (Finset.univ : Finset (Fin T.boundary.length)), j ∉ J →
      (a j : ℕ∞) *
        (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) ξ = 0 := by
    intro j _ hj
    have h1 : ξ ∉ (↑(T.boundary.get j).support : Set ↥T.scheme) := fun hm => hj ((h_step_hyp_62314 j).1 hm)
    rw [schemes_curves_eq_zero_lem_62 _ ξ h1, mul_zero]
  have matrix_linear_le_lem_796 : ∀ j ∈ J,
      (a j : ℕ∞) *
        (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) ξ
        = (a j : ℕ∞) := by
    intro j hj
    have h1 : ξ ∈ (↑(T.boundary.get j).support : Set ↥T.scheme) := (h_step_hyp_62314 j).2 hj
    rw [schemes_curves_eq_lem_688 _ ξ h1, mul_one]
  rw [← Finset.sum_subset (Finset.subset_univ J) witt_subspace_eq_zero_lem_174, Finset.sum_congr rfl matrix_linear_le_lem_796]
  exact (Nat.cast_sum J a).symm

theorem sum_mem_lem_1750 (h_step_hyp_854 : SchemesCurvesNs584.{u}) {T : SchemesCurvesNs932.{u}}
    (hT : SchemesCurvesNs122.SchemesCurvesNs50 T) (x : ↥T.scheme) (U : T.scheme.Opens)
    (hxU : x ∈ U) (a : Fin T.boundary.length → ℕ)
    (h_step_hyp_18768 : T.ideal.comap U.ι =
      (List.ofFn fun i : Fin T.boundary.length =>
        (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤) :
    idealIdealDef_62 T.ideal x = ((∑ j ∈ idealSchemeDef_70 T.boundary x, a j : ℕ) : ℕ∞) := by
  classical
  have h2 : ∀ j ∈ (Finset.univ : Finset (Fin T.boundary.length)),
      j ∉ idealSchemeDef_70 T.boundary x →
      (a j : ℕ∞) *
          (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) x = 0 := by
    intro j _ hj
    have hx : x ∉ (↑(T.boundary.get j).support : Set ↥T.scheme) := by
      intro hmem
      exact hj ((supp_iff_of_ideal_scheme_lem_30 T.boundary x j).2 hmem)
    rw [Set.indicator_apply, if_neg hx, mul_zero]
  have h1 : ∀ j ∈ idealSchemeDef_70 T.boundary x,
      (a j : ℕ∞) *
          (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) x
        = (a j : ℕ∞) := by
    intro j hj
    have hx : x ∈ (↑(T.boundary.get j).support : Set ↥T.scheme) :=
      (supp_iff_of_ideal_scheme_lem_30 T.boundary x j).1 hj
    rw [Set.indicator_apply, if_pos hx]
    exact mul_one _
  rw [supp_prop_of_sum_lem h_step_hyp_854 hT U a h_step_hyp_18768 x hxU, Nat.cast_sum,
    ← Finset.sum_subset (Finset.subset_univ (idealSchemeDef_70 T.boundary x)) h2]
  exact Finset.sum_congr rfl h1

private theorem schemes_curves_mem_of_ideal_scheme_lem_20 {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (m : ℕ) (L : List Y.IdealSheafData) (r : ℕ) (J : Finset (Fin L.length)) (C : Set ↥Y)
    (h : IsIdealPropPred14 I m L r J C) : C ∈ mvpoly_poly_ideal_eq_lem_2 L J := by
  unfold IsIdealPropPred14 at h
  simp only [supp_iff_of_ideal_scheme_lem_4] at h ⊢
  tauto

theorem abs_exists_lem_438 (h_step_hyp_854 : SchemesCurvesNs584.{u}) {T : SchemesCurvesNs932.{u}}
    (hT : SchemesCurvesNs122.SchemesCurvesNs50 T) :
    {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
      ∃ r : ℕ, IsIdealPropPred14 T.ideal T.mult T.boundary r p.1 p.2}.Finite := by
  classical
  have hfin : (⋃ J : Finset (Fin T.boundary.length),
      (fun C : Set ↥T.scheme => ((J, C) : Finset (Fin T.boundary.length) × Set ↥T.scheme)) ''
        mvpoly_poly_ideal_eq_lem_2 T.boundary J).Finite :=
    Set.finite_iUnion fun J =>
      Set.Finite.image
        (fun C : Set ↥T.scheme => ((J, C) : Finset (Fin T.boundary.length) × Set ↥T.scheme))
        (h_step_hyp_854.schemes_curves_finite_lem_22 T hT.valid J)
  refine hfin.subset ?_
  rintro ⟨J, C⟩ ⟨r, h_step_hyp_40⟩
  have hmem : C ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary J :=
    schemes_curves_mem_of_ideal_scheme_lem_20 T.ideal T.mult T.boundary r J C h_step_hyp_40
  exact Set.mem_iUnion.2 ⟨J, Set.mem_image_of_mem _ hmem⟩

private theorem schemes_curves_lt_lem_126 {a : ℕ∞} {B : ℕ} (h : a ≤ (B : ℕ∞)) : a < ⊤ :=
  h.trans_lt (ENat.natCast_lt_top B)

theorem schemes_curves_lt_lem_148 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    {T : SchemesCurvesNs932.{u}} (hT : SchemesCurvesNs122.SchemesCurvesNs50 T) {r : ℕ}
    {J : Finset (Fin T.boundary.length)} {C : Set ↥T.scheme}
    (h_step_hyp_40 : IsIdealPropPred14 T.ideal T.mult T.boundary r J C) :
    idealIrredIdealDef_2 T.ideal C < ⊤ := by
  have hC : C ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary J := by
    unfold IsIdealPropPred14 at h_step_hyp_40
    tauto
  obtain ⟨B, hB⟩ :=
    h_step_hyp_854.prop_fld_1904 T hT.valid T.ideal hT.valid.val_fld_2740
  rw [schemes_curves_eq_of_ideal_scheme_lem_948 T.ideal hC]
  exact schemes_curves_lt_lem_126 (hB _)

private theorem abs_exists_of_ideal_scheme_lem_2 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    IsIdealAbsIdealExistsPred12 I m L =
      sInf {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
        IsIdealPropPred14 I m L r J C} := rfl

theorem schemes_curves_exists_of_ideal_scheme_lem_16 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData)
    (hex : ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
      IsIdealPropPred14 I m L r J C) :
    1 ≤ IsIdealAbsIdealExistsPred12 I m L ∧
      (∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
        IsIdealPropPred14 I m L (IsIdealAbsIdealExistsPred12 I m L) J C) ∧
      (∀ r : ℕ, 1 ≤ r → ∀ (J : Finset (Fin L.length)) (C : Set ↥Y),
        IsIdealPropPred14 I m L r J C → IsIdealAbsIdealExistsPred12 I m L ≤ r) := by
  classical
  have coeff_ne_zero_of_val_lem : {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
      IsIdealPropPred14 I m L r J C}.Nonempty := hex
  have hmem : IsIdealAbsIdealExistsPred12 I m L ∈ {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
      IsIdealPropPred14 I m L r J C} := by
    rw [abs_exists_of_ideal_scheme_lem_2 I m L]
    exact Nat.sInf_mem coeff_ne_zero_of_val_lem
  obtain ⟨h1, h2⟩ := hmem
  refine ⟨h1, h2, ?_⟩
  intro r hr J C h_step_hyp_40
  rw [abs_exists_of_ideal_scheme_lem_2 I m L]
  exact Nat.sInf_le ⟨hr, J, C, h_step_hyp_40⟩

theorem schemes_curves_exists_of_ideal_scheme_lem_4 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    IsIdealAbsIdealExistsPred12 I m L = 0 ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
        IsIdealPropPred14 I m L r J C := by
  rw [abs_exists_of_ideal_scheme_lem_2 I m L, Nat.sInf_eq_zero]
  constructor
  · rintro (h0 | hempty) hex
    · obtain ⟨h1, -⟩ := h0
      omega
    · obtain ⟨r, hr⟩ := hex
      have h2 : r ∈ (∅ : Set ℕ) := by
        rw [← hempty]
        exact hr
      exact (Set.mem_empty_iff_false r).mp h2
  · intro coeff_ne_zero_of_val_lem
    refine Or.inr ?_
    ext r
    constructor
    · intro hr
      exact (coeff_ne_zero_of_val_lem ⟨r, hr⟩).elim
    · intro hr
      exact ((Set.mem_empty_iff_false r).mp hr).elim

theorem schemes_curves_le_of_ideal_scheme_lem_60 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (h : IsIdealAbsIdealExistsPred12 I m L ≠ 0) : 1 ≤ IsIdealAbsIdealExistsPred12 I m L :=
  Nat.pos_of_ne_zero h

theorem schemes_curves_exists_of_ideal_scheme_lem_20 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (h : IsIdealAbsIdealExistsPred12 I m L ≠ 0) :
    ∃ (J : Finset (Fin L.length)) (C : Set ↥Y), IsIdealPropPred14 I m L (IsIdealAbsIdealExistsPred12 I m L) J C := by
  have hex : ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
      IsIdealPropPred14 I m L r J C := by
    by_contra hc
    exact h ((schemes_curves_exists_of_ideal_scheme_lem_4 I m L).2 hc)
  exact (schemes_curves_exists_of_ideal_scheme_lem_16 I m L hex).2.1

private theorem schemes_curves_prop_of_ideal_scheme_lem_228 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    wittSubspaceDef_336 I m L =
      ⨆ J : Finset (Fin L.length), ⨆ C : Set ↥Y,
        ⨆ _ : IsIdealPropPred14 I m L (IsIdealAbsIdealExistsPred12 I m L) J C, idealIrredIdealDef_2 I C :=
  rfl

theorem schemes_curves_exists_lem_88 (h_step_hyp_854 : SchemesCurvesNs584.{u}) {T : SchemesCurvesNs932.{u}}
    (hT : SchemesCurvesNs122.SchemesCurvesNs50 T)
    (h : IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary ≠ 0) :
    (∃ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
        IsIdealPropPred14 T.ideal T.mult T.boundary (IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary) J C ∧
          idealIrredIdealDef_2 T.ideal C = wittSubspaceDef_336 T.ideal T.mult T.boundary) ∧
      (∀ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
        IsIdealPropPred14 T.ideal T.mult T.boundary (IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary) J C →
          idealIrredIdealDef_2 T.ideal C ≤ wittSubspaceDef_336 T.ideal T.mult T.boundary) ∧
      ((T.mult : ℕ∞) ≤ wittSubspaceDef_336 T.ideal T.mult T.boundary) ∧
      wittSubspaceDef_336 T.ideal T.mult T.boundary < ⊤ := by
  classical
  obtain ⟨J₁, C₁, h_step_hyp_36670⟩ := schemes_curves_exists_of_ideal_scheme_lem_20 T.ideal T.mult T.boundary h
  have hsub : {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
        IsIdealPropPred14 T.ideal T.mult T.boundary (IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary) p.1 p.2} ⊆
      {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
        ∃ r : ℕ, IsIdealPropPred14 T.ideal T.mult T.boundary r p.1 p.2} := by
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp ⊢
    exact ⟨IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary, hp⟩
  have hfin : {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
      IsIdealPropPred14 T.ideal T.mult T.boundary (IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary)
        p.1 p.2}.Finite :=
    (abs_exists_lem_438 h_step_hyp_854 hT).subset hsub
  have coeff_ne_zero_of_val_lem : {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
      IsIdealPropPred14 T.ideal T.mult T.boundary (IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary)
        p.1 p.2}.Nonempty := ⟨(J₁, C₁), h_step_hyp_36670⟩
  obtain ⟨p₀, h_step_hyp_31200, h_step_hyp_60124⟩ :=
    Set.exists_max_image _
      (fun q : Finset (Fin T.boundary.length) × Set ↥T.scheme => idealIrredIdealDef_2 T.ideal q.2) hfin coeff_ne_zero_of_val_lem
  have h_step_hyp_57944 : IsIdealPropPred14 T.ideal T.mult T.boundary (IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary)
      p₀.1 p₀.2 := h_step_hyp_31200
  have h_eq_hyp_322 : wittSubspaceDef_336 T.ideal T.mult T.boundary = idealIrredIdealDef_2 T.ideal p₀.2 := by
    rw [schemes_curves_prop_of_ideal_scheme_lem_228]
    refine le_antisymm ?_ ?_
    · apply iSup_le
      intro J
      apply iSup_le
      intro C
      apply iSup_le
      intro hc
      exact h_step_hyp_60124 (J, C) hc
    · exact le_iSup_of_le p₀.1 (le_iSup_of_le p₀.2 (le_iSup_of_le h_step_hyp_57944 le_rfl))
  refine ⟨⟨p₀.1, p₀.2, h_step_hyp_57944, h_eq_hyp_322.symm⟩, ?_, ?_, ?_⟩
  · intro J C hc
    rw [h_eq_hyp_322]
    exact h_step_hyp_60124 (J, C) hc
  · rw [h_eq_hyp_322]
    have hcomp := h_step_hyp_57944
    unfold IsIdealPropPred14 at hcomp
    exact hcomp.2.2
  · rw [h_eq_hyp_322]
    exact schemes_curves_lt_lem_148 h_step_hyp_854 hT h_step_hyp_57944

theorem core_arithmetic_exists_lem_534 (h_step_hyp_854 : SchemesCurvesNs584.{u}) {T : SchemesCurvesNs932.{u}}
    (hT : SchemesCurvesNs122.SchemesCurvesNs50 T)
    (h : IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary ≠ 0) :
    ∃ J : Finset (Fin T.boundary.length), IsCoprimeLePred18 T.ideal T.mult T.boundary J := by
  obtain ⟨J, C, h_step_hyp_40, h_step_hyp_30152⟩ := (schemes_curves_exists_lem_88 h_step_hyp_854 hT h).1
  refine ⟨J, ?_⟩
  unfold IsCoprimeLePred18
  exact ⟨C, h_step_hyp_40, h_step_hyp_30152⟩

private theorem abs_exists_of_ideal_scheme_lem {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    IsIdealAbsIdealExistsPred8 I m L =
      sSup {c : ℕ | ∃ J : Finset (Fin L.length), IsCoprimeLePred18 I m L J ∧ idealSumDef_4 J = c} := rfl

private theorem card_eq_of_ideal_scheme_lem_2 {Y : Scheme.{u}} {I : Y.IdealSheafData}
    {m : ℕ} {L : List Y.IdealSheafData} {J : Finset (Fin L.length)} (matrix_eq_zero_lem_168 : IsCoprimeLePred18 I m L J) :
    J.card = IsIdealAbsIdealExistsPred12 I m L := by
  unfold IsCoprimeLePred18 at matrix_eq_zero_lem_168
  obtain ⟨C, h_step_hyp_40, -⟩ := matrix_eq_zero_lem_168
  unfold IsIdealPropPred14 at h_step_hyp_40
  exact h_step_hyp_40.1

theorem schemes_curves_lt_lem_100 (h_step_hyp_854 : SchemesCurvesNs584.{u}) {T : SchemesCurvesNs932.{u}}
    (hT : SchemesCurvesNs122.SchemesCurvesNs50 T)
    (h : IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary ≠ 0) :
    IsCoprimeLePred18 T.ideal T.mult T.boundary (idealDef_152 T.ideal T.mult T.boundary) ∧
      ∀ J : Finset (Fin T.boundary.length), IsCoprimeLePred18 T.ideal T.mult T.boundary J →
        ¬ List.Lex (· < ·) (SchemesCurvesNs122.IsSchemesCurvesLePred36 J)
            (SchemesCurvesNs122.IsSchemesCurvesLePred36 (idealDef_152 T.ideal T.mult T.boundary)) := by
  classical
  obtain ⟨ConvexMeasureNs1902, h_lt_hyp_1466⟩ := core_arithmetic_exists_lem_534 h_step_hyp_854 hT h
  have hbdd : BddAbove {c : ℕ | ∃ J : Finset (Fin T.boundary.length),
      IsCoprimeLePred18 T.ideal T.mult T.boundary J ∧ idealSumDef_4 J = c} := by
    refine Set.Finite.bddAbove (Set.Finite.subset
      (Set.finite_range (fun J : Finset (Fin T.boundary.length) => idealSumDef_4 J)) ?_)
    rintro c ⟨J, -, rfl⟩
    exact Set.mem_range_self J
  have coeff_ne_zero_of_val_lem : {c : ℕ | ∃ J : Finset (Fin T.boundary.length),
      IsCoprimeLePred18 T.ideal T.mult T.boundary J ∧ idealSumDef_4 J = c}.Nonempty :=
    ⟨idealSumDef_4 ConvexMeasureNs1902, ⟨ConvexMeasureNs1902, h_lt_hyp_1466, rfl⟩⟩
  have hex : ∃ J : Finset (Fin T.boundary.length),
      IsCoprimeLePred18 T.ideal T.mult T.boundary J ∧
        idealSumDef_4 J = IsIdealAbsIdealExistsPred8 T.ideal T.mult T.boundary := by
    have hmem : IsIdealAbsIdealExistsPred8 T.ideal T.mult T.boundary ∈
        {c : ℕ | ∃ J : Finset (Fin T.boundary.length),
          IsCoprimeLePred18 T.ideal T.mult T.boundary J ∧ idealSumDef_4 J = c} := by
      rw [abs_exists_of_ideal_scheme_lem]
      exact Nat.sSup_mem coeff_ne_zero_of_val_lem hbdd
    exact hmem
  have h_step_hyp_35212 : IsCoprimeLePred18 T.ideal T.mult T.boundary (idealDef_152 T.ideal T.mult T.boundary) ∧
      idealSumDef_4 (idealDef_152 T.ideal T.mult T.boundary)
        = IsIdealAbsIdealExistsPred8 T.ideal T.mult T.boundary := by
    unfold idealDef_152
    rw [dif_pos hex]
    exact hex.choose_spec
  refine ⟨h_step_hyp_35212.1, ?_⟩
  intro J matrix_eq_zero_lem_168 h_eq_hyp_3692
  have hcard : J.card = (idealDef_152 T.ideal T.mult T.boundary).card := by
    rw [card_eq_of_ideal_scheme_lem_2 matrix_eq_zero_lem_168, card_eq_of_ideal_scheme_lem_2 h_step_hyp_35212.1]
  have hlt : idealSumDef_4 (idealDef_152 T.ideal T.mult T.boundary) < idealSumDef_4 J :=
    (SchemesCurvesNs122.core_arithmetic_iff_of_card_lem_2 J (idealDef_152 T.ideal T.mult T.boundary) hcard).2
      h_eq_hyp_3692
  have hle : idealSumDef_4 J ≤ idealSumDef_4 (idealDef_152 T.ideal T.mult T.boundary) := by
    rw [h_step_hyp_35212.2, abs_exists_of_ideal_scheme_lem]
    exact le_csSup hbdd ⟨J, matrix_eq_zero_lem_168, rfl⟩
  exact absurd hlt (not_lt.2 hle)

theorem card_eq_lem_330 (h_step_hyp_854 : SchemesCurvesNs584.{u}) {T : SchemesCurvesNs932.{u}}
    (hT : SchemesCurvesNs122.SchemesCurvesNs50 T)
    (h : IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary ≠ 0) :
    (idealDef_152 T.ideal T.mult T.boundary).card = IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary := by
  have h_step_hyp_7160 := (schemes_curves_lt_lem_100 h_step_hyp_854 hT h).1
  unfold IsCoprimeLePred18 at h_step_hyp_7160
  obtain ⟨C, h_step_hyp_40⟩ := h_step_hyp_7160
  unfold IsIdealPropPred14 at h_step_hyp_40
  tauto

theorem schemes_curves_eq_of_ideal_scheme_lem_74 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (h : IsIdealAbsIdealExistsPred12 I m L = 0) : idealSchemeIdealDef_12 I m L = ⊤ := by
  unfold idealSchemeIdealDef_12
  simp [h]

def idealSchemeDef_96 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : Set (Set ↥Y) :=
  {C : Set ↥Y |
    IsIdealPropPred14 I m L (IsIdealAbsIdealExistsPred12 I m L) (idealDef_152 I m L) C ∧
      idealIrredIdealDef_2 I C = wittSubspaceDef_336 I m L}

theorem schemes_curves_iff_of_ideal_scheme_lem_10 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (C : Set ↥Y) :
    C ∈ idealSchemeDef_96 I m L ↔
      IsIdealPropPred14 I m L (IsIdealAbsIdealExistsPred12 I m L) (idealDef_152 I m L) C ∧
        idealIrredIdealDef_2 I C = wittSubspaceDef_336 I m L :=
  Iff.rfl

theorem schemes_curves_subset_of_ideal_scheme_lem {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    idealSchemeDef_96 I m L ⊆ mvpoly_poly_ideal_eq_lem_2 L (idealDef_152 I m L) := by
  intro C hC
  exact schemes_curves_mem_of_ideal_scheme_lem_20 I m L (IsIdealAbsIdealExistsPred12 I m L) (idealDef_152 I m L) C
    ((schemes_curves_iff_of_ideal_scheme_lem_10 I m L C).1 hC).1

theorem schemes_curves_prop_lem_418 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    {T : SchemesCurvesNs932.{u}} (hT : SchemesCurvesNs122.SchemesCurvesNs50 T) :
    IsOpen (⇑(idealIdealDef_14 T.boundary (idealDef_152 T.ideal T.mult T.boundary)).subschemeι ⁻¹'
      ⋃₀ idealSchemeDef_96 T.ideal T.mult T.boundary) :=
  h_step_hyp_854.prop_fld_602 T hT.valid _ _
    (schemes_curves_subset_of_ideal_scheme_lem T.ideal T.mult T.boundary)

theorem schemes_curves_eq_of_ideal_scheme_lem_26 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    idealAbsSchemeDef_6 I m L = ⋃₀ idealSchemeDef_96 I m L := by
  ext x
  simp [idealAbsSchemeDef_6, idealSchemeDef_96, Set.mem_sUnion]

theorem schemes_curves_prop_lem_44 (h_step_hyp_854 : SchemesCurvesNs584.{u}) {T : SchemesCurvesNs932.{u}}
    (hT : SchemesCurvesNs122.SchemesCurvesNs50 T) :
    IsOpen (⇑(idealIdealDef_14 T.boundary (idealDef_152 T.ideal T.mult T.boundary)).subschemeι ⁻¹'
      idealAbsSchemeDef_6 T.ideal T.mult T.boundary) := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_26]
  exact schemes_curves_prop_lem_418 h_step_hyp_854 hT

private theorem schemes_curves_eq_of_ideal_scheme_lem_986 {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (𝒞 : Set (Set ↥Y))
    (S : Set ↥(idealIdealDef_14 L J).subscheme)
    (h_zmod_eq_hyp_14 : S = ⇑(idealIdealDef_14 L J).subschemeι ⁻¹' ⋃₀ 𝒞)
    (hS : IsOpen S) (complex_analytic_eq_lem_858 : IsOpen (⇑(idealIdealDef_14 L J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    idealSchemeSchemeDef_2 (idealIdealDef_14 L J).subschemeι S hS = idealIdealSchemeDef_28 L J 𝒞 complex_analytic_eq_lem_858 := by
  subst h_zmod_eq_hyp_14
  rfl

theorem schemes_curves_eq_lem_2232 (h_step_hyp_854 : SchemesCurvesNs584.{u}) {T : SchemesCurvesNs932.{u}}
    (hT : SchemesCurvesNs122.SchemesCurvesNs50 T)
    (h : IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary ≠ 0) :
    idealSchemeIdealDef_12 T.ideal T.mult T.boundary =
      idealIdealSchemeDef_28 T.boundary (idealDef_152 T.ideal T.mult T.boundary)
        (idealSchemeDef_96 T.ideal T.mult T.boundary)
        (schemes_curves_prop_lem_418 h_step_hyp_854 hT) := by
  have hc : IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary ≠ 0 ∧
      IsOpen (⇑(idealIdealDef_14 T.boundary (idealDef_152 T.ideal T.mult T.boundary)).subschemeι ⁻¹'
        idealAbsSchemeDef_6 T.ideal T.mult T.boundary) :=
    ⟨h, schemes_curves_prop_lem_44 h_step_hyp_854 hT⟩
  unfold idealSchemeIdealDef_12
  rw [dif_pos hc]
  exact schemes_curves_eq_of_ideal_scheme_lem_986 T.boundary (idealDef_152 T.ideal T.mult T.boundary)
    (idealSchemeDef_96 T.ideal T.mult T.boundary) _
    (by rw [schemes_curves_eq_of_ideal_scheme_lem_26]) _ _

theorem supp_eq_lem_66 (h_step_hyp_854 : SchemesCurvesNs584.{u}) {T : SchemesCurvesNs932.{u}}
    (hT : SchemesCurvesNs122.SchemesCurvesNs50 T)
    (h : IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary ≠ 0) :
    (↑(idealSchemeIdealDef_12 T.ideal T.mult T.boundary).support : Set ↥T.scheme) =
      idealAbsSchemeDef_6 T.ideal T.mult T.boundary := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_26 T.ideal T.mult T.boundary,
    schemes_curves_eq_lem_2232 h_step_hyp_854 hT h]
  exact h_step_hyp_854.prop_fld_746 T hT.valid _ _
    (schemes_curves_subset_of_ideal_scheme_lem T.ideal T.mult T.boundary) _

theorem schemes_curves_nonempty_lem_10 (h_step_hyp_854 : SchemesCurvesNs584.{u}) {T : SchemesCurvesNs932.{u}}
    (hT : SchemesCurvesNs122.SchemesCurvesNs50 T)
    (h : IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary ≠ 0) :
    (idealAbsSchemeDef_6 T.ideal T.mult T.boundary).Nonempty := by
  have h_step_hyp_7160 := (schemes_curves_lt_lem_100 h_step_hyp_854 hT h).1
  unfold IsCoprimeLePred18 at h_step_hyp_7160
  obtain ⟨C, h_step_hyp_40, h_step_hyp_30152⟩ := h_step_hyp_7160
  have hmem : C ∈ idealSchemeDef_96 T.ideal T.mult T.boundary :=
    (schemes_curves_iff_of_ideal_scheme_lem_10 T.ideal T.mult T.boundary C).2 ⟨h_step_hyp_40, h_step_hyp_30152⟩
  have hC : C ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary (idealDef_152 T.ideal T.mult T.boundary) :=
    schemes_curves_mem_of_ideal_scheme_lem_20 T.ideal T.mult T.boundary
      (IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary) (idealDef_152 T.ideal T.mult T.boundary) C h_step_hyp_40
  obtain ⟨x, hx⟩ := (irred_prop_of_ideal_scheme_lem hC).1
  refine ⟨x, ?_⟩
  rw [schemes_curves_eq_of_ideal_scheme_lem_26 T.ideal T.mult T.boundary]
  exact Set.mem_sUnion.2 ⟨C, hmem, hx⟩

theorem schemes_curves_ne_lem_64 (h_step_hyp_854 : SchemesCurvesNs584.{u}) {T : SchemesCurvesNs932.{u}}
    (hT : SchemesCurvesNs122.SchemesCurvesNs50 T)
    (h : IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary ≠ 0) :
    idealSchemeIdealDef_12 T.ideal T.mult T.boundary ≠ ⊤ := by
  intro htop
  obtain ⟨x, hx⟩ := schemes_curves_nonempty_lem_10 h_step_hyp_854 hT h
  have hsupp := supp_eq_lem_66 h_step_hyp_854 hT h
  have h_step_hyp_59856 : x ∈ (↑(idealSchemeIdealDef_12 T.ideal T.mult T.boundary).support : Set ↥T.scheme) := by
    rw [hsupp]
    exact hx
  have hx2 : x ∈ (idealSchemeIdealDef_12 T.ideal T.mult T.boundary).support := h_step_hyp_59856
  rw [supp_iff_of_ideal_lem_14, htop, ideal_eq_lem_360] at hx2
  exact hx2 rfl

theorem schemes_curves_prop_lem_82 (h_step_hyp_854 : SchemesCurvesNs584.{u}) {T : SchemesCurvesNs932.{u}}
    (hT : SchemesCurvesNs122.SchemesCurvesNs50 T)
    (h : IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary ≠ 0) :
    AlgebraicGeometry.Smooth
      ((idealSchemeIdealDef_12 T.ideal T.mult T.boundary).subschemeι ≫ T.schemesCurvesDef_52) := by
  rw [schemes_curves_eq_lem_2232 h_step_hyp_854 hT h]
  exact h_step_hyp_854.schemes_curves_subset_lem_8 T hT.valid _ _
    (schemes_curves_subset_of_ideal_scheme_lem T.ideal T.mult T.boundary) _

theorem schemes_curves_prop_lem_888 (h_step_hyp_854 : SchemesCurvesNs584.{u}) {T : SchemesCurvesNs932.{u}}
    (hT : SchemesCurvesNs122.SchemesCurvesNs50 T)
    (h : IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary ≠ 0) :
    SchemesCurvesBaseNs2 T.schemesCurvesDef_52 (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary := by
  rw [schemes_curves_eq_lem_2232 h_step_hyp_854 hT h]
  exact h_step_hyp_854.schemes_curves_subset_lem T hT.valid _ _
    (schemes_curves_subset_of_ideal_scheme_lem T.ideal T.mult T.boundary) _

theorem supp_subset_lem_42 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    {T : SchemesCurvesNs932.{u}} (hT : SchemesCurvesNs122.SchemesCurvesNs50 T)
    (h : IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary ≠ 0) :
    (↑(idealSchemeIdealDef_12 T.ideal T.mult T.boundary).support : Set ↥T.scheme) ⊆
      IsIdealAbsIdealIffPred2 T.ideal T.mult := by
  rw [supp_eq_lem_66 h_step_hyp_854 hT h,
    schemes_curves_eq_of_ideal_scheme_lem_26 T.ideal T.mult T.boundary]
  rintro x ⟨C, hC, hxC⟩
  have h_step_hyp_40 : IsIdealPropPred14 T.ideal T.mult T.boundary (IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary)
      (idealDef_152 T.ideal T.mult T.boundary) C :=
    ((schemes_curves_iff_of_ideal_scheme_lem_10 T.ideal T.mult T.boundary C).1 hC).1
  have hmem : C ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary (idealDef_152 T.ideal T.mult T.boundary) :=
    schemes_curves_mem_of_ideal_scheme_lem_20 T.ideal T.mult T.boundary
      (IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary) (idealDef_152 T.ideal T.mult T.boundary) C h_step_hyp_40
  have h_step_hyp_30152 : (T.mult : ℕ∞) ≤ idealIrredIdealDef_2 T.ideal C := by
    have hcomp := h_step_hyp_40
    unfold IsIdealPropPred14 at hcomp
    exact hcomp.2.2
  exact schemes_curves_subset_lem_22 hT.valid hmem T.mult h_step_hyp_30152 hxC

theorem supp_mem_lem_24 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    {T : SchemesCurvesNs932.{u}} (hT : SchemesCurvesNs122.SchemesCurvesNs50 T)
    (h : IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary ≠ 0) :
    (↑(idealSchemeIdealDef_12 T.ideal T.mult T.boundary).support : Set ↥T.scheme) ⊆
      ⋃ D ∈ T.boundary, (↑D.support : Set ↥T.scheme) := by
  rw [supp_eq_lem_66 h_step_hyp_854 hT h,
    schemes_curves_eq_of_ideal_scheme_lem_26 T.ideal T.mult T.boundary]
  intro x hx
  obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.1 hx
  have h_step_hyp_61598 : C ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary (idealDef_152 T.ideal T.mult T.boundary) :=
    schemes_curves_subset_of_ideal_scheme_lem T.ideal T.mult T.boundary hC
  have hcard : (idealDef_152 T.ideal T.mult T.boundary).card =
      IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary := card_eq_lem_330 h_step_hyp_854 hT h
  have coeff_ne_zero_of_val_lem : (idealDef_152 T.ideal T.mult T.boundary).Nonempty := by
    rw [← Finset.card_pos, hcard]
    exact Nat.pos_of_ne_zero h
  obtain ⟨j, hj⟩ := coeff_ne_zero_of_val_lem
  have hsub : C ⊆ (↑(T.boundary.get j).support : Set ↥T.scheme) :=
    (supp_iff_lem_46 h_step_hyp_854 hT h_step_hyp_61598 j).2 hj
  have h_mem_hyp_4034 : T.boundary.get j ∈ T.boundary := by simp
  exact Set.mem_iUnion₂.2 ⟨T.boundary.get j, h_mem_hyp_4034, hsub hxC⟩

theorem ideal_eq_lem_220 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    {T : SchemesCurvesNs932.{u}} (hT : SchemesCurvesNs122.SchemesCurvesNs50 T)
    (h : IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary ≠ 0) :
    ∃ J : (SchemesCurvesNs690 (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)).IdealSheafData,
      ((idealSchemeIdealDef_12 T.ideal T.mult T.boundary).comap
            (SchemesCurvesNs690.proj (idealSchemeIdealDef_12 T.ideal T.mult T.boundary))) ^ T.mult * J =
        T.ideal.comap (SchemesCurvesNs690.proj (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)) := by
  classical
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth T.schemesCurvesDef_52 := hT.valid.smooth
  have : AlgebraicGeometry.IsNoetherian T.scheme := hT.valid.schemes_curves_eq_lem_40
  have : AlgebraicGeometry.IsNoetherian (SchemesCurvesNs690 (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)) :=
    schemes_curves_prop_of_ideal_scheme_lem_56 (SchemesCurvesNs690.schemes_curves_prop_of_ideal_scheme_lem_118 (idealSchemeIdealDef_12 T.ideal T.mult T.boundary))
  have hle : T.ideal ≤ idealSchemeIdealDef_12 T.ideal T.mult T.boundary ^ T.mult :=
    schemes_curves_le_of_ideal_supp_lem_8 T.schemesCurvesDef_52 (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.ideal T.boundary
      (schemes_curves_prop_lem_888 h_step_hyp_854 hT h) T.mult (supp_subset_lem_42 h_step_hyp_854 hT h)
  obtain ⟨J, matrix_eq_zero_lem_168, -⟩ :=
    ideal_eq_lem_192
      (SchemesCurvesNs690.proj (idealSchemeIdealDef_12 T.ideal T.mult T.boundary))
      (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.ideal T.mult
      (SchemesCurvesNs690.schemes_curves_prop_of_ideal_scheme_lem_118 (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)) hle
  exact ⟨J, matrix_eq_zero_lem_168⟩

theorem supp_exists_lem_30 (h_step_hyp_854 : SchemesCurvesNs584.{u}) {T : SchemesCurvesNs932.{u}}
    (hT : SchemesCurvesNs122.SchemesCurvesNs50 T)
    (h : IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary ≠ 0) :
    idealSchemeIdealDef_12 T.ideal T.mult T.boundary ≠ ⊤ ∧
      AlgebraicGeometry.Smooth
        ((idealSchemeIdealDef_12 T.ideal T.mult T.boundary).subschemeι ≫ T.schemesCurvesDef_52) ∧
      SchemesCurvesBaseNs2 T.schemesCurvesDef_52 (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary ∧
      (↑(idealSchemeIdealDef_12 T.ideal T.mult T.boundary).support : Set ↥T.scheme) ⊆
        IsIdealAbsIdealIffPred2 T.ideal T.mult ∧
      (∃ J : (SchemesCurvesNs690 (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)).IdealSheafData,
        ((idealSchemeIdealDef_12 T.ideal T.mult T.boundary).comap
              (SchemesCurvesNs690.proj (idealSchemeIdealDef_12 T.ideal T.mult T.boundary))) ^ T.mult * J =
          T.ideal.comap (SchemesCurvesNs690.proj (idealSchemeIdealDef_12 T.ideal T.mult T.boundary))) :=
  ⟨schemes_curves_ne_lem_64 h_step_hyp_854 hT h, schemes_curves_prop_lem_82 h_step_hyp_854 hT h, schemes_curves_prop_lem_888 h_step_hyp_854 hT h,
    supp_subset_lem_42 h_step_hyp_854 hT h,
    ideal_eq_lem_220 h_step_hyp_854 hT h⟩

theorem schemes_curves_mem_of_scheme_lem_16 {Y : Scheme.{u}} (S : Set ↥Y) (x : ↥Y) (hx : x ∈ S) :
    ∃ C : Set ↥Y, x ∈ C ∧ SchemesCurvesNs172 C S := by
  have h_step_hyp_33510 : IsPreirreducible ({(⟨x, hx⟩ : ↥S)} : Set ↥S) := by
    intro u v _ _ hu core_arithmetic_eq_lem_15176
    obtain ⟨p, hp, hpu⟩ := hu
    obtain ⟨q, hq, hqv⟩ := core_arithmetic_eq_lem_15176
    rw [Set.mem_singleton_iff] at hp hq
    subst hp
    subst hq
    exact ⟨(⟨x, hx⟩ : ↥S), rfl, hpu, hqv⟩
  obtain ⟨t, ht, primeSpectrumIdealPrimeDef, hmax⟩ := exists_preirreducible ({(⟨x, hx⟩ : ↥S)} : Set ↥S) h_step_hyp_33510
  have hxt : (⟨x, hx⟩ : ↥S) ∈ t := primeSpectrumIdealPrimeDef (Set.mem_singleton_iff.2 rfl)
  have hxim : x ∈ Subtype.val '' t := ⟨(⟨x, hx⟩ : ↥S), hxt, rfl⟩
  have h_subset_hyp_206 : Subtype.val '' t ⊆ S := by
    rintro y ⟨p, -, rfl⟩
    exact p.2
  have hpre : IsPreirreducible (Subtype.val '' t) := by
    intro u v hu core_arithmetic_eq_lem_15176 hu' hv'
    obtain ⟨p, h_step_hyp_55206, hpu⟩ := hu'
    obtain ⟨q, h_step_hyp_56790, hqv⟩ := hv'
    obtain ⟨p', h_step_hyp_14744, h_step_hyp_31396⟩ := h_step_hyp_55206
    obtain ⟨q', h_step_hyp_14906, h_step_hyp_60016⟩ := h_step_hyp_56790
    have h_mem_hyp_540 : p' ∈ Subtype.val ⁻¹' u := by
      rw [Set.mem_preimage, h_step_hyp_31396]
      exact hpu
    have h_step_hyp_33372 : q' ∈ Subtype.val ⁻¹' v := by
      rw [Set.mem_preimage, h_step_hyp_60016]
      exact hqv
    obtain ⟨r, log_height_finrank_eq_zero_of_mvpoly_poly_lem, h_le_hyp_10134, hrv⟩ :=
      ht (Subtype.val ⁻¹' u) (Subtype.val ⁻¹' v) (hu.preimage continuous_subtype_val)
        (core_arithmetic_eq_lem_15176.preimage continuous_subtype_val) ⟨p', h_step_hyp_14744, h_mem_hyp_540⟩ ⟨q', h_step_hyp_14906, h_step_hyp_33372⟩
    exact ⟨(r : ↥Y), ⟨r, log_height_finrank_eq_zero_of_mvpoly_poly_lem, rfl⟩, h_le_hyp_10134, hrv⟩
  have hirr : IsIrreducible (Subtype.val '' t) := ⟨⟨x, hxim⟩, hpre⟩
  have h_step_hyp_62772 : ∀ C' : Set ↥Y, IsIrreducible C' → Subtype.val '' t ⊆ C' → C' ⊆ S →
      C' = Subtype.val '' t := by
    intro C' hC' hle h_step_hyp_28376
    have h_step_hyp_43808 : IsPreirreducible (Subtype.val ⁻¹' C' : Set ↥S) := by
      intro u v hu core_arithmetic_eq_lem_15176 hu' hv'
      obtain ⟨u₀, h_ne_zero_hyp_810, h_step_hyp_6840⟩ : ∃ u₀ : Set ↥Y, IsOpen u₀ ∧ Subtype.val ⁻¹' u₀ = u :=
        isOpen_induced_iff.1 hu
      obtain ⟨v₀, hv₀, h_step_hyp_35560⟩ : ∃ v₀ : Set ↥Y, IsOpen v₀ ∧ Subtype.val ⁻¹' v₀ = v :=
        isOpen_induced_iff.1 core_arithmetic_eq_lem_15176
      subst h_step_hyp_6840
      subst h_step_hyp_35560
      obtain ⟨p, hp, hpu⟩ := hu'
      obtain ⟨q, hq, hqv⟩ := hv'
      obtain ⟨y, h_mem_hyp_3912, h_step_hyp_306, hyv⟩ :=
        hC'.2 u₀ v₀ h_ne_zero_hyp_810 hv₀ ⟨(p : ↥Y), hp, hpu⟩ ⟨(q : ↥Y), hq, hqv⟩
      exact ⟨(⟨y, h_step_hyp_28376 h_mem_hyp_3912⟩ : ↥S), h_mem_hyp_3912, h_step_hyp_306, hyv⟩
    have h_subset_hyp_196 : t ⊆ Subtype.val ⁻¹' C' := fun p hp => hle ⟨p, hp, rfl⟩
    have h_eq_hyp_322 : Subtype.val ⁻¹' C' = t := hmax _ h_step_hyp_43808 h_subset_hyp_196
    refine Set.Subset.antisymm ?_ hle
    intro y hy
    refine ⟨(⟨y, h_step_hyp_28376 hy⟩ : ↥S), ?_, rfl⟩
    rw [← h_eq_hyp_322]
    exact hy
  refine ⟨Subtype.val '' t, hxim, ?_⟩
  show IsIrreducible (Subtype.val '' t) ∧ Subtype.val '' t ⊆ S ∧
    ∀ C' : Set ↥Y, IsIrreducible C' → Subtype.val '' t ⊆ C' → C' ⊆ S → C' = Subtype.val '' t
  exact ⟨hirr, h_subset_hyp_206, h_step_hyp_62772⟩

theorem schemes_curves_mem_of_ideal_supp_lem {Y : Scheme.{u}}
    (L : List Y.IdealSheafData) (J : Finset (Fin L.length)) (x : ↥Y)
    (hx : x ∈ (↑(idealIdealDef_14 L J).support : Set ↥Y)) :
    ∃ C : Set ↥Y, x ∈ C ∧ C ∈ mvpoly_poly_ideal_eq_lem_2 L J := by
  obtain ⟨C, hxC, hcomp⟩ :=
    schemes_curves_mem_of_scheme_lem_16 (↑(idealIdealDef_14 L J).support : Set ↥Y) x hx
  exact ⟨C, hxC, (supp_iff_of_ideal_scheme_lem_4 L J C).2 hcomp⟩

theorem schemes_curves_eq_lem_386 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    {T : SchemesCurvesNs932.{u}} (hT : SchemesCurvesNs122.SchemesCurvesNs50 T)
    (h : IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary = 0) :
    IsIdealAbsIdealIffPred2 T.ideal T.mult = (∅ : Set ↥T.scheme) := by
  classical
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 coeff_ne_zero_of_val_lem
  obtain ⟨U, hxU, a, h_step_hyp_18768⟩ := hT.prop_fld_2180 x hx
  have h_step_hyp_6248 : 1 ≤ T.mult := hT.valid.one_le_mult
  have h_step_hyp_34698 : (T.mult : ℕ∞) ≤ idealIdealDef_62 T.ideal x := (schemes_curves_iff_of_ideal_lem_38 _ _ _).1 hx
  have h_step_hyp_30152 : idealIdealDef_62 T.ideal x
      = ((∑ j ∈ idealSchemeDef_70 T.boundary x, a j : ℕ) : ℕ∞) :=
    sum_mem_lem_1750 h_step_hyp_854 hT x U hxU a h_step_hyp_18768
  have h_ideal_ne_zero_hyp : (idealSchemeDef_70 T.boundary x).Nonempty := by
    rcases Finset.eq_empty_or_nonempty (idealSchemeDef_70 T.boundary x) with he | hne'
    · exfalso
      rw [he, Finset.sum_empty] at h_step_hyp_30152
      rw [h_step_hyp_30152] at h_step_hyp_34698
      have hm0 : T.mult ≤ 0 := by exact_mod_cast h_step_hyp_34698
      omega
    · exact hne'
  have h_mem_hyp_1918 : x ∈ (↑(idealIdealDef_14 T.boundary (idealSchemeDef_70 T.boundary x)).support :
      Set ↥T.scheme) :=
    supp_mem_of_ideal_lem_24 T.boundary (idealSchemeDef_70 T.boundary x) x
      fun j hj => (supp_iff_of_ideal_scheme_lem_30 T.boundary x j).1 hj
  obtain ⟨C, hxC, hcomp⟩ :=
    schemes_curves_mem_of_scheme_lem_16
      (↑(idealIdealDef_14 T.boundary (idealSchemeDef_70 T.boundary x)).support : Set ↥T.scheme) x h_mem_hyp_1918
  have h_poly_hyp_52 : C ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary (idealSchemeDef_70 T.boundary x) :=
    (supp_iff_of_ideal_scheme_lem_4 T.boundary (idealSchemeDef_70 T.boundary x) C).2 hcomp
  have h_step_hyp_31030 : idealIrredIdealDef_2 T.ideal C
      = ((∑ j ∈ idealSchemeDef_70 T.boundary x, a j : ℕ) : ℕ∞) :=
    sum_mem_lem_1046 h_step_hyp_854 hT h_poly_hyp_52 hxC U hxU a h_step_hyp_18768
  have h_step_hyp_14092 : (T.mult : ℕ∞) ≤ idealIrredIdealDef_2 T.ideal C := by
    rw [h_step_hyp_31030, ← h_step_hyp_30152]
    exact h_step_hyp_34698
  have h_step_hyp_40 : IsIdealPropPred14 T.ideal T.mult T.boundary
      (idealSchemeDef_70 T.boundary x).card (idealSchemeDef_70 T.boundary x) C := by
    unfold IsIdealPropPred14
    refine ⟨?_, ?_, ?_⟩
    · rfl
    · assumption
    · assumption
  have h_mem_hyp_766 : ¬ ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
      IsIdealPropPred14 T.ideal T.mult T.boundary r J C := (schemes_curves_exists_of_ideal_scheme_lem_4 _ _ _).1 h
  have hcard : 1 ≤ (idealSchemeDef_70 T.boundary x).card := by
    have hpos := Finset.card_pos.2 h_ideal_ne_zero_hyp
    omega
  exact h_mem_hyp_766 ⟨(idealSchemeDef_70 T.boundary x).card, hcard,
    idealSchemeDef_70 T.boundary x, C, h_step_hyp_40⟩

theorem schemes_curves_eq_zero_lem_158 {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs)
    (h : IsIdealAbsIdealIffPred2 T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary = 0 := by
  rw [schemes_curves_exists_of_ideal_scheme_lem_4]
  rintro ⟨r, hr, J, C, h_step_hyp_40⟩
  have hC : C ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary J := by
    unfold IsIdealPropPred14 at h_step_hyp_40
    tauto
  have h_step_hyp_30152 : (T.mult : ℕ∞) ≤ idealIrredIdealDef_2 T.ideal C := by
    unfold IsIdealPropPred14 at h_step_hyp_40
    exact h_step_hyp_40.2.2
  have hsub : C ⊆ IsIdealAbsIdealIffPred2 T.ideal T.mult :=
    schemes_curves_subset_lem_22 hT hC T.mult h_step_hyp_30152
  obtain ⟨x, hx⟩ := (irred_prop_of_ideal_scheme_lem hC).1
  rw [h] at hsub
  exact (Set.mem_empty_iff_false x).mp (hsub hx)

def idealSchemeDef_112 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : Set (Finset (Fin L.length) × Set ↥Y) :=
  {p : Finset (Fin L.length) × Set ↥Y |
    IsIdealPropPred14 I m L (IsIdealAbsIdealExistsPred12 I m L) p.1 p.2 ∧ idealIrredIdealDef_2 I p.2 = wittSubspaceDef_336 I m L}

theorem schemes_curves_iff_of_ideal_scheme_lem_4 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (p : Finset (Fin L.length) × Set ↥Y) :
    p ∈ idealSchemeDef_112 I m L ↔
      IsIdealPropPred14 I m L (IsIdealAbsIdealExistsPred12 I m L) p.1 p.2 ∧ idealIrredIdealDef_2 I p.2 = wittSubspaceDef_336 I m L :=
  Iff.rfl

theorem schemes_curves_finite_lem_44 (h_step_hyp_854 : SchemesCurvesNs584.{u}) {T : SchemesCurvesNs932.{u}}
    (hT : SchemesCurvesNs122.SchemesCurvesNs50 T) :
    (idealSchemeDef_112 T.ideal T.mult T.boundary).Finite := by
  refine (abs_exists_lem_438 h_step_hyp_854 hT).subset ?_
  rintro ⟨J, C⟩ ⟨h_step_hyp_40, -⟩
  exact ⟨IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary, h_step_hyp_40⟩

theorem schemes_curves_finite_lem_28 (h_step_hyp_854 : SchemesCurvesNs584.{u}) {T : SchemesCurvesNs932.{u}}
    (hT : SchemesCurvesNs122.SchemesCurvesNs50 T) :
    (idealSchemeDef_96 T.ideal T.mult T.boundary).Finite :=
  (h_step_hyp_854.schemes_curves_finite_lem_22 T hT.valid (idealDef_152 T.ideal T.mult T.boundary)).subset
    (schemes_curves_subset_of_ideal_scheme_lem T.ideal T.mult T.boundary)

end SchemesCurvesNs936

end
