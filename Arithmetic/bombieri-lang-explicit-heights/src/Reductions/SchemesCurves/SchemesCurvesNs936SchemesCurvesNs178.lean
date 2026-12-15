import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936CombinatoricsIdealIdeal14
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedIdealScheme
import Reductions.CoreArithmetic.SchemesCurvesNs936CoreArithmeticLe
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart50
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

namespace SchemesCurvesNs122

structure SchemesCurvesNs178 {Y : Scheme.{u}} (L L' : List Y.IdealSheafData) where
  size : ℕ
  val_fld_5666 : Fin size → Fin L.length
  val_fld_4642 : Fin size → Fin L'.length
  val_fld_4262 : StrictMono val_fld_5666
  val_fld_1186 : StrictMono val_fld_4642
  get_eq : ∀ a : Fin size, L.get (val_fld_5666 a) = L'.get (val_fld_4642 a)
  prop_fld_2296 : ∀ i : Fin L.length, L.get i ≠ ⊤ → ∃ a : Fin size, val_fld_5666 a = i
  prop_fld_706 : ∀ i : Fin L'.length, L'.get i ≠ ⊤ → ∃ a : Fin size, val_fld_4642 a = i

namespace SchemesCurvesNs178

def symm {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : SchemesCurvesNs178 L L') :
    SchemesCurvesNs178 L' L where
  size := h.size
  val_fld_5666 := h.val_fld_4642
  val_fld_4642 := h.val_fld_5666
  val_fld_4262 := h.val_fld_1186
  val_fld_1186 := h.val_fld_4262
  get_eq := fun a => (h.get_eq a).symm
  prop_fld_2296 := h.prop_fld_706
  prop_fld_706 := h.prop_fld_2296

def matrixLinearDef_40 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : SchemesCurvesNs178 L L')
    (J : Finset (Fin L.length)) : Finset (Fin h.size) :=
  Finset.filter (fun a => h.val_fld_5666 a ∈ J) Finset.univ

def convex_measure_le_lem_14 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : SchemesCurvesNs178 L L')
    (J : Finset (Fin L.length)) : Finset (Fin L'.length) :=
  Finset.image h.val_fld_4642 (h.matrixLinearDef_40 J)

theorem schemes_curves_iff_of_ideal_scheme_lem_32 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : SchemesCurvesNs178 L L')
    (J : Finset (Fin L.length)) (a : Fin h.size) :
    a ∈ h.matrixLinearDef_40 J ↔ h.val_fld_5666 a ∈ J := by
  constructor
  · intro ha
    exact (Finset.mem_filter.1 ha).2
  · intro ha
    exact Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩

theorem schemes_curves_mem_of_ideal_scheme_lem_34 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : SchemesCurvesNs178 L L')
    (J : Finset (Fin L.length)) (i : Fin L'.length) :
    i ∈ h.convex_measure_le_lem_14 J ↔ ∃ a : Fin h.size, h.val_fld_4642 a = i ∧ h.val_fld_5666 a ∈ J := by
  constructor
  · intro hi
    rcases Finset.mem_image.1 hi with ⟨a, ha, hai⟩
    exact ⟨a, hai, (h.schemes_curves_iff_of_ideal_scheme_lem_32 J a).1 ha⟩
  · rintro ⟨a, hai, haJ⟩
    exact Finset.mem_image.2 ⟨a, (h.schemes_curves_iff_of_ideal_scheme_lem_32 J a).2 haJ, hai⟩

theorem schemes_curves_eq_of_ideal_scheme_lem_2 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : SchemesCurvesNs178 L L') :
    h.symm.symm = h := rfl

end SchemesCurvesNs178

private def idealSchemeDef_104 {Y : Scheme.{u}} (L : List Y.IdealSheafData) : SchemesCurvesNs178 L L where
  size := L.length
  val_fld_5666 := id
  val_fld_4642 := id
  val_fld_4262 := strictMono_id
  val_fld_1186 := strictMono_id
  get_eq := fun _ => rfl
  prop_fld_2296 := fun i _ => ⟨i, rfl⟩
  prop_fld_706 := fun i _ => ⟨i, rfl⟩

private def idealIdealSchemeDef_34 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : SchemesCurvesNs178 L L') : SchemesCurvesNs178 ((⊤ : Y.IdealSheafData) :: L) L' where
  size := rel.size
  val_fld_5666 := fun a => (rel.val_fld_5666 a).succ
  val_fld_4642 := rel.val_fld_4642
  val_fld_4262 := fun a b hab => Fin.succ_lt_succ_iff.2 (rel.val_fld_4262 hab)
  val_fld_1186 := rel.val_fld_1186
  get_eq := fun a => rel.get_eq a
  prop_fld_2296 := by
    intro i
    refine Fin.cases ?_ ?_ i
    · intro h0
      exact absurd rfl h0
    · intro j hj
      obtain ⟨a, ha⟩ := rel.prop_fld_2296 j hj
      exact ⟨a, by rw [ha]⟩
  prop_fld_706 := rel.prop_fld_706

private def idealIdealSchemeDef {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : SchemesCurvesNs178 L L') : SchemesCurvesNs178 L ((⊤ : Y.IdealSheafData) :: L') :=
  (idealIdealSchemeDef_34 rel.symm).symm

private def idealSchemeDef_88 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (D : Y.IdealSheafData)
    (rel : SchemesCurvesNs178 L L') : SchemesCurvesNs178 (D :: L) (D :: L') where
  size := rel.size + 1
  val_fld_5666 := Fin.cases 0 (fun b => (rel.val_fld_5666 b).succ)
  val_fld_4642 := Fin.cases 0 (fun b => (rel.val_fld_4642 b).succ)
  val_fld_4262 := by
    intro a b hab
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · exact absurd hab (lt_irrefl _)
      · simp only [Fin.cases_zero, Fin.cases_succ]
        exact Fin.succ_pos _
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · simp at hab
      · simp only [Fin.cases_succ]
        exact Fin.succ_lt_succ_iff.2 (rel.val_fld_4262 (Fin.succ_lt_succ_iff.1 hab))
  val_fld_1186 := by
    intro a b hab
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · exact absurd hab (lt_irrefl _)
      · simp only [Fin.cases_zero, Fin.cases_succ]
        exact Fin.succ_pos _
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · simp at hab
      · simp only [Fin.cases_succ]
        exact Fin.succ_lt_succ_iff.2 (rel.val_fld_1186 (Fin.succ_lt_succ_iff.1 hab))
  get_eq := by
    intro a
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
    · rfl
    · simp only [Fin.cases_succ]
      exact rel.get_eq a'
  prop_fld_2296 := by
    intro i
    refine Fin.cases ?_ ?_ i
    · intro _
      exact ⟨0, rfl⟩
    · intro j hj
      obtain ⟨a, ha⟩ := rel.prop_fld_2296 j hj
      refine ⟨a.succ, ?_⟩
      simp only [Fin.cases_succ]
      rw [ha]
  prop_fld_706 := by
    intro i
    refine Fin.cases ?_ ?_ i
    · intro _
      exact ⟨0, rfl⟩
    · intro j hj
      obtain ⟨a, ha⟩ := rel.prop_fld_706 j hj
      refine ⟨a.succ, ?_⟩
      simp only [Fin.cases_succ]
      rw [ha]

private theorem ideal_le_of_scheme_lem_4 {Y : Scheme.{u}} (n : ℕ) :
    ∀ L L' : List Y.IdealSheafData, L.length + L'.length ≤ n →
      SchemesCurvesNs932.idealSchemeIdealDef L = SchemesCurvesNs932.idealSchemeIdealDef L' →
      Nonempty (SchemesCurvesNs178 L L') := by
  induction n with
  | zero =>
      intro L L' hlen _
      cases L with
      | cons _ _ =>
          simp only [List.length_cons] at hlen
          omega
      | nil =>
          cases L' with
          | cons _ _ =>
              simp only [List.length_cons, List.length_nil] at hlen
              omega
          | nil => exact ⟨idealSchemeDef_104 []⟩
  | succ n ih =>
      intro L L' hlen h_eq_hyp_1016
      cases L with
      | nil =>
          cases L' with
          | nil => exact ⟨idealSchemeDef_104 []⟩
          | cons D' t' =>
              by_cases hD' : D' = ⊤
              · subst hD'
                have hlen' : ([] : List Y.IdealSheafData).length + t'.length ≤ n := by
                  simp only [List.length_nil, List.length_cons] at hlen ⊢
                  omega
                have h_step_hyp_19458 : SchemesCurvesNs932.idealSchemeIdealDef ([] : List Y.IdealSheafData)
                    = SchemesCurvesNs932.idealSchemeIdealDef t' := by
                  simpa [SchemesCurvesNs932.idealSchemeIdealDef] using h_eq_hyp_1016
                obtain ⟨r⟩ := ih [] t' hlen' h_step_hyp_19458
                exact ⟨idealIdealSchemeDef r⟩
              · exfalso
                simp [SchemesCurvesNs932.idealSchemeIdealDef, hD'] at h_eq_hyp_1016
      | cons D t =>
          by_cases hD : D = ⊤
          · subst hD
            have hlen' : t.length + L'.length ≤ n := by
              simp only [List.length_cons] at hlen
              omega
            have h_step_hyp_19458 : SchemesCurvesNs932.idealSchemeIdealDef t = SchemesCurvesNs932.idealSchemeIdealDef L' := by
              simpa [SchemesCurvesNs932.idealSchemeIdealDef] using h_eq_hyp_1016
            obtain ⟨r⟩ := ih t L' hlen' h_step_hyp_19458
            exact ⟨idealIdealSchemeDef_34 r⟩
          · cases L' with
            | nil =>
                exfalso
                simp [SchemesCurvesNs932.idealSchemeIdealDef, hD] at h_eq_hyp_1016
            | cons D' t' =>
                by_cases hD' : D' = ⊤
                · subst hD'
                  have hlen' : (D :: t).length + t'.length ≤ n := by
                    simp only [List.length_cons] at hlen ⊢
                    omega
                  have h_step_hyp_19458 : SchemesCurvesNs932.idealSchemeIdealDef (D :: t)
                      = SchemesCurvesNs932.idealSchemeIdealDef t' := by
                    simpa [SchemesCurvesNs932.idealSchemeIdealDef, hD] using h_eq_hyp_1016
                  obtain ⟨r⟩ := ih (D :: t) t' hlen' h_step_hyp_19458
                  exact ⟨idealIdealSchemeDef r⟩
                · have hcons : D = D' ∧ SchemesCurvesNs932.idealSchemeIdealDef t
                      = SchemesCurvesNs932.idealSchemeIdealDef t' := by
                    simpa [SchemesCurvesNs932.idealSchemeIdealDef, hD, hD'] using h_eq_hyp_1016
                  obtain ⟨rfl, h_step_hyp_19458⟩ := hcons
                  have hlen' : t.length + t'.length ≤ n := by
                    simp only [List.length_cons] at hlen
                    omega
                  obtain ⟨r⟩ := ih t t' hlen' h_step_hyp_19458
                  exact ⟨idealSchemeDef_88 _ r⟩

theorem schemes_curves_nonempty_of_ideal_scheme_lem_4 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (h : SchemesCurvesNs932.SchemesCurvesNs256 L L') : Nonempty (SchemesCurvesNs178 L L') := by
  rw [SchemesCurvesNs932.schemes_curves_iff_of_ideal_scheme_lem_14] at h
  exact ideal_le_of_scheme_lem_4 (L.length + L'.length) L L' le_rfl h

theorem ideal_eq_lem_482 {Y : Scheme.{u}} (L : List Y.IdealSheafData) :
    SchemesCurvesNs932.SchemesCurvesNs256 L L :=
  SchemesCurvesNs932.SchemesCurvesNs256.core_arithmetic_eq_lem_114 L

theorem schemes_curves_prop_of_ideal_lem_338 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (h : SchemesCurvesNs932.SchemesCurvesNs256 L L') : SchemesCurvesNs932.SchemesCurvesNs256 L' L :=
  h.symm

theorem schemes_curves_prop_of_ideal_scheme_lem_518 {Y : Scheme.{u}} {L L' L'' : List Y.IdealSheafData}
    (h : SchemesCurvesNs932.SchemesCurvesNs256 L L') (h' : SchemesCurvesNs932.SchemesCurvesNs256 L' L'') :
    SchemesCurvesNs932.SchemesCurvesNs256 L L'' :=
  h.trans h'

theorem schemes_curves_prop_of_ideal_lem_402 {Y : Scheme.{u}} {L₁ L₁' L₂ L₂' : List Y.IdealSheafData}
    (h₁ : SchemesCurvesNs932.SchemesCurvesNs256 L₁ L₁') (h₂ : SchemesCurvesNs932.SchemesCurvesNs256 L₂ L₂') :
    SchemesCurvesNs932.SchemesCurvesNs256 (L₁ ++ L₂) (L₁' ++ L₂') :=
  h₁.computable_eq_lem_22 h₂

private theorem ideal_supp_eq_of_scheme_lem {Y : Scheme.{u}} :
    (↑(⊤ : Y.IdealSheafData).support : Set ↥Y) = ∅ :=
  (AlgebraicGeometry.Scheme.IdealSheafData.supp_iff_of_ideal_scheme_lem_10
    (⊤ : Y.IdealSheafData)).1 rfl

private theorem schemes_curves_eq_of_ideal_scheme_lem_1086 {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) {j : Fin L.length} (hj : j ∈ J) (hg : L.get j = ⊤) :
    idealIdealDef_14 L J = ⊤ := by
  rw [schemes_curves_mem_of_ideal_lem_32]
  refine top_le_iff.mp ?_
  have h2 : L.get j ≤ ⨆ j' ∈ J, L.get j' :=
    le_iSup₂ (f := fun (j' : Fin L.length) (_ : j' ∈ J) => L.get j') j hj
  rw [hg] at h2
  exact h2

private theorem schemes_curves_ne_of_ideal_scheme_lem_16 {Y : Scheme.{u}} {L : List Y.IdealSheafData}
    {J : Finset (Fin L.length)} {C : Set ↥Y} (hC : C ∈ mvpoly_poly_ideal_eq_lem_2 L J) :
    ∀ j ∈ J, L.get j ≠ ⊤ := by
  intro j hj hg
  have h1 : idealIdealDef_14 L J = ⊤ := schemes_curves_eq_of_ideal_scheme_lem_1086 L J hj hg
  have h2 : C ⊆ (↑(idealIdealDef_14 L J).support : Set ↥Y) := by
    simp only [mvpoly_poly_ideal_eq_lem_2, Set.mem_ofPred_eq] at hC
    exact hC.2.1
  rw [h1, ideal_supp_eq_of_scheme_lem] at h2
  exact (irred_prop_of_ideal_scheme_lem hC).1.ne_empty (Set.subset_empty_iff.1 h2)

private theorem schemes_curves_eq_of_ideal_scheme_lem_130 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (J : Finset (Fin L.length)) (J' : Finset (Fin L'.length))
    (h_zmod_eq_hyp_14 : idealIdealDef_14 L J = idealIdealDef_14 L' J') : mvpoly_poly_ideal_eq_lem_2 L J = mvpoly_poly_ideal_eq_lem_2 L' J' := by
  unfold mvpoly_poly_ideal_eq_lem_2
  rw [h_zmod_eq_hyp_14]

private theorem schemes_curves_eq_of_ideal_scheme_lem_914 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : SchemesCurvesNs178 L L') (J : Finset (Fin L.length)) (h_step_hyp_58940 : ∀ j ∈ J, L.get j ≠ ⊤) :
    idealIdealDef_14 L J = idealIdealDef_14 L' (rel.convex_measure_le_lem_14 J) := by
  rw [schemes_curves_mem_of_ideal_lem_32, schemes_curves_mem_of_ideal_lem_32]
  apply le_antisymm
  · refine iSup₂_le fun j hj => ?_
    obtain ⟨a, ha⟩ := rel.prop_fld_2296 j (h_step_hyp_58940 j hj)
    have hmem : rel.val_fld_4642 a ∈ rel.convex_measure_le_lem_14 J :=
      (rel.schemes_curves_mem_of_ideal_scheme_lem_34 J _).2 ⟨a, rfl, by rw [ha]; exact hj⟩
    have h1 : L.get j = L'.get (rel.val_fld_4642 a) := by
      rw [← ha]; exact rel.get_eq a
    rw [h1]
    exact le_iSup₂ (f := fun (i : Fin L'.length) (_ : i ∈ rel.convex_measure_le_lem_14 J) => L'.get i)
      (rel.val_fld_4642 a) hmem
  · refine iSup₂_le fun i hi => ?_
    obtain ⟨a, hai, haJ⟩ := (rel.schemes_curves_mem_of_ideal_scheme_lem_34 J i).1 hi
    have h1 : L'.get i = L.get (rel.val_fld_5666 a) := by
      rw [← hai]; exact (rel.get_eq a).symm
    rw [h1]
    exact le_iSup₂ (f := fun (j : Fin L.length) (_ : j ∈ J) => L.get j) (rel.val_fld_5666 a) haJ

private theorem schemes_curves_eq_of_ideal_scheme_lem_858 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : SchemesCurvesNs178 L L') (J : Finset (Fin L.length)) (h_step_hyp_58940 : ∀ j ∈ J, L.get j ≠ ⊤) :
    Finset.image rel.val_fld_5666 (rel.matrixLinearDef_40 J) = J := by
  ext j
  constructor
  · intro hj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hj
    exact (rel.schemes_curves_iff_of_ideal_scheme_lem_32 J a).1 ha
  · intro hj
    obtain ⟨a, ha⟩ := rel.prop_fld_2296 j (h_step_hyp_58940 j hj)
    refine Finset.mem_image.2 ⟨a, ?_, ha⟩
    exact (rel.schemes_curves_iff_of_ideal_scheme_lem_32 J a).2 (by rw [ha]; exact hj)

private theorem card_eq_of_ideal_scheme_lem {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : SchemesCurvesNs178 L L') (J : Finset (Fin L.length)) (h_step_hyp_58940 : ∀ j ∈ J, L.get j ≠ ⊤) :
    (rel.convex_measure_le_lem_14 J).card = J.card := by
  have h1 : (rel.convex_measure_le_lem_14 J).card = (rel.matrixLinearDef_40 J).card :=
    Finset.card_image_of_injective _ rel.val_fld_1186.injective
  have h2 : (Finset.image rel.val_fld_5666 (rel.matrixLinearDef_40 J)).card = (rel.matrixLinearDef_40 J).card :=
    Finset.card_image_of_injective _ rel.val_fld_4262.injective
  rw [schemes_curves_eq_of_ideal_scheme_lem_858 rel J h_step_hyp_58940] at h2
  rw [h1, ← h2]

private theorem schemes_curves_prop_of_ideal_scheme_lem_218 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : SchemesCurvesNs178 L L') {I : Y.IdealSheafData} {m r : ℕ} {J : Finset (Fin L.length)}
    {C : Set ↥Y} (hc : IsIdealPropPred14 I m L r J C) : IsIdealPropPred14 I m L' r (rel.convex_measure_le_lem_14 J) C := by
  unfold IsIdealPropPred14 at hc ⊢
  obtain ⟨hcard, hC, horder⟩ := hc
  have h_step_hyp_58940 : ∀ j ∈ J, L.get j ≠ ⊤ := schemes_curves_ne_of_ideal_scheme_lem_16 hC
  refine ⟨?_, ?_, horder⟩
  · rw [card_eq_of_ideal_scheme_lem rel J h_step_hyp_58940]
    exact hcard
  · rw [← schemes_curves_eq_of_ideal_scheme_lem_130 J (rel.convex_measure_le_lem_14 J) (schemes_curves_eq_of_ideal_scheme_lem_914 rel J h_step_hyp_58940)]
    exact hC

private theorem schemes_curves_eq_of_ideal_scheme_lem_182 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : SchemesCurvesNs178 L L') (I : Y.IdealSheafData) (m : ℕ) :
    IsIdealAbsIdealExistsPred12 I m L = IsIdealAbsIdealExistsPred12 I m L' := by
  have h_step_hyp_32702 : {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
        IsIdealPropPred14 I m L r J C}
      = {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L'.length)) (C : Set ↥Y),
        IsIdealPropPred14 I m L' r J C} := by
    ext r
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hr, J, C, hc⟩
      exact ⟨hr, rel.convex_measure_le_lem_14 J, C, schemes_curves_prop_of_ideal_scheme_lem_218 rel hc⟩
    · rintro ⟨hr, J, C, hc⟩
      exact ⟨hr, rel.symm.convex_measure_le_lem_14 J, C, schemes_curves_prop_of_ideal_scheme_lem_218 rel.symm hc⟩
  unfold IsIdealAbsIdealExistsPred12
  exact congrArg sInf h_step_hyp_32702

private theorem schemes_curves_le_of_ideal_scheme_lem_118 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : SchemesCurvesNs178 L L') (I : Y.IdealSheafData) (m r : ℕ) :
    (⨆ (J : Finset (Fin L.length)) (C : Set ↥Y) (_ : IsIdealPropPred14 I m L r J C), idealIrredIdealDef_2 I C) ≤
      ⨆ (J : Finset (Fin L'.length)) (C : Set ↥Y) (_ : IsIdealPropPred14 I m L' r J C),
        idealIrredIdealDef_2 I C := by
  refine iSup_le fun J => iSup_le fun C => iSup_le fun hc => ?_
  exact le_iSup_of_le (rel.convex_measure_le_lem_14 J)
    (le_iSup_of_le C (le_iSup_of_le (schemes_curves_prop_of_ideal_scheme_lem_218 rel hc) le_rfl))

private theorem schemes_curves_eq_of_ideal_scheme_lem_566 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : SchemesCurvesNs178 L L') (I : Y.IdealSheafData) (m : ℕ) :
    wittSubspaceDef_336 I m L = wittSubspaceDef_336 I m L' := by
  have artin_galois_exists_of_submodule_matrix_lem : IsIdealAbsIdealExistsPred12 I m L = IsIdealAbsIdealExistsPred12 I m L' := schemes_curves_eq_of_ideal_scheme_lem_182 rel I m
  unfold wittSubspaceDef_336
  rw [artin_galois_exists_of_submodule_matrix_lem]
  exact le_antisymm (schemes_curves_le_of_ideal_scheme_lem_118 rel I m _) (schemes_curves_le_of_ideal_scheme_lem_118 rel.symm I m _)

private theorem schemes_curves_ne_of_ideal_scheme_lem {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) {J : Finset (Fin L.length)} (matrix_eq_zero_lem_168 : IsCoprimeLePred18 I m L J) :
    ∀ j ∈ J, L.get j ≠ ⊤ := by
  unfold IsCoprimeLePred18 at matrix_eq_zero_lem_168
  obtain ⟨C, hc, -⟩ := matrix_eq_zero_lem_168
  unfold IsIdealPropPred14 at hc
  exact schemes_curves_ne_of_ideal_scheme_lem_16 hc.2.1

private theorem card_eq_of_ideal_scheme_lem_6 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) {J : Finset (Fin L.length)} (matrix_eq_zero_lem_168 : IsCoprimeLePred18 I m L J) :
    J.card = IsIdealAbsIdealExistsPred12 I m L := by
  unfold IsCoprimeLePred18 at matrix_eq_zero_lem_168
  obtain ⟨C, hc, -⟩ := matrix_eq_zero_lem_168
  unfold IsIdealPropPred14 at hc
  exact hc.1

private theorem schemes_curves_prop_of_ideal_scheme_lem_412 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : SchemesCurvesNs178 L L') (I : Y.IdealSheafData) (m : ℕ) {J : Finset (Fin L.length)}
    (matrix_eq_zero_lem_168 : IsCoprimeLePred18 I m L J) : IsCoprimeLePred18 I m L' (rel.convex_measure_le_lem_14 J) := by
  unfold IsCoprimeLePred18 at matrix_eq_zero_lem_168 ⊢
  obtain ⟨C, hc, h_step_hyp_30152⟩ := matrix_eq_zero_lem_168
  refine ⟨C, ?_, ?_⟩
  · rw [← schemes_curves_eq_of_ideal_scheme_lem_182 rel I m]
    exact schemes_curves_prop_of_ideal_scheme_lem_218 rel hc
  · rw [h_step_hyp_30152]
    exact schemes_curves_eq_of_ideal_scheme_lem_566 rel I m

private theorem schemes_curves_le_of_ideal_scheme_lem_172 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (hex : ∃ J : Finset (Fin L.length), IsCoprimeLePred18 I m L J) :
    IsCoprimeLePred18 I m L (idealDef_152 I m L) ∧
      ∀ K : Finset (Fin L.length), IsCoprimeLePred18 I m L K →
        idealSumDef_4 K ≤ idealSumDef_4 (idealDef_152 I m L) := by
  have coeff_ne_zero_of_val_lem : ({c : ℕ | ∃ J : Finset (Fin L.length), IsCoprimeLePred18 I m L J ∧
      idealSumDef_4 J = c}).Nonempty := by
    obtain ⟨J, matrix_eq_zero_lem_168⟩ := hex
    exact ⟨idealSumDef_4 J, J, matrix_eq_zero_lem_168, rfl⟩
  have hbdd : BddAbove {c : ℕ | ∃ J : Finset (Fin L.length), IsCoprimeLePred18 I m L J ∧
      idealSumDef_4 J = c} := by
    refine ⟨∑ j : Fin L.length, 2 ^ (L.length - 1 - (j : ℕ)), ?_⟩
    rintro c ⟨J, -, rfl⟩
    unfold idealSumDef_4
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ J)
  have hmem : IsIdealAbsIdealExistsPred8 I m L ∈ {c : ℕ | ∃ J : Finset (Fin L.length), IsCoprimeLePred18 I m L J ∧
      idealSumDef_4 J = c} := by
    unfold IsIdealAbsIdealExistsPred8
    exact Nat.sSup_mem coeff_ne_zero_of_val_lem hbdd
  obtain ⟨J₀, hJ₀, h_exp_eq_hyp_4⟩ := hmem
  have h_exists_hyp_258 : ∃ J : Finset (Fin L.length), IsCoprimeLePred18 I m L J ∧ idealSumDef_4 J = IsIdealAbsIdealExistsPred8 I m L :=
    ⟨J₀, hJ₀, h_exp_eq_hyp_4⟩
  have hch : idealDef_152 I m L = h_exists_hyp_258.choose := by
    unfold idealDef_152
    exact dif_pos h_exists_hyp_258
  have hspec := h_exists_hyp_258.choose_spec
  rw [← hch] at hspec
  refine ⟨hspec.1, fun K hK => ?_⟩
  rw [hspec.2]
  unfold IsIdealAbsIdealExistsPred8
  exact le_csSup hbdd ⟨K, hK, rfl⟩

private theorem schemes_curves_eq_of_ideal_scheme_lem_56 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (hex : ¬ ∃ J : Finset (Fin L.length), IsCoprimeLePred18 I m L J) :
    idealDef_152 I m L = ∅ := by
  have hno : ¬ ∃ J : Finset (Fin L.length), IsCoprimeLePred18 I m L J ∧ idealSumDef_4 J = IsIdealAbsIdealExistsPred8 I m L := by
    rintro ⟨J, matrix_eq_zero_lem_168, -⟩
    exact hex ⟨J, matrix_eq_zero_lem_168⟩
  unfold idealDef_152
  exact dif_neg hno

private theorem schemes_curves_eq_of_ideal_scheme_lem_66 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) {J : Finset (Fin L.length)} (matrix_eq_zero_lem_168 : IsCoprimeLePred18 I m L J)
    (hmax : ∀ K : Finset (Fin L.length), IsCoprimeLePred18 I m L K → idealSumDef_4 K ≤ idealSumDef_4 J) :
    idealDef_152 I m L = J := by
  obtain ⟨hb, combinatoricsGraphDef_132⟩ := schemes_curves_le_of_ideal_scheme_lem_172 I m L ⟨J, matrix_eq_zero_lem_168⟩
  have h1 : idealSumDef_4 (idealDef_152 I m L) = idealSumDef_4 J :=
    le_antisymm (hmax _ hb) (combinatoricsGraphDef_132 J matrix_eq_zero_lem_168)
  exact inj_eq_lem_312 h1

private theorem schemes_curves_ne_of_ideal_scheme_lem_22 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : ∀ j ∈ idealDef_152 I m L, L.get j ≠ ⊤ := by
  by_cases hex : ∃ J : Finset (Fin L.length), IsCoprimeLePred18 I m L J
  · exact schemes_curves_ne_of_ideal_scheme_lem I m L (schemes_curves_le_of_ideal_scheme_lem_172 I m L hex).1
  · rw [schemes_curves_eq_of_ideal_scheme_lem_56 I m L hex]
    intro j hj
    exact absurd hj (by simp)

private theorem schemes_curves_iff_of_ideal_card_lem {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : SchemesCurvesNs178 L L') (J K : Finset (Fin L.length))
    (matrix_eq_zero_lem_168 : ∀ j ∈ J, L.get j ≠ ⊤) (hK : ∀ j ∈ K, L.get j ≠ ⊤) (hcard : J.card = K.card) :
    idealSumDef_4 (rel.convex_measure_le_lem_14 K) < idealSumDef_4 (rel.convex_measure_le_lem_14 J) ↔
      idealSumDef_4 K < idealSumDef_4 J := by
  have h_finrank_hyp_70 : (rel.convex_measure_le_lem_14 J).card = (rel.convex_measure_le_lem_14 K).card := by
    rw [card_eq_of_ideal_scheme_lem rel J matrix_eq_zero_lem_168, card_eq_of_ideal_scheme_lem rel K hK]
    exact hcard
  have e1 := core_arithmetic_iff_of_card_lem_2 (rel.convex_measure_le_lem_14 J) (rel.convex_measure_le_lem_14 K) h_finrank_hyp_70
  have e2 := core_arithmetic_iff_of_card_lem_2 J K hcard
  have htJ : rel.convex_measure_le_lem_14 J = Finset.image rel.val_fld_4642 (rel.matrixLinearDef_40 J) := rfl
  have cardSumDef_10 : rel.convex_measure_le_lem_14 K = Finset.image rel.val_fld_4642 (rel.matrixLinearDef_40 K) := rfl
  have hA := core_arithmetic_iff_lem_606 rel.val_fld_4642 rel.val_fld_1186
    (rel.matrixLinearDef_40 J) (rel.matrixLinearDef_40 K)
  have hB := core_arithmetic_iff_lem_606 rel.val_fld_5666 rel.val_fld_4262
    (rel.matrixLinearDef_40 J) (rel.matrixLinearDef_40 K)
  rw [schemes_curves_eq_of_ideal_scheme_lem_858 rel J matrix_eq_zero_lem_168, schemes_curves_eq_of_ideal_scheme_lem_858 rel K hK] at hB
  rw [e1, e2, htJ, cardSumDef_10, hA, hB]

private theorem schemes_curves_eq_of_ideal_scheme_lem_242 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : SchemesCurvesNs178 L L') (K : Finset (Fin L'.length)) (hK : ∀ i ∈ K, L'.get i ≠ ⊤) :
    rel.convex_measure_le_lem_14 (rel.symm.convex_measure_le_lem_14 K) = K := by
  ext i
  constructor
  · intro hi
    obtain ⟨a, hai, haK⟩ := (rel.schemes_curves_mem_of_ideal_scheme_lem_34 _ i).1 hi
    obtain ⟨b, hb1, hb2⟩ := (SchemesCurvesNs178.schemes_curves_mem_of_ideal_scheme_lem_34 rel.symm K (rel.val_fld_5666 a)).1 haK
    have hba : b = a := rel.val_fld_4262.injective hb1
    subst hba
    rw [← hai]
    exact hb2
  · intro hi
    obtain ⟨a, ha⟩ := rel.prop_fld_706 i (hK i hi)
    refine (rel.schemes_curves_mem_of_ideal_scheme_lem_34 _ i).2 ⟨a, ha, ?_⟩
    refine (SchemesCurvesNs178.schemes_curves_mem_of_ideal_scheme_lem_34 rel.symm K (rel.val_fld_5666 a)).2 ⟨a, rfl, ?_⟩
    show rel.val_fld_4642 a ∈ K
    rw [ha]
    exact hi

private theorem schemes_curves_eq_of_ideal_scheme_lem_192 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : SchemesCurvesNs178 L L') (I : Y.IdealSheafData) (m : ℕ) :
    idealDef_152 I m L' = rel.convex_measure_le_lem_14 (idealDef_152 I m L) := by
  by_cases hex : ∃ J : Finset (Fin L.length), IsCoprimeLePred18 I m L J
  · obtain ⟨h_step_hyp_7160, combinatoricsGraphDef_132⟩ := schemes_curves_le_of_ideal_scheme_lem_172 I m L hex
    refine schemes_curves_eq_of_ideal_scheme_lem_66 I m L' (schemes_curves_prop_of_ideal_scheme_lem_412 rel I m h_step_hyp_7160) ?_
    intro K hK
    have hK0 : IsCoprimeLePred18 I m L (rel.symm.convex_measure_le_lem_14 K) := schemes_curves_prop_of_ideal_scheme_lem_412 rel.symm I m hK
    have h_step_hyp_32 : rel.convex_measure_le_lem_14 (rel.symm.convex_measure_le_lem_14 K) = K :=
      schemes_curves_eq_of_ideal_scheme_lem_242 rel K (schemes_curves_ne_of_ideal_scheme_lem I m L' hK)
    have hcard : (rel.symm.convex_measure_le_lem_14 K).card = (idealDef_152 I m L).card := by
      rw [card_eq_of_ideal_scheme_lem_6 I m L hK0, card_eq_of_ideal_scheme_lem_6 I m L h_step_hyp_7160]
    have hlt := schemes_curves_iff_of_ideal_card_lem rel (rel.symm.convex_measure_le_lem_14 K) (idealDef_152 I m L)
      (schemes_curves_ne_of_ideal_scheme_lem I m L hK0) (schemes_curves_ne_of_ideal_scheme_lem I m L h_step_hyp_7160) hcard
    have hnot : ¬ (idealSumDef_4 (idealDef_152 I m L) < idealSumDef_4 (rel.symm.convex_measure_le_lem_14 K)) :=
      not_lt.2 (combinatoricsGraphDef_132 _ hK0)
    have h_not_hyp_148 : ¬ (idealSumDef_4 (rel.convex_measure_le_lem_14 (idealDef_152 I m L)) <
        idealSumDef_4 (rel.convex_measure_le_lem_14 (rel.symm.convex_measure_le_lem_14 K))) := fun hc => hnot (hlt.1 hc)
    rw [h_step_hyp_32] at h_not_hyp_148
    exact not_lt.1 h_not_hyp_148
  · have hex' : ¬ ∃ J : Finset (Fin L'.length), IsCoprimeLePred18 I m L' J := by
      rintro ⟨J, matrix_eq_zero_lem_168⟩
      exact hex ⟨rel.symm.convex_measure_le_lem_14 J, schemes_curves_prop_of_ideal_scheme_lem_412 rel.symm I m matrix_eq_zero_lem_168⟩
    rw [schemes_curves_eq_of_ideal_scheme_lem_56 I m L' hex', schemes_curves_eq_of_ideal_scheme_lem_56 I m L hex]
    symm
    ext i
    constructor
    · intro hi
      obtain ⟨a, -, ha⟩ := (rel.schemes_curves_mem_of_ideal_scheme_lem_34 _ i).1 hi
      exact absurd ha (by simp)
    · intro hi
      exact absurd hi (by simp)

private theorem schemes_curves_eq_of_ideal_scheme_lem_226 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : SchemesCurvesNs178 L L') (I : Y.IdealSheafData) (m : ℕ) :
    idealAbsSchemeDef_6 I m L = idealAbsSchemeDef_6 I m L' := by
  have artin_galois_exists_of_submodule_matrix_lem := schemes_curves_eq_of_ideal_scheme_lem_182 rel I m
  have hmax := schemes_curves_eq_of_ideal_scheme_lem_566 rel I m
  have hch := schemes_curves_eq_of_ideal_scheme_lem_192 rel I m
  have h_step_hyp_58940 := schemes_curves_ne_of_ideal_scheme_lem_22 I m L
  have h_step_hyp_16948 : rel.symm.convex_measure_le_lem_14 (rel.convex_measure_le_lem_14 (idealDef_152 I m L)) = idealDef_152 I m L :=
    schemes_curves_eq_of_ideal_scheme_lem_242 rel.symm (idealDef_152 I m L) h_step_hyp_58940
  have h_step_hyp_32702 : {C : Set ↥Y | IsIdealPropPred14 I m L (IsIdealAbsIdealExistsPred12 I m L) (idealDef_152 I m L) C ∧
        idealIrredIdealDef_2 I C = wittSubspaceDef_336 I m L}
      = {C : Set ↥Y | IsIdealPropPred14 I m L' (IsIdealAbsIdealExistsPred12 I m L') (idealDef_152 I m L') C ∧
        idealIrredIdealDef_2 I C = wittSubspaceDef_336 I m L'} := by
    ext C
    simp only [Set.mem_ofPred_eq]
    rw [hch, ← artin_galois_exists_of_submodule_matrix_lem, ← hmax]
    constructor
    · rintro ⟨hc, h_step_hyp_30152⟩
      exact ⟨schemes_curves_prop_of_ideal_scheme_lem_218 rel hc, h_step_hyp_30152⟩
    · rintro ⟨hc, h_step_hyp_30152⟩
      refine ⟨?_, h_step_hyp_30152⟩
      have h2 := schemes_curves_prop_of_ideal_scheme_lem_218 rel.symm hc
      rwa [h_step_hyp_16948] at h2
  unfold idealAbsSchemeDef_6
  exact congrArg Set.sUnion h_step_hyp_32702

private theorem schemes_curves_eq_of_ideal_scheme_lem_1036 {Y : Scheme.{u}} {M M' : Y.IdealSheafData} {S S' : Set ↥Y}
    (hM : M = M') (hS : S = S')
    (h : IsOpen (⇑M.subschemeι ⁻¹' S)) (h' : IsOpen (⇑M'.subschemeι ⁻¹' S')) :
    idealSchemeSchemeDef_2 M.subschemeι (⇑M.subschemeι ⁻¹' S) h
      = idealSchemeSchemeDef_2 M'.subschemeι (⇑M'.subschemeι ⁻¹' S') h' := by
  subst hM
  subst hS
  rfl

private theorem schemes_curves_eq_of_ideal_scheme_lem_186 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : SchemesCurvesNs178 L L') (I : Y.IdealSheafData) (m : ℕ) :
    idealSchemeIdealDef_12 I m L = idealSchemeIdealDef_12 I m L' := by
  have artin_galois_exists_of_submodule_matrix_lem := schemes_curves_eq_of_ideal_scheme_lem_182 rel I m
  have prop_fld_860 := schemes_curves_eq_of_ideal_scheme_lem_226 rel I m
  have hint : idealIdealDef_14 L (idealDef_152 I m L) = idealIdealDef_14 L' (idealDef_152 I m L') := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_192 rel I m]
    exact schemes_curves_eq_of_ideal_scheme_lem_914 rel (idealDef_152 I m L) (schemes_curves_ne_of_ideal_scheme_lem_22 I m L)
  have hiff : (IsIdealAbsIdealExistsPred12 I m L ≠ 0 ∧
        IsOpen (⇑(idealIdealDef_14 L (idealDef_152 I m L)).subschemeι ⁻¹' idealAbsSchemeDef_6 I m L))
      ↔ (IsIdealAbsIdealExistsPred12 I m L' ≠ 0 ∧
        IsOpen (⇑(idealIdealDef_14 L' (idealDef_152 I m L')).subschemeι ⁻¹' idealAbsSchemeDef_6 I m L')) := by
    rw [artin_galois_exists_of_submodule_matrix_lem, hint, prop_fld_860]
  unfold idealSchemeIdealDef_12
  by_cases hc : IsIdealAbsIdealExistsPred12 I m L ≠ 0 ∧
      IsOpen (⇑(idealIdealDef_14 L (idealDef_152 I m L)).subschemeι ⁻¹' idealAbsSchemeDef_6 I m L)
  · rw [dif_pos hc, dif_pos (hiff.1 hc)]
    exact schemes_curves_eq_of_ideal_scheme_lem_1036 hint prop_fld_860 _ _
  · rw [dif_neg hc, dif_neg (fun hx => hc (hiff.2 hx))]

theorem schemes_curves_eq_of_ideal_scheme_lem_742 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    {L L' : List Y.IdealSheafData} (h : SchemesCurvesNs932.SchemesCurvesNs256 L L') :
    IsIdealAbsIdealExistsPred12 I m L = IsIdealAbsIdealExistsPred12 I m L' := by
  obtain ⟨rel⟩ := schemes_curves_nonempty_of_ideal_scheme_lem_4 h
  exact schemes_curves_eq_of_ideal_scheme_lem_182 rel I m

theorem schemes_curves_eq_of_ideal_scheme_lem_582 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    {L L' : List Y.IdealSheafData} (h : SchemesCurvesNs932.SchemesCurvesNs256 L L') :
    wittSubspaceDef_336 I m L = wittSubspaceDef_336 I m L' := by
  obtain ⟨rel⟩ := schemes_curves_nonempty_of_ideal_scheme_lem_4 h
  exact schemes_curves_eq_of_ideal_scheme_lem_566 rel I m

theorem schemes_curves_eq_of_ideal_scheme_lem_1048 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    {L L' : List Y.IdealSheafData} (h : SchemesCurvesNs932.SchemesCurvesNs256 L L') :
    idealAbsSchemeDef_6 I m L = idealAbsSchemeDef_6 I m L' := by
  obtain ⟨rel⟩ := schemes_curves_nonempty_of_ideal_scheme_lem_4 h
  exact schemes_curves_eq_of_ideal_scheme_lem_226 rel I m

theorem schemes_curves_eq_of_ideal_scheme_lem_140 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    {L L' : List Y.IdealSheafData} (h : SchemesCurvesNs932.SchemesCurvesNs256 L L') :
    idealSchemeIdealDef_12 I m L = idealSchemeIdealDef_12 I m L' := by
  obtain ⟨rel⟩ := schemes_curves_nonempty_of_ideal_scheme_lem_4 h
  exact schemes_curves_eq_of_ideal_scheme_lem_186 rel I m

theorem schemes_curves_eq_of_ideal_abs_lem {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    {L L' : List Y.IdealSheafData} (h : SchemesCurvesNs932.SchemesCurvesNs256 L L')
    (h_step_hyp_57384 : {J : Finset (Fin L.length) | IsCoprimeLePred18 I m L J}.Finite) :
    idealSchemeIdealDef_12 I m L = idealSchemeIdealDef_12 I m L' :=
  schemes_curves_eq_of_ideal_scheme_lem_140 I m h

end SchemesCurvesNs122

end SchemesCurvesNs936
