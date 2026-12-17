import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafFinset6
import Reductions.Scheme.SchemeSheafFinset5
import Reductions.Finset.FinsetCardListLe
import Reductions.Scheme.SchemeSheafFinsetEq6
import Reductions.Scheme.SchemeSheafList60

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

namespace AuxNs982

structure AuxNs1365 {Y : Scheme.{u}} (L L' : List Y.IdealSheafData) where
  size : ℕ
  fld_2497 : Fin size → Fin L.length
  fld_2035 : Fin size → Fin L'.length
  fld_1879 : StrictMono fld_2497
  fld_545 : StrictMono fld_2035
  get_eq : ∀ a : Fin size, L.get (fld_2497 a) = L'.get (fld_2035 a)
  fld_2866 : ∀ i : Fin L.length, L.get i ≠ ⊤ → ∃ a : Fin size, fld_2497 a = i
  fld_945 : ∀ i : Fin L'.length, L'.get i ≠ ⊤ → ∃ a : Fin size, fld_2035 a = i

namespace AuxNs1365

def symm {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : AuxNs1365 L L') :
    AuxNs1365 L' L where
  size := h.size
  fld_2497 := h.fld_2035
  fld_2035 := h.fld_2497
  fld_1879 := h.fld_545
  fld_545 := h.fld_1879
  get_eq := fun a => (h.get_eq a).symm
  fld_2866 := h.fld_945
  fld_945 := h.fld_2866

def aux_decl_258 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : AuxNs1365 L L')
    (J : Finset (Fin L.length)) : Finset (Fin h.size) :=
  Finset.filter (fun a => h.fld_2497 a ∈ J) Finset.univ

def aux_sym_166 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : AuxNs1365 L L')
    (J : Finset (Fin L.length)) : Finset (Fin L'.length) :=
  Finset.image h.fld_2035 (h.aux_decl_258 J)

theorem aux_iff_lem_1904 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : AuxNs1365 L L')
    (J : Finset (Fin L.length)) (a : Fin h.size) :
    a ∈ h.aux_decl_258 J ↔ h.fld_2497 a ∈ J := by
  constructor
  · intro ha
    exact (Finset.mem_filter.1 ha).2
  · intro ha
    exact Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩

theorem iff_of_scheme_sheaf_lem_27 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : AuxNs1365 L L')
    (J : Finset (Fin L.length)) (i : Fin L'.length) :
    i ∈ h.aux_sym_166 J ↔ ∃ a : Fin h.size, h.fld_2035 a = i ∧ h.fld_2497 a ∈ J := by
  constructor
  · intro hi
    rcases Finset.mem_image.1 hi with ⟨a, ha, hai⟩
    exact ⟨a, hai, (h.aux_iff_lem_1904 J a).1 ha⟩
  · rintro ⟨a, hai, haJ⟩
    exact Finset.mem_image.2 ⟨a, (h.aux_iff_lem_1904 J a).2 haJ, hai⟩

theorem eq_of_scheme_sheaf_lem_2 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : AuxNs1365 L L') :
    h.symm.symm = h := rfl

end AuxNs1365

private def schemeSheafListDef_49 {Y : Scheme.{u}} (L : List Y.IdealSheafData) : AuxNs1365 L L where
  size := L.length
  fld_2497 := id
  fld_2035 := id
  fld_1879 := strictMono_id
  fld_545 := strictMono_id
  get_eq := fun _ => rfl
  fld_2866 := fun i _ => ⟨i, rfl⟩
  fld_945 := fun i _ => ⟨i, rfl⟩

private def schemeSheafListDef_52 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : AuxNs1365 L L') : AuxNs1365 ((⊤ : Y.IdealSheafData) :: L) L' where
  size := rel.size
  fld_2497 := fun a => (rel.fld_2497 a).succ
  fld_2035 := rel.fld_2035
  fld_1879 := fun a b hab => Fin.succ_lt_succ_iff.2 (rel.fld_1879 hab)
  fld_545 := rel.fld_545
  get_eq := fun a => rel.get_eq a
  fld_2866 := by
    intro i
    refine Fin.cases ?_ ?_ i
    · intro h0
      exact absurd rfl h0
    · intro j hj
      obtain ⟨a, ha⟩ := rel.fld_2866 j hj
      exact ⟨a, by rw [ha]⟩
  fld_945 := rel.fld_945

private def schemeSheafListDef {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : AuxNs1365 L L') : AuxNs1365 L ((⊤ : Y.IdealSheafData) :: L') :=
  (schemeSheafListDef_52 rel.symm).symm

private def schemeSheafListDef_42 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (D : Y.IdealSheafData)
    (rel : AuxNs1365 L L') : AuxNs1365 (D :: L) (D :: L') where
  size := rel.size + 1
  fld_2497 := Fin.cases 0 (fun b => (rel.fld_2497 b).succ)
  fld_2035 := Fin.cases 0 (fun b => (rel.fld_2035 b).succ)
  fld_1879 := by
    intro a b hab
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · exact absurd hab (lt_irrefl _)
      · simp only [Fin.cases_zero, Fin.cases_succ]
        exact Fin.succ_pos _
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · simp at hab
      · simp only [Fin.cases_succ]
        exact Fin.succ_lt_succ_iff.2 (rel.fld_1879 (Fin.succ_lt_succ_iff.1 hab))
  fld_545 := by
    intro a b hab
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · exact absurd hab (lt_irrefl _)
      · simp only [Fin.cases_zero, Fin.cases_succ]
        exact Fin.succ_pos _
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · simp at hab
      · simp only [Fin.cases_succ]
        exact Fin.succ_lt_succ_iff.2 (rel.fld_545 (Fin.succ_lt_succ_iff.1 hab))
  get_eq := by
    intro a
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
    · rfl
    · simp only [Fin.cases_succ]
      exact rel.get_eq a'
  fld_2866 := by
    intro i
    refine Fin.cases ?_ ?_ i
    · intro _
      exact ⟨0, rfl⟩
    · intro j hj
      obtain ⟨a, ha⟩ := rel.fld_2866 j hj
      refine ⟨a.succ, ?_⟩
      simp only [Fin.cases_succ]
      rw [ha]
  fld_945 := by
    intro i
    refine Fin.cases ?_ ?_ i
    · intro _
      exact ⟨0, rfl⟩
    · intro j hj
      obtain ⟨a, ha⟩ := rel.fld_945 j hj
      refine ⟨a.succ, ?_⟩
      simp only [Fin.cases_succ]
      rw [ha]

private theorem sheaf_list_le_of_scheme_lem_2 {Y : Scheme.{u}} (n : ℕ) :
    ∀ L L' : List Y.IdealSheafData, L.length + L'.length ≤ n →
      AuxNs6492.schemeSheafListDef_7 L = AuxNs6492.schemeSheafListDef_7 L' →
      Nonempty (AuxNs1365 L L') := by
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
          | nil => exact ⟨schemeSheafListDef_49 []⟩
  | succ n ih =>
      intro L L' hlen h_step_5932
      cases L with
      | nil =>
          cases L' with
          | nil => exact ⟨schemeSheafListDef_49 []⟩
          | cons D' t' =>
              by_cases hD' : D' = ⊤
              · subst hD'
                have hlen' : ([] : List Y.IdealSheafData).length + t'.length ≤ n := by
                  simp only [List.length_nil, List.length_cons] at hlen ⊢
                  omega
                have h_step_17218 : AuxNs6492.schemeSheafListDef_7 ([] : List Y.IdealSheafData)
                    = AuxNs6492.schemeSheafListDef_7 t' := by
                  simpa [AuxNs6492.schemeSheafListDef_7] using h_step_5932
                obtain ⟨r⟩ := ih [] t' hlen' h_step_17218
                exact ⟨schemeSheafListDef r⟩
              · exfalso
                simp [AuxNs6492.schemeSheafListDef_7, hD'] at h_step_5932
      | cons D t =>
          by_cases hD : D = ⊤
          · subst hD
            have hlen' : t.length + L'.length ≤ n := by
              simp only [List.length_cons] at hlen
              omega
            have h_step_17218 : AuxNs6492.schemeSheafListDef_7 t = AuxNs6492.schemeSheafListDef_7 L' := by
              simpa [AuxNs6492.schemeSheafListDef_7] using h_step_5932
            obtain ⟨r⟩ := ih t L' hlen' h_step_17218
            exact ⟨schemeSheafListDef_52 r⟩
          · cases L' with
            | nil =>
                exfalso
                simp [AuxNs6492.schemeSheafListDef_7, hD] at h_step_5932
            | cons D' t' =>
                by_cases hD' : D' = ⊤
                · subst hD'
                  have hlen' : (D :: t).length + t'.length ≤ n := by
                    simp only [List.length_cons] at hlen ⊢
                    omega
                  have h_step_17218 : AuxNs6492.schemeSheafListDef_7 (D :: t)
                      = AuxNs6492.schemeSheafListDef_7 t' := by
                    simpa [AuxNs6492.schemeSheafListDef_7, hD] using h_step_5932
                  obtain ⟨r⟩ := ih (D :: t) t' hlen' h_step_17218
                  exact ⟨schemeSheafListDef r⟩
                · have hcons : D = D' ∧ AuxNs6492.schemeSheafListDef_7 t
                      = AuxNs6492.schemeSheafListDef_7 t' := by
                    simpa [AuxNs6492.schemeSheafListDef_7, hD, hD'] using h_step_5932
                  obtain ⟨rfl, h_step_17218⟩ := hcons
                  have hlen' : t.length + t'.length ≤ n := by
                    simp only [List.length_cons] at hlen
                    omega
                  obtain ⟨r⟩ := ih t t' hlen' h_step_17218
                  exact ⟨schemeSheafListDef_42 _ r⟩

theorem nonempty_of_scheme_sheaf_lem_5 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (h : AuxNs6492.AuxNs1775 L L') : Nonempty (AuxNs1365 L L') := by
  rw [AuxNs6492.iff_of_scheme_sheaf_lem_17] at h
  exact sheaf_list_le_of_scheme_lem_2 (L.length + L'.length) L L' le_rfl h

theorem of_sheaf_list_lem_57 {Y : Scheme.{u}} (L : List Y.IdealSheafData) :
    AuxNs6492.AuxNs1775 L L :=
  AuxNs6492.AuxNs1775.aux_sym_169 L

theorem of_sheaf_list_lem_52 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (h : AuxNs6492.AuxNs1775 L L') : AuxNs6492.AuxNs1775 L' L :=
  h.symm

theorem of_scheme_sheaf_lem_265 {Y : Scheme.{u}} {L L' L'' : List Y.IdealSheafData}
    (h : AuxNs6492.AuxNs1775 L L') (h' : AuxNs6492.AuxNs1775 L' L'') :
    AuxNs6492.AuxNs1775 L L'' :=
  h.trans h'

theorem of_sheaf_list_lem_59 {Y : Scheme.{u}} {L₁ L₁' L₂ L₂' : List Y.IdealSheafData}
    (h₁ : AuxNs6492.AuxNs1775 L₁ L₁') (h₂ : AuxNs6492.AuxNs1775 L₂ L₂') :
    AuxNs6492.AuxNs1775 (L₁ ++ L₂) (L₁' ++ L₂') :=
  h₁.aux_lem_317 h₂

private theorem sheaf_eq_of_scheme_lem_8 {Y : Scheme.{u}} :
    (↑(⊤ : Y.IdealSheafData).support : Set ↥Y) = ∅ :=
  (AlgebraicGeometry.Scheme.IdealSheafData.iff_of_scheme_sheaf_lem_10
    (⊤ : Y.IdealSheafData)).1 rfl

private theorem eq_of_scheme_sheaf_lem_370 {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) {j : Fin L.length} (hj : j ∈ J) (hg : L.get j = ⊤) :
    sheafFinsetListDef L J = ⊤ := by
  rw [i_sup_eq_of_sheaf_finset_lem]
  refine top_le_iff.mp ?_
  have h2 : L.get j ≤ ⨆ j' ∈ J, L.get j' :=
    le_iSup₂ (f := fun (j' : Fin L.length) (_ : j' ∈ J) => L.get j') j hj
  rw [hg] at h2
  exact h2

private theorem ne_of_scheme_sheaf_lem_7 {Y : Scheme.{u}} {L : List Y.IdealSheafData}
    {J : Finset (Fin L.length)} {C : Set ↥Y} (hC : C ∈ aux_decl_433 L J) :
    ∀ j ∈ J, L.get j ≠ ⊤ := by
  intro j hj hg
  have h1 : sheafFinsetListDef L J = ⊤ := eq_of_scheme_sheaf_lem_370 L J hj hg
  have h2 : C ⊆ (↑(sheafFinsetListDef L J).support : Set ↥Y) := by
    simp only [aux_decl_433, Set.mem_ofPred_eq] at hC
    exact hC.2.1
  rw [h1, sheaf_eq_of_scheme_lem_8] at h2
  exact (of_scheme_sheaf_lem_231 hC).1.ne_empty (Set.subset_empty_iff.1 h2)

private theorem eq_of_scheme_sheaf_lem_43 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (J : Finset (Fin L.length)) (J' : Finset (Fin L'.length))
    (h_step_12015 : sheafFinsetListDef L J = sheafFinsetListDef L' J') : aux_decl_433 L J = aux_decl_433 L' J' := by
  unfold aux_decl_433
  rw [h_step_12015]

private theorem eq_of_scheme_sheaf_lem_314 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : AuxNs1365 L L') (J : Finset (Fin L.length)) (h_step_52168 : ∀ j ∈ J, L.get j ≠ ⊤) :
    sheafFinsetListDef L J = sheafFinsetListDef L' (rel.aux_sym_166 J) := by
  rw [i_sup_eq_of_sheaf_finset_lem, i_sup_eq_of_sheaf_finset_lem]
  apply le_antisymm
  · refine iSup₂_le fun j hj => ?_
    obtain ⟨a, ha⟩ := rel.fld_2866 j (h_step_52168 j hj)
    have hmem : rel.fld_2035 a ∈ rel.aux_sym_166 J :=
      (rel.iff_of_scheme_sheaf_lem_27 J _).2 ⟨a, rfl, by rw [ha]; exact hj⟩
    have h1 : L.get j = L'.get (rel.fld_2035 a) := by
      rw [← ha]; exact rel.get_eq a
    rw [h1]
    exact le_iSup₂ (f := fun (i : Fin L'.length) (_ : i ∈ rel.aux_sym_166 J) => L'.get i)
      (rel.fld_2035 a) hmem
  · refine iSup₂_le fun i hi => ?_
    obtain ⟨a, hai, haJ⟩ := (rel.iff_of_scheme_sheaf_lem_27 J i).1 hi
    have h1 : L'.get i = L.get (rel.fld_2497 a) := by
      rw [← hai]; exact (rel.get_eq a).symm
    rw [h1]
    exact le_iSup₂ (f := fun (j : Fin L.length) (_ : j ∈ J) => L.get j) (rel.fld_2497 a) haJ

private theorem finset_eq_of_scheme_sheaf_lem_4 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : AuxNs1365 L L') (J : Finset (Fin L.length)) (h_step_52168 : ∀ j ∈ J, L.get j ≠ ⊤) :
    Finset.image rel.fld_2497 (rel.aux_decl_258 J) = J := by
  ext j
  constructor
  · intro hj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hj
    exact (rel.aux_iff_lem_1904 J a).1 ha
  · intro hj
    obtain ⟨a, ha⟩ := rel.fld_2866 j (h_step_52168 j hj)
    refine Finset.mem_image.2 ⟨a, ?_, ha⟩
    exact (rel.aux_iff_lem_1904 J a).2 (by rw [ha]; exact hj)

private theorem card_eq_of_scheme_sheaf_lem {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : AuxNs1365 L L') (J : Finset (Fin L.length)) (h_step_52168 : ∀ j ∈ J, L.get j ≠ ⊤) :
    (rel.aux_sym_166 J).card = J.card := by
  have h1 : (rel.aux_sym_166 J).card = (rel.aux_decl_258 J).card :=
    Finset.card_image_of_injective _ rel.fld_545.injective
  have h2 : (Finset.image rel.fld_2497 (rel.aux_decl_258 J)).card = (rel.aux_decl_258 J).card :=
    Finset.card_image_of_injective _ rel.fld_1879.injective
  rw [finset_eq_of_scheme_sheaf_lem_4 rel J h_step_52168] at h2
  rw [h1, ← h2]

private theorem of_scheme_sheaf_lem_113 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : AuxNs1365 L L') {I : Y.IdealSheafData} {m r : ℕ} {J : Finset (Fin L.length)}
    {C : Set ↥Y} (hc : sheafFinsetCardDef_4 I m L r J C) : sheafFinsetCardDef_4 I m L' r (rel.aux_sym_166 J) C := by
  unfold sheafFinsetCardDef_4 at hc ⊢
  obtain ⟨hcard, hC, horder⟩ := hc
  have h_step_52168 : ∀ j ∈ J, L.get j ≠ ⊤ := ne_of_scheme_sheaf_lem_7 hC
  refine ⟨?_, ?_, horder⟩
  · rw [card_eq_of_scheme_sheaf_lem rel J h_step_52168]
    exact hcard
  · rw [← eq_of_scheme_sheaf_lem_43 J (rel.aux_sym_166 J) (eq_of_scheme_sheaf_lem_314 rel J h_step_52168)]
    exact hC

private theorem eq_of_scheme_sheaf_lem_61 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : AuxNs1365 L L') (I : Y.IdealSheafData) (m : ℕ) :
    sheafFinsetListDef_4 I m L = sheafFinsetListDef_4 I m L' := by
  have h_step_28820 : {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
        sheafFinsetCardDef_4 I m L r J C}
      = {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L'.length)) (C : Set ↥Y),
        sheafFinsetCardDef_4 I m L' r J C} := by
    ext r
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hr, J, C, hc⟩
      exact ⟨hr, rel.aux_sym_166 J, C, of_scheme_sheaf_lem_113 rel hc⟩
    · rintro ⟨hr, J, C, hc⟩
      exact ⟨hr, rel.symm.aux_sym_166 J, C, of_scheme_sheaf_lem_113 rel.symm hc⟩
  unfold sheafFinsetListDef_4
  exact congrArg sInf h_step_28820

private theorem finset_i_sup_le_of_scheme_lem {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : AuxNs1365 L L') (I : Y.IdealSheafData) (m r : ℕ) :
    (⨆ (J : Finset (Fin L.length)) (C : Set ↥Y) (_ : sheafFinsetCardDef_4 I m L r J C), sheafDef_15 I C) ≤
      ⨆ (J : Finset (Fin L'.length)) (C : Set ↥Y) (_ : sheafFinsetCardDef_4 I m L' r J C),
        sheafDef_15 I C := by
  refine iSup_le fun J => iSup_le fun C => iSup_le fun hc => ?_
  exact le_iSup_of_le (rel.aux_sym_166 J)
    (le_iSup_of_le C (le_iSup_of_le (of_scheme_sheaf_lem_113 rel hc) le_rfl))

private theorem eq_of_scheme_sheaf_lem_194 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : AuxNs1365 L L') (I : Y.IdealSheafData) (m : ℕ) :
    auxDef_4097 I m L = auxDef_4097 I m L' := by
  have aux_sym_2099 : sheafFinsetListDef_4 I m L = sheafFinsetListDef_4 I m L' := eq_of_scheme_sheaf_lem_61 rel I m
  unfold auxDef_4097
  rw [aux_sym_2099]
  exact le_antisymm (finset_i_sup_le_of_scheme_lem rel I m _) (finset_i_sup_le_of_scheme_lem rel.symm I m _)

private theorem ne_of_scheme_sheaf_lem {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) {J : Finset (Fin L.length)} (aux_sym_5952 : auxDef_13083 I m L J) :
    ∀ j ∈ J, L.get j ≠ ⊤ := by
  unfold auxDef_13083 at aux_sym_5952
  obtain ⟨C, hc, -⟩ := aux_sym_5952
  unfold sheafFinsetCardDef_4 at hc
  exact ne_of_scheme_sheaf_lem_7 hc.2.1

private theorem card_eq_of_scheme_sheaf_lem_4 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) {J : Finset (Fin L.length)} (aux_sym_5952 : auxDef_13083 I m L J) :
    J.card = sheafFinsetListDef_4 I m L := by
  unfold auxDef_13083 at aux_sym_5952
  obtain ⟨C, hc, -⟩ := aux_sym_5952
  unfold sheafFinsetCardDef_4 at hc
  exact hc.1

private theorem of_scheme_sheaf_lem_202 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : AuxNs1365 L L') (I : Y.IdealSheafData) (m : ℕ) {J : Finset (Fin L.length)}
    (aux_sym_5952 : auxDef_13083 I m L J) : auxDef_13083 I m L' (rel.aux_sym_166 J) := by
  unfold auxDef_13083 at aux_sym_5952 ⊢
  obtain ⟨C, hc, h_step_26621⟩ := aux_sym_5952
  refine ⟨C, ?_, ?_⟩
  · rw [← eq_of_scheme_sheaf_lem_61 rel I m]
    exact of_scheme_sheaf_lem_113 rel hc
  · rw [h_step_26621]
    exact eq_of_scheme_sheaf_lem_194 rel I m

private theorem finset_le_of_scheme_sheaf_lem_3 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (hex : ∃ J : Finset (Fin L.length), auxDef_13083 I m L J) :
    auxDef_13083 I m L (sheafFinsetListDef_2 I m L) ∧
      ∀ K : Finset (Fin L.length), auxDef_13083 I m L K →
        finsetSumDef_132 K ≤ finsetSumDef_132 (sheafFinsetListDef_2 I m L) := by
  have aux_sym_8036 : ({c : ℕ | ∃ J : Finset (Fin L.length), auxDef_13083 I m L J ∧
      finsetSumDef_132 J = c}).Nonempty := by
    obtain ⟨J, aux_sym_5952⟩ := hex
    exact ⟨finsetSumDef_132 J, J, aux_sym_5952, rfl⟩
  have hbdd : BddAbove {c : ℕ | ∃ J : Finset (Fin L.length), auxDef_13083 I m L J ∧
      finsetSumDef_132 J = c} := by
    refine ⟨∑ j : Fin L.length, 2 ^ (L.length - 1 - (j : ℕ)), ?_⟩
    rintro c ⟨J, -, rfl⟩
    unfold finsetSumDef_132
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ J)
  have hmem : sheafFinsetListDef_3 I m L ∈ {c : ℕ | ∃ J : Finset (Fin L.length), auxDef_13083 I m L J ∧
      finsetSumDef_132 J = c} := by
    unfold sheafFinsetListDef_3
    exact Nat.sSup_mem aux_sym_8036 hbdd
  obtain ⟨J₀, hJ₀, h_step_10939⟩ := hmem
  have h_step_30059 : ∃ J : Finset (Fin L.length), auxDef_13083 I m L J ∧ finsetSumDef_132 J = sheafFinsetListDef_3 I m L :=
    ⟨J₀, hJ₀, h_step_10939⟩
  have hch : sheafFinsetListDef_2 I m L = h_step_30059.choose := by
    unfold sheafFinsetListDef_2
    exact dif_pos h_step_30059
  have hspec := h_step_30059.choose_spec
  rw [← hch] at hspec
  refine ⟨hspec.1, fun K hK => ?_⟩
  rw [hspec.2]
  unfold sheafFinsetListDef_3
  exact le_csSup hbdd ⟨K, hK, rfl⟩

private theorem eq_of_scheme_sheaf_lem_19 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (hex : ¬ ∃ J : Finset (Fin L.length), auxDef_13083 I m L J) :
    sheafFinsetListDef_2 I m L = ∅ := by
  have hno : ¬ ∃ J : Finset (Fin L.length), auxDef_13083 I m L J ∧ finsetSumDef_132 J = sheafFinsetListDef_3 I m L := by
    rintro ⟨J, aux_sym_5952, -⟩
    exact hex ⟨J, aux_sym_5952⟩
  unfold sheafFinsetListDef_2
  exact dif_neg hno

private theorem eq_of_scheme_sheaf_lem_22 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) {J : Finset (Fin L.length)} (aux_sym_5952 : auxDef_13083 I m L J)
    (hmax : ∀ K : Finset (Fin L.length), auxDef_13083 I m L K → finsetSumDef_132 K ≤ finsetSumDef_132 J) :
    sheafFinsetListDef_2 I m L = J := by
  obtain ⟨hb, aux_sym_1520⟩ := finset_le_of_scheme_sheaf_lem_3 I m L ⟨J, aux_sym_5952⟩
  have h1 : finsetSumDef_132 (sheafFinsetListDef_2 I m L) = finsetSumDef_132 J :=
    le_antisymm (hmax _ hb) (aux_sym_1520 J aux_sym_5952)
  exact finset_injective_lem h1

private theorem ne_of_scheme_sheaf_lem_11 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : ∀ j ∈ sheafFinsetListDef_2 I m L, L.get j ≠ ⊤ := by
  by_cases hex : ∃ J : Finset (Fin L.length), auxDef_13083 I m L J
  · exact ne_of_scheme_sheaf_lem I m L (finset_le_of_scheme_sheaf_lem_3 I m L hex).1
  · rw [eq_of_scheme_sheaf_lem_19 I m L hex]
    intro j hj
    exact absurd hj (by simp)

private theorem iff_of_scheme_sheaf_lem_29 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : AuxNs1365 L L') (J K : Finset (Fin L.length))
    (aux_sym_5952 : ∀ j ∈ J, L.get j ≠ ⊤) (hK : ∀ j ∈ K, L.get j ≠ ⊤) (hcard : J.card = K.card) :
    finsetSumDef_132 (rel.aux_sym_166 K) < finsetSumDef_132 (rel.aux_sym_166 J) ↔
      finsetSumDef_132 K < finsetSumDef_132 J := by
  have h_step_55692 : (rel.aux_sym_166 J).card = (rel.aux_sym_166 K).card := by
    rw [card_eq_of_scheme_sheaf_lem rel J aux_sym_5952, card_eq_of_scheme_sheaf_lem rel K hK]
    exact hcard
  have e1 := list_iff_of_finset_card_lem (rel.aux_sym_166 J) (rel.aux_sym_166 K) h_step_55692
  have e2 := list_iff_of_finset_card_lem J K hcard
  have htJ : rel.aux_sym_166 J = Finset.image rel.fld_2035 (rel.aux_decl_258 J) := rfl
  have aux_sym_9582 : rel.aux_sym_166 K = Finset.image rel.fld_2035 (rel.aux_decl_258 K) := rfl
  have hA := list_iff_of_finset_lem rel.fld_2035 rel.fld_545
    (rel.aux_decl_258 J) (rel.aux_decl_258 K)
  have hB := list_iff_of_finset_lem rel.fld_2497 rel.fld_1879
    (rel.aux_decl_258 J) (rel.aux_decl_258 K)
  rw [finset_eq_of_scheme_sheaf_lem_4 rel J aux_sym_5952, finset_eq_of_scheme_sheaf_lem_4 rel K hK] at hB
  rw [e1, e2, htJ, aux_sym_9582, hA, hB]

private theorem eq_of_scheme_sheaf_lem_81 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : AuxNs1365 L L') (K : Finset (Fin L'.length)) (hK : ∀ i ∈ K, L'.get i ≠ ⊤) :
    rel.aux_sym_166 (rel.symm.aux_sym_166 K) = K := by
  ext i
  constructor
  · intro hi
    obtain ⟨a, hai, haK⟩ := (rel.iff_of_scheme_sheaf_lem_27 _ i).1 hi
    obtain ⟨b, hb1, hb2⟩ := (AuxNs1365.iff_of_scheme_sheaf_lem_27 rel.symm K (rel.fld_2497 a)).1 haK
    have hba : b = a := rel.fld_1879.injective hb1
    subst hba
    rw [← hai]
    exact hb2
  · intro hi
    obtain ⟨a, ha⟩ := rel.fld_945 i (hK i hi)
    refine (rel.iff_of_scheme_sheaf_lem_27 _ i).2 ⟨a, ha, ?_⟩
    refine (AuxNs1365.iff_of_scheme_sheaf_lem_27 rel.symm K (rel.fld_2497 a)).2 ⟨a, rfl, ?_⟩
    show rel.fld_2035 a ∈ K
    rw [ha]
    exact hi

private theorem eq_of_scheme_sheaf_lem_66 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : AuxNs1365 L L') (I : Y.IdealSheafData) (m : ℕ) :
    sheafFinsetListDef_2 I m L' = rel.aux_sym_166 (sheafFinsetListDef_2 I m L) := by
  by_cases hex : ∃ J : Finset (Fin L.length), auxDef_13083 I m L J
  · obtain ⟨h_step_6270, aux_sym_1520⟩ := finset_le_of_scheme_sheaf_lem_3 I m L hex
    refine eq_of_scheme_sheaf_lem_22 I m L' (of_scheme_sheaf_lem_202 rel I m h_step_6270) ?_
    intro K hK
    have hK0 : auxDef_13083 I m L (rel.symm.aux_sym_166 K) := of_scheme_sheaf_lem_202 rel.symm I m hK
    have h_step_26 : rel.aux_sym_166 (rel.symm.aux_sym_166 K) = K :=
      eq_of_scheme_sheaf_lem_81 rel K (ne_of_scheme_sheaf_lem I m L' hK)
    have hcard : (rel.symm.aux_sym_166 K).card = (sheafFinsetListDef_2 I m L).card := by
      rw [card_eq_of_scheme_sheaf_lem_4 I m L hK0, card_eq_of_scheme_sheaf_lem_4 I m L h_step_6270]
    have hlt := iff_of_scheme_sheaf_lem_29 rel (rel.symm.aux_sym_166 K) (sheafFinsetListDef_2 I m L)
      (ne_of_scheme_sheaf_lem I m L hK0) (ne_of_scheme_sheaf_lem I m L h_step_6270) hcard
    have hnot : ¬ (finsetSumDef_132 (sheafFinsetListDef_2 I m L) < finsetSumDef_132 (rel.symm.aux_sym_166 K)) :=
      not_lt.2 (aux_sym_1520 _ hK0)
    have h_step_38668 : ¬ (finsetSumDef_132 (rel.aux_sym_166 (sheafFinsetListDef_2 I m L)) <
        finsetSumDef_132 (rel.aux_sym_166 (rel.symm.aux_sym_166 K))) := fun hc => hnot (hlt.1 hc)
    rw [h_step_26] at h_step_38668
    exact not_lt.1 h_step_38668
  · have hex' : ¬ ∃ J : Finset (Fin L'.length), auxDef_13083 I m L' J := by
      rintro ⟨J, aux_sym_5952⟩
      exact hex ⟨rel.symm.aux_sym_166 J, of_scheme_sheaf_lem_202 rel.symm I m aux_sym_5952⟩
    rw [eq_of_scheme_sheaf_lem_19 I m L' hex', eq_of_scheme_sheaf_lem_19 I m L hex]
    symm
    ext i
    constructor
    · intro hi
      obtain ⟨a, -, ha⟩ := (rel.iff_of_scheme_sheaf_lem_27 _ i).1 hi
      exact absurd ha (by simp)
    · intro hi
      exact absurd hi (by simp)

private theorem eq_of_scheme_sheaf_lem_76 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : AuxNs1365 L L') (I : Y.IdealSheafData) (m : ℕ) :
    sheafListIUnionDef I m L = sheafListIUnionDef I m L' := by
  have aux_sym_2099 := eq_of_scheme_sheaf_lem_61 rel I m
  have hmax := eq_of_scheme_sheaf_lem_194 rel I m
  have hch := eq_of_scheme_sheaf_lem_66 rel I m
  have h_step_52168 := ne_of_scheme_sheaf_lem_11 I m L
  have h_step_14939 : rel.symm.aux_sym_166 (rel.aux_sym_166 (sheafFinsetListDef_2 I m L)) = sheafFinsetListDef_2 I m L :=
    eq_of_scheme_sheaf_lem_81 rel.symm (sheafFinsetListDef_2 I m L) h_step_52168
  have h_step_28820 : {C : Set ↥Y | sheafFinsetCardDef_4 I m L (sheafFinsetListDef_4 I m L) (sheafFinsetListDef_2 I m L) C ∧
        sheafDef_15 I C = auxDef_4097 I m L}
      = {C : Set ↥Y | sheafFinsetCardDef_4 I m L' (sheafFinsetListDef_4 I m L') (sheafFinsetListDef_2 I m L') C ∧
        sheafDef_15 I C = auxDef_4097 I m L'} := by
    ext C
    simp only [Set.mem_ofPred_eq]
    rw [hch, ← aux_sym_2099, ← hmax]
    constructor
    · rintro ⟨hc, h_step_26621⟩
      exact ⟨of_scheme_sheaf_lem_113 rel hc, h_step_26621⟩
    · rintro ⟨hc, h_step_26621⟩
      refine ⟨?_, h_step_26621⟩
      have h2 := of_scheme_sheaf_lem_113 rel.symm hc
      rwa [h_step_14939] at h2
  unfold sheafListIUnionDef
  exact congrArg Set.sUnion h_step_28820

private theorem eq_of_scheme_sheaf_lem_353 {Y : Scheme.{u}} {M M' : Y.IdealSheafData} {S S' : Set ↥Y}
    (hM : M = M') (hS : S = S')
    (h : IsOpen (⇑M.subschemeι ⁻¹' S)) (h' : IsOpen (⇑M'.subschemeι ⁻¹' S')) :
    schemeSheafDef_63 M.subschemeι (⇑M.subschemeι ⁻¹' S) h
      = schemeSheafDef_63 M'.subschemeι (⇑M'.subschemeι ⁻¹' S') h' := by
  subst hM
  subst hS
  rfl

private theorem eq_of_scheme_sheaf_lem_63 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : AuxNs1365 L L') (I : Y.IdealSheafData) (m : ℕ) :
    sheafListDef_13 I m L = sheafListDef_13 I m L' := by
  have aux_sym_2099 := eq_of_scheme_sheaf_lem_61 rel I m
  have aux_sym_4296 := eq_of_scheme_sheaf_lem_76 rel I m
  have hint : sheafFinsetListDef L (sheafFinsetListDef_2 I m L) = sheafFinsetListDef L' (sheafFinsetListDef_2 I m L') := by
    rw [eq_of_scheme_sheaf_lem_66 rel I m]
    exact eq_of_scheme_sheaf_lem_314 rel (sheafFinsetListDef_2 I m L) (ne_of_scheme_sheaf_lem_11 I m L)
  have hiff : (sheafFinsetListDef_4 I m L ≠ 0 ∧
        IsOpen (⇑(sheafFinsetListDef L (sheafFinsetListDef_2 I m L)).subschemeι ⁻¹' sheafListIUnionDef I m L))
      ↔ (sheafFinsetListDef_4 I m L' ≠ 0 ∧
        IsOpen (⇑(sheafFinsetListDef L' (sheafFinsetListDef_2 I m L')).subschemeι ⁻¹' sheafListIUnionDef I m L')) := by
    rw [aux_sym_2099, hint, aux_sym_4296]
  unfold sheafListDef_13
  by_cases hc : sheafFinsetListDef_4 I m L ≠ 0 ∧
      IsOpen (⇑(sheafFinsetListDef L (sheafFinsetListDef_2 I m L)).subschemeι ⁻¹' sheafListIUnionDef I m L)
  · rw [dif_pos hc, dif_pos (hiff.1 hc)]
    exact eq_of_scheme_sheaf_lem_353 hint aux_sym_4296 _ _
  · rw [dif_neg hc, dif_neg (fun hx => hc (hiff.2 hx))]

theorem eq_of_scheme_sheaf_lem_255 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    {L L' : List Y.IdealSheafData} (h : AuxNs6492.AuxNs1775 L L') :
    sheafFinsetListDef_4 I m L = sheafFinsetListDef_4 I m L' := by
  obtain ⟨rel⟩ := nonempty_of_scheme_sheaf_lem_5 h
  exact eq_of_scheme_sheaf_lem_61 rel I m

theorem eq_of_scheme_sheaf_lem_199 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    {L L' : List Y.IdealSheafData} (h : AuxNs6492.AuxNs1775 L L') :
    auxDef_4097 I m L = auxDef_4097 I m L' := by
  obtain ⟨rel⟩ := nonempty_of_scheme_sheaf_lem_5 h
  exact eq_of_scheme_sheaf_lem_194 rel I m

theorem eq_of_scheme_sheaf_lem_358 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    {L L' : List Y.IdealSheafData} (h : AuxNs6492.AuxNs1775 L L') :
    sheafListIUnionDef I m L = sheafListIUnionDef I m L' := by
  obtain ⟨rel⟩ := nonempty_of_scheme_sheaf_lem_5 h
  exact eq_of_scheme_sheaf_lem_76 rel I m

theorem eq_of_scheme_sheaf_lem_48 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    {L L' : List Y.IdealSheafData} (h : AuxNs6492.AuxNs1775 L L') :
    sheafListDef_13 I m L = sheafListDef_13 I m L' := by
  obtain ⟨rel⟩ := nonempty_of_scheme_sheaf_lem_5 h
  exact eq_of_scheme_sheaf_lem_63 rel I m

theorem eq_of_scheme_sheaf_lem_31 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    {L L' : List Y.IdealSheafData} (h : AuxNs6492.AuxNs1775 L L')
    (h_step_50799 : {J : Finset (Fin L.length) | auxDef_13083 I m L J}.Finite) :
    sheafListDef_13 I m L = sheafListDef_13 I m L' :=
  eq_of_scheme_sheaf_lem_48 I m h

end AuxNs982

end AuxNs6572
