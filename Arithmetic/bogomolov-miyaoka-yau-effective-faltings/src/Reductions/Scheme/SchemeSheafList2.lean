import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafMvpoly4
import Reductions.Scheme.SchemeSheafSubmoduleEq
import Reductions.Scheme.SchemeMvpolyPoly
import Reductions.Scheme.SchemeSheafSubmoduleSurjective
import Reductions.Scheme.SchemeSheafMvpoly5
import Reductions.Scheme.SchemeSheafIdeal11
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafList42
import Reductions.Scheme.SchemeSheafDerivationSubset
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafCompact
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdealEq6
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

theorem aux_lem_32990 (T : AuxNs6492.{u}) (hV : T.AuxNs91) (j : ℕ)
    (hj : j < T.boundary.length) :
    TopologicalSpace.NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme := by
  have := hV.aux_lem_606
  have h_step_13798 := AlgebraicGeometry.Scheme.Hom.isClosedEmbedding
    (T.boundary.get ⟨j, hj⟩).subschemeι
  exact h_step_13798.toIsEmbedding.toIsInducing.noetherianSpace

abbrev auxDef_4421 (T : AuxNs6492.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    Set ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
  {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
    connectedComponent x ⊆
      ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' aux_sym_2398 T.ideal T.mult}

theorem aux_lem_16102 (T : AuxNs6492.{u}) (hV : T.AuxNs91) (j : ℕ)
    (hj : j < T.boundary.length) :
    IsClosed (auxDef_4421 T j hj) := by
  have := aux_lem_32990 T hV j hj
  exact TopologicalSpace.NoetherianSpace.aux_subset_lem_150
    ↥(T.boundary.get ⟨j, hj⟩).subscheme
    (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' aux_sym_2398 T.ideal T.mult)

theorem aux_lem_10212 (T : AuxNs6492.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : IsOpen (auxDef_4421 T j hj)) :
    aux_sym_694.schemeSheafDef_33 T j hj =
      schemeSheafDef_45 (T.boundary.get ⟨j, hj⟩) ⟨auxDef_4421 T j hj, h⟩ :=
  aux_sym_694.scheme_subset_lem_3 T j hj h

theorem aux_eq_lem_11324 (T : AuxNs6492.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (h : ¬ IsOpen (auxDef_4421 T j hj)) :
    aux_sym_694.schemeSheafDef_33 T j hj = ⊤ :=
  aux_sym_694.aux_eq_lem_3235 T j hj h

theorem aux_lem_27809 (T : AuxNs6492.{u}) (hV : T.AuxNs91) (j : ℕ)
    (hj : j < T.boundary.length) :
    schemeSheafDef_14 T.aux_sym_535 (T.boundary.get ⟨j, hj⟩) := by
  have hmem : T.boundary.get ⟨j, hj⟩ ∈ T.boundary := by
    simp only [List.get_eq_getElem]
    exact List.getElem_mem hj
  exact ((iff_of_scheme_sheaf_lem_39 T.aux_sym_535 T.boundary).1 hV.aux_sym_2968).1 _ hmem

theorem aux_subset_lem_58 (T : AuxNs6492.{u}) (hV : T.AuxNs91) (j : ℕ)
    (hj : j < T.boundary.length) :
    (((aux_sym_694.schemeSheafDef_33 T j hj).support : Set ↥T.scheme)) ⊆ aux_sym_2398 T.ideal T.mult := by
  by_cases h : IsOpen (auxDef_4421 T j hj)
  · have aux_sym_446 : IsClosed (((⟨auxDef_4421 T j hj, h⟩ :
        (T.boundary.get ⟨j, hj⟩).subscheme.Opens) :
          Set ↥(T.boundary.get ⟨j, hj⟩).subscheme)) := aux_lem_16102 T hV j hj
    rw [aux_lem_10212 T j hj h,
      eq_of_scheme_sheaf_lem_392 (T.boundary.get ⟨j, hj⟩) ⟨auxDef_4421 T j hj, h⟩ aux_sym_446]
    rintro y ⟨x, hx, rfl⟩
    have hx' : connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' aux_sym_2398 T.ideal T.mult := hx
    exact hx' mem_connectedComponent
  · rw [aux_eq_lem_11324 T j hj h]
    intro x hx
    have hx' : x ∈ (⊤ : T.scheme.IdealSheafData).support := hx
    rw [iff_of_sheaf_lem_13] at hx'
    exact absurd (sheaf_eq_lem_6 x) hx'

theorem aux_lem_3088 (T : AuxNs6492.{u}) (hV : T.AuxNs91) (j : ℕ)
    (hj : j < T.boundary.length) :
    Smooth ((aux_sym_694.schemeSheafDef_33 T j hj).subschemeι ≫ T.aux_sym_535) := by
  have h_step_32857 : AlgebraicGeometry.Smooth T.aux_sym_535 := hV.smooth
  by_cases h : IsOpen (auxDef_4421 T j hj)
  · have aux_sym_4595 : AlgebraicGeometry.Smooth
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535) :=
      ((iff_of_scheme_sheaf_lem_36 T.aux_sym_535 (T.boundary.get ⟨j, hj⟩)).1
        (aux_lem_27809 T hV j hj)).2
    rw [aux_lem_10212 T j hj h]
    exact of_scheme_sheaf_lem_208 (T.boundary.get ⟨j, hj⟩)
      ⟨auxDef_4421 T j hj, h⟩ (aux_lem_16102 T hV j hj) T.aux_sym_535
  · rw [aux_eq_lem_11324 T j hj h]
    exact ((iff_of_scheme_sheaf_lem_36 T.aux_sym_535 (⊤ : T.scheme.IdealSheafData)).1
      (sheaf_of_scheme_lem_2 T.aux_sym_535)).2

theorem option_lt_lem (T : AuxNs6492.{u}) (hV : T.AuxNs91) (j : ℕ)
    (hj : j < T.boundary.length) (x : ↥T.scheme)
    (hx : x ∈ (aux_sym_694.schemeSheafDef_33 T j hj).support) :
    ∃ (U : T.scheme.Opens) (_ : x ∈ U) (n : ℕ) (c : AuxNs4495 T.aux_sym_535 U n)
      (a : ℕ → Option (Fin n)) (b : Fin n),
      a j = some b ∧
      (∀ (i : ℕ) (hi : i < T.boundary.length), a i = none →
        schemeSheafComapDef_13 (T.boundary.get ⟨i, hi⟩) U = ⊤) ∧
      (∀ (i : ℕ) (hi : i < T.boundary.length) (t : Fin n), a i = some t →
        schemeSheafComapDef_13 (T.boundary.get ⟨i, hi⟩) U = c.finsetDef_119 {t}) ∧
      (∀ (i i' : ℕ), i < T.boundary.length → i' < T.boundary.length →
        ∀ t : Fin n, a i = some t → a i' = some t → i = i') ∧
      schemeSheafComapDef_13 (aux_sym_694.schemeSheafDef_33 T j hj) U = c.finsetDef_119 {b} := by
  classical
  by_cases hopen : IsOpen (auxDef_4421 T j hj)
  · have h_step_18947 : IsClosed (auxDef_4421 T j hj) := aux_lem_16102 T hV j hj
    have hpre : aux_sym_694.schemeSheafDef_33 T j hj =
        schemeSheafDef_45 (T.boundary.get ⟨j, hj⟩)
          (⟨auxDef_4421 T j hj, hopen⟩ : (T.boundary.get ⟨j, hj⟩).subscheme.Opens) :=
      aux_lem_10212 T j hj hopen
    have h1 : x ∈ ((schemeSheafDef_45 (T.boundary.get ⟨j, hj⟩)
        (⟨auxDef_4421 T j hj, hopen⟩ :
          (T.boundary.get ⟨j, hj⟩).subscheme.Opens)).support : Set ↥T.scheme) := by
      rw [← hpre]
      exact hx
    rw [eq_of_scheme_sheaf_lem_392 (T.boundary.get ⟨j, hj⟩)
      (⟨auxDef_4421 T j hj, hopen⟩ : (T.boundary.get ⟨j, hj⟩).subscheme.Opens) h_step_18947] at h1
    obtain ⟨U₀, h_step_34338, hU₀⟩ := le_of_scheme_sheaf_lem_15 (T.boundary.get ⟨j, hj⟩)
      (⟨auxDef_4421 T j hj, hopen⟩ : (T.boundary.get ⟨j, hj⟩).subscheme.Opens) x h1
    obtain ⟨U₁, h_step_13484, n, c, a, hinj, hnone, hsome⟩ :=
      (((iff_of_scheme_sheaf_lem_39 T.aux_sym_535 T.boundary).1 hV.aux_sym_2968).2 x).aux_lem_7012
    have hUle : U₀ ⊓ U₁ ≤ U₁ := inf_le_right
    have hxU : x ∈ U₀ ⊓ U₁ := ⟨h_step_34338, h_step_13484⟩
    have h_step_16500 : ((T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹ᵁ (U₀ ⊓ U₁)) ≤
        (⟨auxDef_4421 T j hj, hopen⟩ : (T.boundary.get ⟨j, hj⟩).subscheme.Opens) := by
      intro y hy
      exact hU₀ hy.1
    have h_step_6751 : schemeSheafComapDef_13 (aux_sym_694.schemeSheafDef_33 T j hj) (U₀ ⊓ U₁) =
        schemeSheafComapDef_13 (T.boundary.get ⟨j, hj⟩) (U₀ ⊓ U₁) := by
      rw [hpre]
      exact eq_of_scheme_sheaf_lem_4 _ _ h_step_18947 _ h_step_16500
    have h_step_25870 : a j ≠ none := by
      intro haj
      have h2 : schemeSheafComapDef_13 (T.boundary.get ⟨j, hj⟩) U₁ = ⊤ := by
        simpa only [List.get_eq_getElem] using hnone j hj haj
      have h3 : schemeSheafComapDef_13 (aux_sym_694.schemeSheafDef_33 T j hj) (U₀ ⊓ U₁) = ⊤ := by
        rw [h_step_6751]
        exact eq_of_scheme_sheaf_lem_278 _ hUle h2
      exact of_scheme_sheaf_lem_238 _ _ x hxU h3 hx
    have hsplit : ∀ o : Option (Fin n), o ≠ none → ∃ b : Fin n, o = some b := by
      intro o ho
      cases o with
      | none => exact absurd rfl ho
      | some b => exact ⟨b, rfl⟩
    obtain ⟨b, hb⟩ := hsplit (a j) h_step_25870
    refine ⟨U₀ ⊓ U₁, hxU, n, c.aux_decl_105 hUle, a, b, hb, ?_, ?_, ?_, ?_⟩
    · intro i hi hai
      refine eq_of_scheme_sheaf_lem_278 _ hUle ?_
      simpa only [List.get_eq_getElem] using hnone i hi hai
    · intro i hi t hai
      refine eq_of_sheaf_finset_lem_3 hUle c _ {t} ?_
      simpa only [List.get_eq_getElem] using hsome i hi t hai
    · intro i i' hi hi' t h4 h5
      exact hinj i hi i' hi' t h4 h5
    · rw [h_step_6751]
      refine eq_of_sheaf_finset_lem_3 hUle c _ {b} ?_
      simpa only [List.get_eq_getElem] using hsome j hj b hb
  · exfalso
    rw [aux_eq_lem_11324 T j hj hopen] at hx
    exact (iff_of_sheaf_lem_13 (⊤ : T.scheme.IdealSheafData) x).1 hx
      (sheaf_eq_lem_6 x)

theorem aux_lem_1663 (T : AuxNs6492.{u}) (hV : T.AuxNs91) (j : ℕ)
    (hj : j < T.boundary.length) :
    AuxNs5008 (aux_sym_694.schemeSheafDef_33 T j hj) := by
  have h_step_32857 : AlgebraicGeometry.Smooth T.aux_sym_535 := hV.smooth
  by_cases h : IsOpen (auxDef_4421 T j hj)
  · rw [aux_lem_10212 T j hj h]
    exact of_scheme_sheaf_lem_215 (T.boundary.get ⟨j, hj⟩)
      ⟨auxDef_4421 T j hj, h⟩ (aux_lem_16102 T hV j hj)
      (((iff_of_scheme_sheaf_lem_36 T.aux_sym_535 (T.boundary.get ⟨j, hj⟩)).1
        (aux_lem_27809 T hV j hj)).1)
  · rw [aux_eq_lem_11324 T j hj h]
    exact ((iff_of_scheme_sheaf_lem_36 T.aux_sym_535 (⊤ : T.scheme.IdealSheafData)).1
      (sheaf_of_scheme_lem_2 T.aux_sym_535)).1

theorem aux_sym_6935 (T : AuxNs6492.{u}) (hV : T.AuxNs91) (j : ℕ)
    (hj : j < T.boundary.length) :
    AuxNs3933 T.aux_sym_535 (aux_sym_694.schemeSheafDef_33 T j hj) T.boundary := by
  refine of_scheme_sheaf_lem_299 ?_
  intro x hx
  obtain ⟨U, hxU, n, c, a, b, hab, hnone, hsome, hinj, aux_sym_5944⟩ :=
    option_lt_lem T hV j hj x hx
  refine ⟨U, hxU, n, c, a, {b}, ?_, ?_, ?_, aux_sym_5944⟩
  · intro i hi i' hi' t hti h_step_46736
    exact hinj i i' hi hi' t hti h_step_46736
  · intro i hi hni
    exact hnone i hi hni
  · intro i hi t hti
    exact hsome i hi t hti

theorem aux_sym_7963 (T : AuxNs6492.{u}) (hV : T.AuxNs91) (j : ℕ)
    (hj : j < T.boundary.length) :
    AuxNs5124 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj) :=
  of_scheme_sheaf_lem_306 _ (aux_lem_1663 T hV j hj)

theorem sheaf_eq_lem (T : AuxNs6492.{u}) (hV : T.AuxNs91) (j : ℕ)
    (hj : j < T.boundary.length) :
    ∃ J : T.scheme.IdealSheafData,
      aux_sym_694.schemeSheafDef_33 T j hj ^ T.mult * J = T.ideal := by
  have := hV.aux_lem_606
  have : CharZero T.base := hV.charZero
  have : AlgebraicGeometry.Smooth T.aux_sym_535 := hV.smooth
  have hle : T.ideal ≤ aux_sym_694.schemeSheafDef_33 T j hj ^ T.mult :=
    le_of_scheme_sheaf_lem_56 T.aux_sym_535 (aux_sym_694.schemeSheafDef_33 T j hj) T.ideal T.boundary
      (aux_sym_6935 T hV j hj) T.mult (aux_subset_lem_58 T hV j hj)
  exact AuxNs5008.aux_lem_20534
    ((aux_lem_1663 T hV j hj).pow T.mult) hle

theorem aux_lt_lem_1162 :
    ∀ (T : AuxNs6492.{u}) (_ : T.AuxNs91) (j : ℕ) (hj : j < T.boundary.length),
      (((aux_sym_694.schemeSheafDef_33 T j hj).support : Set ↥T.scheme)) ⊆
        aux_sym_2398 T.ideal T.mult :=
  fun T hV j hj => aux_subset_lem_58 T hV j hj

theorem aux_lt_lem_1336 :
    ∀ (T : AuxNs6492.{u}) (_ : T.AuxNs91) (j : ℕ) (hj : j < T.boundary.length),
      AuxNs5124 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj) :=
  fun T hV j hj => aux_sym_7963 T hV j hj

theorem aux_lt_lem_336 :
    ∀ (T : AuxNs6492.{u}) (_ : T.AuxNs91) (j : ℕ) (hj : j < T.boundary.length),
      Smooth ((aux_sym_694.schemeSheafDef_33 T j hj).subschemeι ≫ T.aux_sym_535) :=
  fun T hV j hj => aux_lem_3088 T hV j hj

theorem aux_lt_lem_1352 :
    ∀ (T : AuxNs6492.{u}) (_ : T.AuxNs91) (j : ℕ) (hj : j < T.boundary.length),
      AuxNs3933 T.aux_sym_535 (aux_sym_694.schemeSheafDef_33 T j hj) T.boundary :=
  fun T hV j hj => aux_sym_6935 T hV j hj

theorem sheaf_le_lem_2 :
    ∀ (T : AuxNs6492.{u}) (_ : T.AuxNs91)
      (_ : ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞)) (j : ℕ)
      (hj : j < T.boundary.length),
      ∃ J : T.scheme.IdealSheafData,
        aux_sym_694.schemeSheafDef_33 T j hj ^ T.mult * J = T.ideal :=
  fun T hV _ j hj => sheaf_eq_lem T hV j hj

end AuxNs6572

end
