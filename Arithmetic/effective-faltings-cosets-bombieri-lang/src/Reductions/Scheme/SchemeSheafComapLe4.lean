import Mathlib
import Reductions.Scheme.SchemeSheafIdeal11
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafEqZero
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafDerivationEq
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList2
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafListIff2
import Reductions.Scheme.SchemeSheafRingHomNe
import Reductions.Scheme.SchemeSheafRingHom13
import Reductions.Scheme.SchemeSheafList44
import Reductions.Scheme.SchemeSheafList12
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafList57
import Reductions.Scheme.SchemeMod12
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

namespace aux_sym_694

private theorem aux_le_lem_390 (T : AuxNs6492.{u}) (h_step_39395 : T.auxDef_7325) (x : ↥T.scheme) :
    aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞) := h_step_39395 x

private theorem aux_lem_30989 (T : AuxNs6492.{u})
    (h : AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535) (h_step_35767 : T.auxDef_9185 h) :
    AuxNs2537 T.base T.aux_sym_535 T.ideal T.mult := h_step_35767

private theorem mem_of_scheme_sheaf_lem_14 {X Y : Scheme.{u}} (f : Y ⟶ X)
    (I : X.IdealSheafData) {y : ↥Y} (hy : y ∈ (I.comap f).support) : f y ∈ I.support := by
  rw [Scheme.IdealSheafData.support_comap] at hy
  exact hy

private theorem aux_sym_1748 (T : AuxNs6492.{u}) (hV : T.AuxNs91) (j : ℕ)
    (hj : j < T.boundary.length) :
    ∀ C₁ ∈ irreducibleComponents ↥(T.boundary.get ⟨j, hj⟩).subscheme,
      ∀ C₂ ∈ irreducibleComponents ↥(T.boundary.get ⟨j, hj⟩).subscheme,
        C₁ ≠ C₂ → Disjoint C₁ C₂ := by
  have := hV.charZero
  have := hV.fld_2769
  have := hV.smooth
  have aux_sym_4595 : AlgebraicGeometry.Smooth ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535) :=
    ((iff_of_scheme_sheaf_lem_36 T.aux_sym_535 (T.boundary.get ⟨j, hj⟩)).mp
      (aux_lem_27809 T hV j hj)).2
  have h := aux_lem_20295
  unfold schemeDef_77 at h
  exact h T.base _ _ aux_sym_4595

private theorem aux_eq_lem_12206 (T : AuxNs6492.{u}) (hV : T.AuxNs91) (j : ℕ)
    (hj : j < T.boundary.length) :
    aux_sym_694.schemeSheafDef_33 T j hj ^ T.mult * aux_sym_694.sheafComapDef T j hj = T.ideal := by
  have hex : ∃ B, aux_sym_694.schemeSheafDef_33 T j hj ^ T.mult * B = T.ideal :=
    sheaf_eq_lem T hV j hj
  have h := eq_of_scheme_sheaf_lem_369 T.ideal (aux_sym_694.schemeSheafDef_33 T j hj) T.mult hex
  simpa [aux_sym_694.sheafComapDef, eq_of_scheme_sheaf_lem_44,
    Scheme.IdealSheafData.comap_id] using h

theorem comap_lem_28 (T : AuxNs6492.{u}) (hV : T.AuxNs91)
    (h_step_39395 : T.auxDef_7325) (h_step_35767 : T.auxDef_9185 hV.fld_2769) (j : ℕ)
    (hj : j < T.boundary.length) :
    AuxNs2963
      ((aux_sym_694.sheafComapDef T j hj).comap (T.boundary.get ⟨j, hj⟩).subschemeι) := by
  have := hV.charZero
  have := hV.fld_2769
  have := hV.smooth
  have : TopologicalSpace.NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
    aux_lem_32990 T hV j hj
  have h_step_34820 : aux_sym_694.schemeSheafDef_33 T j hj ^ T.mult *
      aux_sym_694.sheafComapDef T j hj = T.ideal := aux_eq_lem_12206 T hV j hj
  have horder : ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x =
      (T.mult : ℕ∞) * aux_sym_9990 (aux_sym_694.schemeSheafDef_33 T j hj) x +
        aux_sym_9990 (aux_sym_694.sheafComapDef T j hj) x := by
    intro x
    rw [← h_step_34820, eq_of_scheme_sheaf_lem_206 T.base T.aux_sym_535, eq_of_scheme_sheaf_lem_332 T.base T.aux_sym_535]
  rw [iff_of_scheme_sheaf_lem]
  intro C hC hsub
  obtain ⟨x, hx⟩ := hC.1.1
  by_cases h_step_49023 : ∀ y ∈ C, (T.boundary.get ⟨j, hj⟩).subschemeι y ∈ aux_sym_2398 T.ideal T.mult
  · have hsep := aux_sym_1748 T hV j hj
    have hcc : connectedComponent x ⊆ C :=
      aux_subset_lem_184 hsep hC hx
    have h_step_23867 : x ∈ auxDef_4421 T j hj := by
      intro z hz
      exact h_step_49023 z (hcc hz)
    have hopen : IsOpen (auxDef_4421 T j hj) := aux_sym_4263 T hV j hj
    have aux_sym_446 : IsClosed (auxDef_4421 T j hj) := aux_lem_16102 T hV j hj
    have h_step_19341 : (T.boundary.get ⟨j, hj⟩).subschemeι x ∈
        (aux_sym_694.schemeSheafDef_33 T j hj).support := by
      rw [aux_lem_10212 T j hj hopen]
      have hmem : (T.boundary.get ⟨j, hj⟩).subschemeι x ∈
          ((schemeSheafDef_45 (T.boundary.get ⟨j, hj⟩)
            ⟨auxDef_4421 T j hj, hopen⟩).support : Set ↥T.scheme) := by
        rw [eq_of_scheme_sheaf_lem_392 _ _ aux_sym_446]
        exact ⟨x, h_step_23867, rfl⟩
      exact hmem
    have h_step_24302 : (T.boundary.get ⟨j, hj⟩).subschemeι x ∈
        (aux_sym_694.sheafComapDef T j hj).support :=
      mem_of_scheme_sheaf_lem_14 _ _ (hsub hx)
    have h1 : (1 : ℕ∞) ≤ aux_sym_9990 (aux_sym_694.sheafComapDef T j hj)
        ((T.boundary.get ⟨j, hj⟩).subschemeι x) :=
      (iff_of_sheaf_lem_11 _ _).mpr h_step_24302
    have h2 : (1 : ℕ∞) ≤ aux_sym_9990 (aux_sym_694.schemeSheafDef_33 T j hj)
        ((T.boundary.get ⟨j, hj⟩).subschemeι x) :=
      (iff_of_sheaf_lem_11 _ _).mpr h_step_19341
    have h3 : (T.mult : ℕ∞) + 1 ≤ aux_sym_9990 T.ideal ((T.boundary.get ⟨j, hj⟩).subschemeι x) := by
      calc (T.mult : ℕ∞) + 1 = (T.mult : ℕ∞) * 1 + 1 := by rw [mul_one]
        _ ≤ (T.mult : ℕ∞) * aux_sym_9990 (aux_sym_694.schemeSheafDef_33        T j hj)
              ((T.boundary.get ⟨j, hj⟩).subschemeι x) +
            aux_sym_9990 (aux_sym_694.sheafComapDef T j hj)
              ((T.boundary.get ⟨j, hj⟩).subschemeι x) := by
          gcongr
        _ = aux_sym_9990 T.ideal ((T.boundary.get ⟨j, hj⟩).subschemeι x) := (horder _).symm
    have h4 : aux_sym_9990 T.ideal ((T.boundary.get ⟨j, hj⟩).subschemeι x) ≤ (T.mult : ℕ∞) :=
      aux_le_lem_390 T h_step_39395 _
    have h5 : (T.mult : ℕ∞) + 1 ≤ (T.mult : ℕ∞) := le_trans h3 h4
    have aux_sym_10106 : T.mult + 1 ≤ T.mult := by exact_mod_cast h5
    omega
  · push Not at h_step_49023
    obtain ⟨y, h_step_32025, hy⟩ := h_step_49023
    have hy0 : aux_sym_9990 T.ideal ((T.boundary.get ⟨j, hj⟩).subschemeι y) = 0 := by
      rcases aux_sym_6688 T.base T.aux_sym_535 T.ideal T.mult
        (aux_lem_30989 T hV.fld_2769 h_step_35767)
        ((T.boundary.get ⟨j, hj⟩).subschemeι y) with h | h
      · exact h
      · exact absurd ((iff_of_sheaf_lem_16 T.ideal T.mult _).mpr h) hy
    have hle : aux_sym_9990 (aux_sym_694.sheafComapDef T j hj)
        ((T.boundary.get ⟨j, hj⟩).subschemeι y) ≤ 0 := by
      rw [← hy0, horder]
      exact le_add_self
    have h_step_35628 : aux_sym_9990 (aux_sym_694.sheafComapDef T j hj)
        ((T.boundary.get ⟨j, hj⟩).subschemeι y) = 0 := le_antisymm hle zero_le
    have hmem : (T.boundary.get ⟨j, hj⟩).subschemeι y ∈
        (aux_sym_694.sheafComapDef T j hj).support :=
      mem_of_scheme_sheaf_lem_14 _ _ (hsub h_step_32025)
    rw [← iff_of_sheaf_lem_11, h_step_35628] at hmem
    simp at hmem

theorem aux_lem_29083 (T : AuxNs6492.{u}) (hV : T.AuxNs91)
    (h_step_39395 : T.auxDef_7325) (h_step_35767 : T.auxDef_9185 hV.fld_2769) (j : ℕ)
    (hj : j < T.boundary.length) (h_step_49590 : aux_sym_694.schemeSheafDef_33 T j hj ≠ ⊤) :
    (aux_sym_694.auxDef_6088 T j hj).AuxNs91 := by
  have := hV.charZero
  have := hV.fld_2769
  have := hV.fld_16
  have := hV.smooth
  have aux_sym_4595 : AlgebraicGeometry.Smooth ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535) :=
    ((iff_of_scheme_sheaf_lem_36 T.aux_sym_535 (T.boundary.get ⟨j, hj⟩)).mp
      (aux_lem_27809 T hV j hj)).2
  have := aux_sym_4595
  have h_step_54781 : AlgebraicGeometry.LocallyOfFiniteType
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535) := inferInstance
  have hqc : AlgebraicGeometry.QuasiCompact
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535) := inferInstance
  exact
    { charZero := hV.charZero
      fld_2769 := h_step_54781
      fld_1223 := comap_lem_28 T hV h_step_39395 h_step_35767 j hj
      one_le_mult := hV.one_le_mult
      fld_16 := hqc
      smooth := aux_sym_4595
      aux_sym_2968 := SchemeSheafNs29.comap_lem_30 T hV j hj }

end aux_sym_694

end AuxNs6572

end
