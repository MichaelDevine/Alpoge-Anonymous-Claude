import Mathlib
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeComapEq
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafFinset7
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

def schemeSheafComapDef_17 : Prop :=
  ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData), AuxNs5124 π Z →
      ∀ x' : ↥X', x' ∉ (schemeSheafComapDef_21 π Z).support →
        ∀ A : T.scheme.IdealSheafData, aux_sym_9990 (A.comap π) x' = aux_sym_9990 A (π x')

theorem aux_lem_12436 (h : AuxNs4130.{u}) :
    schemeSheafComapDef_17.{u} :=
  h.fld_2101

theorem subset_of_scheme_sheaf_lem_19 (h_step_54523 : schemeSheafComapDef_17.{u})
    (T : AuxNs6492.{u}) (hT : T.AuxNs91) (Z : T.scheme.IdealSheafData)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hπ : AuxNs5124 π Z)
    (J : T.scheme.IdealSheafData) (μ : ℕ)
    (aux_sym_5944 : (↑Z.support : Set ↥T.scheme) ⊆ aux_sym_2398 J μ)
    (J' : X'.IdealSheafData)
    (hJ' : schemeSheafComapDef_21 π Z ^ μ * J' = J.comap π)
    (c : ℕ) (hc : c ≤ μ) :
    aux_sym_2398 J' c ⊆ ⇑π ⁻¹' aux_sym_2398 J c := by
  intro x' hx'
  rw [Set.mem_preimage, iff_of_sheaf_lem_16]
  by_cases hE : x' ∈ (schemeSheafComapDef_21 π Z).support
  · have hmem : x' ∈ (↑(Z.comap π).support : Set ↥X') := by
      rw [← comap_eq_of_scheme_sheaf_lem_77 π Z]
      exact hE
    have h_step_38276 : π x' ∈ (↑Z.support : Set ↥T.scheme) := by
      simpa [AlgebraicGeometry.Scheme.IdealSheafData.comap_of_sheaf_lem_21] using hmem
    have h2 : (μ : ℕ∞) ≤ aux_sym_9990 J (π x') := (iff_of_sheaf_lem_16 J μ (π x')).1 (aux_sym_5944 h_step_38276)
    exact le_trans (by exact_mod_cast hc) h2
  · have h1 : aux_sym_9990 (J.comap π) x' = aux_sym_9990 J (π x') := h_step_54523 T hT X' π Z hπ x' hE J
    have h2 := le_of_sheaf_lem_30 (schemeSheafComapDef_21 π Z ^ μ) J' x'
    rw [hJ', h1] at h2
    have h3 : (c : ℕ∞) ≤ aux_sym_9990 J' x' := (iff_of_sheaf_lem_16 J' c x').1 hx'
    exact le_trans h3 (le_trans le_add_self h2)

private theorem eq_of_scheme_lem_372 {X : Scheme.{u}} (s : AuxStruct71 X) {i : ℕ} (h : i ≤ i)
    (x : ↥(s.auxDef_136 i)) : s.aux_decl_44 h x = x :=
  congrFun (congrArg (fun f : s.auxDef_136 i ⟶ s.auxDef_136 i => (f : ↥(s.auxDef_136 i) → ↥(s.auxDef_136 i)))
    (s.aux_eq_lem_12019 h)) x

private theorem eq_of_scheme_lem_188 {X : Scheme.{u}} (s : AuxStruct71 X) {i j l : ℕ} (hij : i ≤ j)
    (hjl : j ≤ l) (x : ↥(s.auxDef_136 l)) :
    s.aux_decl_44 hij (s.aux_decl_44 hjl x) = s.aux_decl_44 (hij.trans hjl) x := by
  have h := s.aux_eq_lem_9867 hij hjl
  calc s.aux_decl_44 hij (s.aux_decl_44 hjl x) = (s.aux_decl_44 hjl ≫ s.aux_decl_44 hij) x := rfl
    _ = s.aux_decl_44 (hij.trans hjl) x := by rw [h]

namespace AuxNs4161

theorem aux_subset_lem_215 (h_step_54523 : schemeSheafComapDef_17.{u})
    (T : AuxNs6492.{u}) (s : T.AuxNs274)
    (aux_sym_1515 : ∀ i ≤ s.toAuxStruct71.length, (T.aux_sym_217 s i).AuxNs91)
    (i : ℕ) (hi : i < s.toAuxStruct71.length) (c : ℕ) (hc : c ≤ T.mult) :
    aux_sym_2398 (s.ideal (i + 1)) c ⊆
      ⇑(s.toAuxStruct71.aux_sym_1013 i) ⁻¹' aux_sym_2398 (s.ideal i) c := by
  have h_step_41242 := aux_sym_1515 i (le_of_lt hi)
  exact subset_of_scheme_sheaf_lem_19 h_step_54523 (T.aux_sym_217 s i) h_step_41242
    (s.toAuxStruct71.center i) (s.toAuxStruct71.auxDef_136 (i + 1)) (s.toAuxStruct71.aux_sym_1013 i)
    (s.toAuxStruct71.aux_lem_28122 i hi) (s.ideal i) T.mult (s.fld_1330 i hi)
    (s.ideal (i + 1)) (s.fld_2193 i hi) c hc

theorem aux_subset_lem_132 (h_step_54523 : schemeSheafComapDef_17.{u})
    (T : AuxNs6492.{u}) (s : T.AuxNs274)
    (aux_sym_1515 : ∀ i ≤ s.toAuxStruct71.length, (T.aux_sym_217 s i).AuxNs91)
    (c : ℕ) (hc : c ≤ T.mult) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ s.toAuxStruct71.length) :
    aux_sym_2398 (s.ideal j) c ⊆ ⇑(s.toAuxStruct71.aux_decl_44 hij) ⁻¹' aux_sym_2398 (s.ideal i) c := by
  revert hj
  induction j, hij using Nat.le_induction with
  | base =>
      intro _ x hx
      rw [Set.mem_preimage, eq_of_scheme_lem_372]
      exact hx
  | succ j hij ih =>
      intro hj1
      have h_step_19727 : j < s.toAuxStruct71.length := Nat.lt_of_succ_le hj1
      have aux_sym_5024 := aux_subset_lem_215 h_step_54523 T s aux_sym_1515 j h_step_19727 c hc
      have h_step_38333 := ih (le_of_lt h_step_19727)
      intro x hx
      rw [Set.mem_preimage]
      have h1 : s.toAuxStruct71.aux_sym_1013 j x ∈ aux_sym_2398 (s.ideal j) c := aux_sym_5024 hx
      have h2 : s.toAuxStruct71.aux_decl_44 hij (s.toAuxStruct71.aux_sym_1013 j x) ∈
          aux_sym_2398 (s.ideal i) c := h_step_38333 h1
      rw [s.toAuxStruct71.aux_eq_lem_9810 j, eq_of_scheme_lem_188] at h2
      exact h2

end AuxNs4161

end AuxNs6572
