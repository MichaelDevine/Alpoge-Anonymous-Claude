import Mathlib
import Reductions.Scheme.SchemeSheafMvpolyEq10
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafMvpolyLe
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafKaehlerEq

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace AuxNs6572

section mvpolyLinearMapAlgHomDef_2

variable (k : Type u) [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
  [LocallyOfFiniteType p]

def AuxNs4589 (A : X.IdealSheafData) (m : ℕ) (H : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧
    ((Disjoint (aux_sym_2398 A m) (U : Set ↥X) ∧ schemeSheafComapDef_13 H U = ⊤) ∨
      (∃ (n : ℕ) (c : AuxNs4495 p U n) (j : Fin n),
        schemeSheafComapDef_13 H U = c.finsetDef_119 {j} ∧ sheafDef_23 k p A m c j))

theorem iff_of_sheaf_lem_10 (A : X.IdealSheafData) (m : ℕ) (H : X.IdealSheafData) :
    AuxNs4589 k p A m H ↔
      ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧
        ((Disjoint (aux_sym_2398 A m) (U : Set ↥X) ∧ schemeSheafComapDef_13 H U = ⊤) ∨
          (∃ (n : ℕ) (c : AuxNs4495 p U n) (j : Fin n),
            schemeSheafComapDef_13 H U = c.finsetDef_119 {j} ∧ sheafDef_23 k p A m c j)) :=
  Iff.rfl

end mvpolyLinearMapAlgHomDef_2

section h_step_7591

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
  {p : X ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType p] [AlgebraicGeometry.Smooth p]

theorem AuxNs4589.subset_of_sheaf_lem {A : X.IdealSheafData} {m : ℕ}
    {H : X.IdealSheafData} (h : AuxNs4589 k p A m H) (hm : 1 ≤ m) :
    aux_sym_2398 A m ⊆ (H.support : Set ↥X) := by
  intro x hx
  obtain ⟨U, hU, hxU, h_step_49023⟩ := h x
  rcases h_step_49023 with ⟨hdisj, -⟩ | ⟨n, c, j, hH, aux_sym_2239⟩
  · exact absurd hxU (Set.disjoint_left.mp hdisj hx)
  · have hmem : c.aux_sym_271 j ∈ (sheafDef_2 k p A m).ideal ⟨U, hU⟩ :=
      (iff_of_sheaf_lem_14 k p A m hU c j).mp aux_sym_2239
    have h_step_14153 :
        H.ideal ⟨U, hU⟩ = Ideal.span (c.aux_sym_271 '' (({j} : Finset (Fin n)) : Set (Fin n))) :=
      c.ideal_eq_of_sheaf_finset_lem hU H {j} hH
    have hle : H.ideal ⟨U, hU⟩ ≤ (sheafDef_2 k p A m).ideal ⟨U, hU⟩ := by
      rw [h_step_14153, Finset.coe_singleton, Set.image_singleton, Ideal.span_le,
        Set.singleton_subset_iff]
      exact hmem
    have hst : sheafIdealDef H x ≤ sheafIdealDef (sheafDef_2 k p A m) x := by
      rw [ideal_eq_of_sheaf_lem_2 H x ⟨U, hU⟩ hxU,
        ideal_eq_of_sheaf_lem_2 (sheafDef_2 k p A m) x ⟨U, hU⟩ hxU]
      exact Ideal.map_mono hle
    have hx' : x ∈ (sheafDef_2 k p A m).support :=
      mem_of_sheaf_lem_2 k p A hm hx
    rw [local_ring_iff_of_sheaf_lem] at hx'
    have hfin : x ∈ H.support := by
      rw [local_ring_iff_of_sheaf_lem]
      exact hst.trans hx'
    exact hfin

end h_step_7591

section Center

theorem le_of_scheme_sheaf_lem_11 (k : Type u) [Field k] [CharZero k] {P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (Z A H : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (h_step_14597 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p))
    (h_step_8684 : (Z.support : Set ↥P) ⊆ aux_sym_2398 A μ)
    (hH : AuxNs4589 k p A μ H) :
    H ≤ Z := by
  have hsupp : Z.support ≤ H.support := fun x hx =>
    (h_step_8684.trans (hH.subset_of_sheaf_lem hμ)) hx
  have h3 : H ≤ Scheme.IdealSheafData.vanishingIdeal Z.support :=
    (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal).mp hsupp
  rwa [scheme_sheaf_eq_lem_25 p Z h_step_14597] at h3

end Center

end AuxNs6572
