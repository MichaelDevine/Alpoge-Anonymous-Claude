import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafMvpolyEq6
import Reductions.Scheme.SchemeSheafIdealLe
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafContinuousMem
import Reductions.Scheme.SchemeISup2
import Reductions.Scheme.SchemeMvpolyPolyLt
import Reductions.Scheme.SchemeSheafList60

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AuxNs6572

private theorem of_scheme_lem_166 {k : Type u} [Field k] {X X' : Scheme.{u}}
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X')
    [AlgebraicGeometry.IsClosedImmersion τ] [AlgebraicGeometry.Smooth (τ ≫ p)] :
    AlgebraicGeometry.Smooth (τ.ker.subschemeι ≫ p) := by
  have key : inv τ.toImage ≫ τ = τ.ker.subschemeι :=
    (IsIso.inv_comp_eq _).mpr τ.toImage_imageι.symm
  have h2 : τ.ker.subschemeι ≫ p = inv τ.toImage ≫ (τ ≫ p) := by
    rw [← Category.assoc, key]
  rw [h2]
  infer_instance

theorem le_of_scheme_sheaf_lem_59 {X X' : Scheme.{u}} (f : X ⟶ X') (I : X.IdealSheafData) :
    f.ker ≤ I.map f := by
  have h : (⊥ : X.IdealSheafData).map f ≤ I.map f :=
    Scheme.IdealSheafData.map_mono f bot_le
  rwa [Scheme.IdealSheafData.map_bot] at h

theorem le_of_scheme_sheaf_lem_41 {k : Type u} [Field k] [CharZero k]
    {X X' : Scheme.{u}} (p : X' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (τ : X ⟶ X') [AlgebraicGeometry.IsClosedImmersion τ]
    [AlgebraicGeometry.Smooth (τ ≫ p)]
    (aux_sym_5181 : AuxNs2963 τ.ker) (I : X.IdealSheafData) (x : ↥X') :
    aux_sym_9990 (I.map τ) x ≤ 1 := by
  refine le_trans (le_of_sheaf_lem_17 (le_of_scheme_sheaf_lem_59 τ I) x) ?_
  by_cases hx : x ∈ τ.ker.support
  · have : AlgebraicGeometry.Smooth (τ.ker.subschemeι ≫ p) := of_scheme_lem_166 p τ
    obtain ⟨U, m, c, S, hxU, hU, hD⟩ :=
      finset_eq_of_scheme_sheaf_lem_2 p τ.ker x hx
    have hD' : τ.ker.comap U.ι = c.finsetDef_119 S := hD
    rcases S.eq_empty_or_nonempty with hS | ⟨j, hj⟩
    · subst hS
      exfalso
      have h_step_40667 : c.finsetDef_119 (∅ : Finset (Fin m))
          = (⊥ : (schemeDef_157 k m).IdealSheafData).comap c.map := by
        rw [AuxNs4495.comap_eq_of_scheme_finset_lem_2, finset_eq_lem_152]
      have h_step_47225 : (U : Set ↥X') ⊆ (τ.ker.support : Set ↥X') := by
        intro y hy
        have hy' : y ∈ Set.range ⇑U.ι.base := by
          rw [Scheme.Opens.range_ι]
          exact hy
        obtain ⟨z, rfl⟩ := hy'
        have h1 : z ∈ ((τ.ker.comap U.ι).support : Set ↥U.toScheme) := by
          rw [hD', h_step_40667, comap_eq_of_scheme_sheaf_lem_187]
          simp [Scheme.IdealSheafData.support_bot]
        rw [comap_eq_of_scheme_sheaf_lem_187] at h1
        exact h1
      have h_step_27299 : irreducibleComponent x ∈ irreducibleComponents ↥X' :=
        irreducibleComponent_mem_irreducibleComponents x
      refine aux_sym_5181 _ h_step_27299 ?_
      have aux_sym_446 := aux_eq_lem_4302 (isClosed_irreducibleComponent)
        (isIrreducible_irreducibleComponent) U.2 ⟨x, mem_irreducibleComponent, hxU⟩
      rw [← aux_sym_446]
      refine closure_minimal ?_ (τ.ker.support).2
      exact fun y hy => h_step_47225 hy.2
    · exact le_of_sheaf_finset_lem_2 p hU c S j hj τ.ker hD x hxU
  · have h0 : aux_sym_9990 τ.ker x = 0 := (iff_of_sheaf_lem_6 τ.ker x).mpr hx
    rw [h0]
    exact zero_le

theorem lt_of_scheme_lem_7 {k : Type u} [Field k]
    {X X' : Scheme.{u}} (p : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    (τ : X ⟶ X') [AlgebraicGeometry.IsClosedImmersion τ] [Nonempty ↥X]
    (aux_sym_5181 : AuxNs2963 τ.ker) :
    schemeDef_59 X < schemeDef_59 X' := by
  have hfin : topologicalKrullDim ↥X' < ⊤ :=
    lt_of_scheme_lem_12 p ‹AlgebraicGeometry.LocallyOfFiniteType p›
      ‹AlgebraicGeometry.QuasiCompact p›
  have h_step_13798 : Topology.IsClosedEmbedding ⇑τ.base :=
    AlgebraicGeometry.Scheme.Hom.isClosedEmbedding τ
  obtain ⟨z⟩ := ‹Nonempty ↥X›
  refine lt_of_scheme_lem_24 X' X (Set.range ⇑τ.base) h_step_13798.isClosed_range
    ⟨τ.base z, z, rfl⟩ ?_ hfin h_step_13798.toIsEmbedding.toHomeomorph
  intro C hC hsub
  exact aux_sym_5181 C hC (hsub.trans τ.range_subset_ker_support)

end AuxNs6572
