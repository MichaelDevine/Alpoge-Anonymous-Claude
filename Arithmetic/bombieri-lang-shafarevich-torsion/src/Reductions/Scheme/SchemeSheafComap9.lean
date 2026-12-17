import Mathlib
import Reductions.Scheme.SchemeMvpolyPoly
import Reductions.Scheme.SchemeSheafMvpoly5
import Reductions.Scheme.SchemeMvpolyMatrixEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafDerivationMem
import Reductions.Scheme.SchemeSheafMvpolyEq11
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeSheafIdeal28
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafFinsetSubset2
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafListEq17

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

def schemeSheafComapDef_9 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P Y : Scheme.{u})
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (g : Y ⟶ P) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (D : P.IdealSheafData), schemeSheafDef_14 p D → schemeSheafDef_14 (g ≫ p) (D.comap g)

private theorem comap_eq_of_scheme_sheaf_lem_11 {P Y : Scheme.{u}} (g : Y ⟶ P)
    (I : P.IdealSheafData) {U : P.Opens} {V : Y.Opens} {f : V.toScheme ⟶ U.toScheme}
    (hf : f ≫ U.ι = V.ι ≫ g) :
    schemeSheafComapDef_13 (I.comap g) V = (schemeSheafComapDef_13 I U).comap f := by
  rw [comap_eq_of_scheme_sheaf_lem_196, comap_eq_of_scheme_sheaf_lem_196, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, hf]

private theorem comap_le_of_scheme_sheaf_lem_9 {P Y : Scheme.{u}} (g : Y ⟶ P)
    {I J : P.IdealSheafData} {U : P.Opens}
    (hle : schemeSheafComapDef_13 I U ≤ schemeSheafComapDef_13 J U) (V : Y.Opens) (hV : V ≤ g ⁻¹ᵁ U) :
    schemeSheafComapDef_13 (I.comap g) V ≤ schemeSheafComapDef_13 (J.comap g) V := by
  have hf : (Y.homOfLE hV ≫ (g ∣_ U)) ≫ U.ι = V.ι ≫ g := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι]
  rw [comap_eq_of_scheme_sheaf_lem_11 g I hf,
    comap_eq_of_scheme_sheaf_lem_11 g J hf]
  exact Scheme.IdealSheafData.comap_mono _ hle

theorem AuxNs4589.of_scheme_sheaf_lem_100 {k : Type u} [Field k] [CharZero k]
    {P : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] {A : P.IdealSheafData} {μ : ℕ}
    {H : P.IdealSheafData} (h : AuxNs4589 k p A μ H) :
    schemeSheafDef_14 p H := by
  refine of_sheaf_lem_19 H ?_
  intro x
  obtain ⟨U, hU, hxU, h_step_49023⟩ := h x
  rcases h_step_49023 with ⟨-, htop⟩ | ⟨n, c, j, h_step_5967, -⟩
  · obtain ⟨U', m, h_step_10222, h_step_46941, -, ⟨c'⟩⟩ := le_of_scheme_lem_46 p x U hxU
    exact ⟨U', h_step_10222, m, c', Or.inl (eq_of_scheme_sheaf_lem_278 H h_step_46941 htop)⟩
  · exact ⟨U, hxU, n, c, Or.inr ⟨j, h_step_5967⟩⟩

theorem AuxNs4589.comap_of_scheme_sheaf_lem_78 {k : Type u} [Field k] [CharZero k]
    {P Y : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (g : Y ⟶ P) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)] {A : P.IdealSheafData} {μ : ℕ}
    {H : P.IdealSheafData} (h : AuxNs4589 k p A μ H) (hμ : 1 ≤ μ)
    (h_step_56079 : ∀ y : Y, y ∈ (H.comap g).support →
      ∃ (V : Y.Opens) (n : ℕ) (c : AuxNs4495 (g ≫ p) V n) (j : Fin n),
        y ∈ V ∧ schemeSheafComapDef_13 (H.comap g) V = c.finsetDef_119 {j}) :
    AuxNs4589 k (g ≫ p) (A.comap g) μ (H.comap g) := by
  intro y
  by_cases hy : y ∈ (H.comap g).support
  · obtain ⟨V, n, c, j, hyV, aux_sym_8532⟩ := h_step_56079 y hy
    have hx : g.base y ∈ H.support := (Scheme.IdealSheafData.comap_of_sheaf_lem_21 ..).mp hy
    obtain ⟨U, hU, hxU, h_step_49023⟩ := h (g.base y)
    have hle : schemeSheafComapDef_13 H U ≤ schemeSheafComapDef_13 (sheafDef_2 k p A μ) U := by
      rcases h_step_49023 with ⟨-, htop⟩ | ⟨n₀, c₀, j₀, h_step_5967, aux_sym_2239⟩
      · exact absurd hx (of_scheme_sheaf_lem_19 H U htop _ hxU)
      · rw [h_step_5967]
        exact aux_sym_2239
    have h_step_7487 : y ∈ (V ⊓ g ⁻¹ᵁ U : Y.Opens) := ⟨hyV, hxU⟩
    obtain ⟨V', h_step_19233, h_step_44112, h_step_19424⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens h_step_7487
    have h_step_29783 : V' ≤ V := le_trans h_step_19424 inf_le_left
    have h_step_38181 : V' ≤ g ⁻¹ᵁ U := le_trans h_step_19424 inf_le_right
    have heq : schemeSheafComapDef_13 (H.comap g) V' = (c.aux_decl_105 h_step_29783).finsetDef_119 {j} :=
      eq_of_sheaf_finset_lem_3 h_step_29783 c (H.comap g) {j} aux_sym_8532
    refine ⟨V', h_step_19233, h_step_44112, Or.inr ⟨n, c.aux_decl_105 h_step_29783, j, heq, ?_⟩⟩
    have hgoal : (c.aux_decl_105 h_step_29783).finsetDef_119 {j} ≤
        schemeSheafComapDef_13 (sheafDef_2 k (g ≫ p) (A.comap g) μ) V' := by
      rw [← heq, comap_eq_of_scheme_sheaf_lem_111 k p g A μ]
      exact comap_le_of_scheme_sheaf_lem_9 g hle V' h_step_38181
    exact hgoal
  · have h_step_39023 : IsOpen (((H.comap g).support : Set ↥Y)ᶜ) :=
      (H.comap g).support.2.isOpen_compl
    obtain ⟨V, h_step_24819, hyV, hVW⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
        (show y ∈ (⟨((H.comap g).support : Set ↥Y)ᶜ, h_step_39023⟩ : Y.Opens) from hy)
    refine ⟨V, h_step_24819, hyV, Or.inl ⟨?_, ?_⟩⟩
    · rw [Set.disjoint_left]
      intro z hz hzV
      have hz2 := hz
      rw [aux_sym_2465 k p g A μ] at hz2
      have hz3 : g.base z ∈ H.support := h.subset_of_sheaf_lem hμ hz2
      have h_step_10556 : z ∈ (H.comap g).support := (Scheme.IdealSheafData.comap_of_sheaf_lem_21 ..).mpr hz3
      exact (hVW hzV) h_step_10556
    · refine (AuxNs6572.iff_of_scheme_sheaf_lem_37 _ _).mpr ?_
      intro z hzV
      exact hVW hzV

theorem AuxNs4589.comap_of_scheme_sheaf_lem_30 {k : Type u} [Field k]
    [CharZero k] {P Y : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p] (g : Y ⟶ P)
    [AlgebraicGeometry.Smooth g] [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    {A : P.IdealSheafData} {μ : ℕ} {H : P.IdealSheafData}
    (aux_sym_2075 : schemeSheafComapDef_9.{u})
    (hH : schemeSheafDef_14 p H)
    (h : AuxNs4589 k p A μ H) (hμ : 1 ≤ μ) :
    AuxNs4589 k (g ≫ p) (A.comap g) μ (H.comap g) := by
  refine AuxNs4589.comap_of_scheme_sheaf_lem_78 g h hμ ?_
  intro y hy
  obtain ⟨V, m, c, j, hyV, heq⟩ :=
    finset_eq_of_scheme_sheaf_lem (g ≫ p) (H.comap g)
      (aux_sym_2075 k P Y p g H hH) y hy
  exact ⟨V, m, c, j, hyV, heq⟩

theorem aux_lem_31122
    (aux_sym_2075 : schemeSheafComapDef_9.{u}) : SchemeSheafNs17.schemeSheafComapDef_26.{u} := by
  intro k hk aux_sym_6142 P p aux_sym_2720 hfp Y g hsg hfg A μ hμ H hH
  exact AuxNs4589.comap_of_scheme_sheaf_lem_30 g aux_sym_2075
    (AuxNs4589.of_scheme_sheaf_lem_100 hH) hH hμ

end AuxNs6572

end
