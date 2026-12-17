import Mathlib
import Reductions.Scheme.SchemeSheafComapEq3
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafFinsetDefs2
import Reductions.Scheme.SchemeSheafMvpolyEq4
import Reductions.Scheme.SchemeSheafMvpoly5
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeMvpolyRingHom3
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {Z : X.IdealSheafData}
  {E : List X.IdealSheafData}

theorem aux_lem_11311 (aux_sym_5944 : AuxNs3933 p Z E) (hπ : AuxNs5124 π Z) :
    AuxNs3933 (π ≫ p) (schemeSheafComapDef_21 π Z) [] := by
  rw [finset_option_iff_of_scheme_lem_2]
  intro x hx
  rw [comap_eq_of_scheme_sheaf_lem_77] at hx
  have hy : π.base x ∈ Z.support := by
    simp only [Scheme.IdealSheafData.support_comap] at hx
    exact hx
  obtain ⟨U, hyU, m, c, a, S, -, -, -, hZU⟩ := aux_sym_5944.aux_lem_7012 hy
  have hxU : x ∈ (TopologicalSpace.Opens.map π.base).obj U := hyU
  obtain ⟨s, hs, hxs⟩ := mem_of_scheme_sheaf_lem_11 π c S hπ hZU x hxU
  refine ⟨(schemeSheafFinsetDef_5 π c S hπ hZU s hs).domain, hxs, m,
    (schemeSheafFinsetDef_5 π c S hπ hZU s hs).aux_sym_7565, fun _ => none, {s}, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro i hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro i hi
    exact absurd hi (Nat.not_lt_zero i)
  · exact AuxNs2135.eq_of_sheaf_lem_3
      (schemeSheafFinsetDef_5 π c S hπ hZU s hs) Z hs hZU

theorem aux_lem_12866 (aux_sym_5944 : AuxNs3933 p Z E) (hπ : AuxNs5124 π Z) :
    schemeSheafDef_14 (π ≫ p) (schemeSheafComapDef_21 π Z) := by
  have hsmooth : Smooth ((schemeSheafComapDef_21 π Z).subschemeι ≫ (π ≫ p)) :=
    of_sheaf_list_lem_17 (schemeSheafComapDef_21 π Z) []
      (aux_lem_11311 aux_sym_5944 hπ)
  have h_step_47782 : AuxNs5008 (schemeSheafComapDef_21 π Z) := by
    rw [comap_eq_of_scheme_sheaf_lem_77]
    exact hπ.1
  exact (iff_of_scheme_sheaf_lem_36 (π ≫ p) (schemeSheafComapDef_21 π Z)).mpr ⟨h_step_47782, hsmooth⟩

private theorem of_scheme_lem_348 {Y : Scheme.{u}} {K : Type u}
    [Field K] {q : Y ⟶ Spec (CommRingCat.of K)} {V : Y.Opens} {n : ℕ} (c : AuxNs4495 q V n) :
    Smooth (V.ι ≫ q) := by
  have := c.fld_2378
  have aux_sym_4595 : Smooth c.map := inferInstance
  have hsa : Smooth (schemeDef_107 K n) := aux_lem_22091 K n
  rw [← c.fld_2632]
  infer_instance

theorem aux_lem_11688 [Smooth p] (aux_sym_5944 : AuxNs3933 p Z E) (hπ : AuxNs5124 π Z) :
    Smooth (π ≫ p) := by
  have key : ∀ x : ↥X₁, ∃ V : X₁.Opens, x ∈ V ∧ Smooth (V.ι ≫ (π ≫ p)) := by
    intro x
    by_cases hxs : π.base x ∈ Z.support
    · obtain ⟨U, hyU, m, c, a, S, -, -, -, hZU⟩ := aux_sym_5944.aux_lem_7012 hxs
      have hxU : x ∈ (TopologicalSpace.Opens.map π.base).obj U := hyU
      obtain ⟨s, hs, hxB⟩ := mem_of_scheme_sheaf_lem_11 π c S hπ hZU x hxU
      exact ⟨(schemeSheafFinsetDef_5 π c S hπ hZU s hs).domain, hxB,
        of_scheme_lem_348 (schemeSheafFinsetDef_5 π c S hπ hZU s hs).aux_sym_7565⟩
    · refine ⟨π ⁻¹ᵁ Z.support.compl, hxs, ?_⟩
      have : IsIso (AlgebraicGeometry.morphismRestrict π Z.support.compl) :=
        aux_lem_20851 X X₁ π Z hπ
      have h1 : (π ⁻¹ᵁ Z.support.compl).ι ≫ (π ≫ p) =
          AlgebraicGeometry.morphismRestrict π Z.support.compl ≫
            (Scheme.Opens.ι Z.support.compl ≫ p) := by
        rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc]
      rw [h1]
      infer_instance
  choose U hU aux_sym_4595 using key
  have h_step_16406 : iSup U = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hU x⟩
  exact of_scheme_i_sup_lem_2 (π ≫ p) U h_step_16406 aux_sym_4595

theorem of_sheaf_list_lem_24
    (aux_sym_5944 : AuxNs3933 p Z ([] : List X.IdealSheafData)) (hπ : AuxNs5124 π Z) :
    schemeSheafDef_14 (π ≫ p) (schemeSheafComapDef_21 π Z) :=
  aux_lem_12866 aux_sym_5944 hπ

theorem of_sheaf_list_lem_51 [Smooth p]
    (aux_sym_5944 : AuxNs3933 p Z ([] : List X.IdealSheafData)) (hπ : AuxNs5124 π Z) :
    Smooth (π ≫ p) :=
  aux_lem_11688 aux_sym_5944 hπ

end AuxNs6572
