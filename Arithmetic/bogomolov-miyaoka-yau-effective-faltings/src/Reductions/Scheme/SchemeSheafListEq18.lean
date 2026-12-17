import Mathlib
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafIdeal11
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeSheafCompact
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList2
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafList12
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace aux_sym_694

theorem aux_sym_7108
    (T : AuxNs6492.{u}) (hV : T.AuxNs91) (j : ℕ) (hj : j < T.boundary.length)
    (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData)
    (hm : T.mult = 1)
    (aux_sym_8976 : (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535) J
        (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          (T.boundary.eraseIdx j))).AuxNs91)
    (h_step_27571 : T.ideal = schemeSheafDef_75 (T.boundary.get ⟨j, hj⟩).subschemeι J) :
    aux_sym_694.schemeSheafDef_33 T j hj = ⊤ := by
  by_cases h : IsOpen (auxDef_4421 T j hj)
  · have hnz : AuxNs2963 J := aux_sym_8976.fld_1223
    have hcomap : T.ideal.comap (T.boundary.get ⟨j, hj⟩).subschemeι = J := by
      rw [h_step_27571]
      exact comap_eq_of_scheme_sheaf_lem_158 _ J
    have hsub : ∀ y : ↥(T.boundary.get ⟨j, hj⟩).subscheme,
        (T.boundary.get ⟨j, hj⟩).subschemeι y ∈ (T.ideal.support : Set ↥T.scheme) →
        y ∈ (J.support : Set ↥(T.boundary.get ⟨j, hj⟩).subscheme) := by
      intro y hy
      have h1 := (iff_of_sheaf_lem_11 T.ideal
        ((T.boundary.get ⟨j, hj⟩).subschemeι y)).mpr hy
      have h2 := comap_le_of_scheme_sheaf_lem_20 (T.boundary.get ⟨j, hj⟩).subschemeι T.ideal y
      rw [hcomap] at h2
      exact (iff_of_sheaf_lem_11 J y).mp (le_trans h1 h2)
    have hempty : auxDef_4421 T j hj = ∅ := by
      ext x
      refine ⟨fun hx => ?_, fun hx => ((Set.mem_empty_iff_false x).mp hx).elim⟩
      exfalso
      obtain ⟨C, h_step_8964, hxC, h_step_20122⟩ :=
        exists_preirreducible ({x} : Set ↥(T.boundary.get ⟨j, hj⟩).subscheme)
          isIrreducible_singleton.2
      have h_step_16718 : x ∈ C := hxC rfl
      have hC : C ∈ irreducibleComponents ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
        ⟨⟨⟨x, h_step_16718⟩, h_step_8964⟩, fun u hu h_step_44638 => le_of_eq (h_step_20122 u hu.2 h_step_44638)⟩
      refine hnz C hC ?_
      intro y h_step_32025
      have hyc : y ∈ connectedComponent x :=
        h_step_8964.isPreconnected.subset_connectedComponent h_step_16718 h_step_32025
      have h1 := hx hyc
      rw [hm] at h1
      have h_step_48525 : (T.boundary.get ⟨j, hj⟩).subschemeι y ∈ aux_sym_2398 T.ideal 1 := h1
      exact hsub y ((iff_of_sheaf_lem_5 T.ideal _).mp h_step_48525)
    rw [aux_lem_10212 T j hj h,
      AlgebraicGeometry.Scheme.IdealSheafData.iff_of_scheme_sheaf_lem_10,
      eq_of_scheme_sheaf_lem_392 (T.boundary.get ⟨j, hj⟩) ⟨auxDef_4421 T j hj, h⟩
        (aux_lem_16102 T hV j hj), Set.image_eq_empty]
    exact hempty
  · exact aux_eq_lem_11324 T j hj h

end aux_sym_694

end AuxNs6572

end
