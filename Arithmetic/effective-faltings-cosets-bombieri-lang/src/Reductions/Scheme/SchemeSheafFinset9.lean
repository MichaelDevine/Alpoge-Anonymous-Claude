import Mathlib
import Reductions.Scheme.SchemeMvpolyPoly
import Reductions.Scheme.SchemeSheafMvpoly5
import Reductions.Scheme.SchemeSheafIdeal11
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafFinset6
import Reductions.Scheme.SchemeSheafIdealEq15
import Reductions.Scheme.SchemeSheafFinsetIff2
import Reductions.Scheme.SchemeSheafFinset7
import Reductions.Scheme.SchemeSheafFinset3
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace SchemeSheafNs23

theorem i_union_of_finset_lem_3 (T : AuxNs6492.{u}) (hT : T.AuxNs91)
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (h𝒞 : 𝒞 ⊆ aux_decl_433 T.boundary J) :
    IsClosed (⋃₀ 𝒞) := by
  classical
  have hfin : 𝒞.Finite := Set.Finite.subset (aux_sym_3284 T hT J) h𝒞
  rw [Set.sUnion_eq_biUnion]
  exact hfin.isClosed_biUnion
    (fun C hC => of_scheme_sheaf_lem_315 T.boundary J C (h𝒞 hC))

theorem of_finset_i_union_lem (T : AuxNs6492.{u}) (hT : T.AuxNs91)
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (h𝒞 : 𝒞 ⊆ aux_decl_433 T.boundary J)
    (aux_sym_9255 : IsOpen (⇑(sheafFinsetListDef T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    IsClosed ((schemeSheafFinsetDef_2 T.boundary J 𝒞 aux_sym_9255 : Set ↥(sheafFinsetListDef T.boundary J).subscheme)) := by
  have hK : IsClosed (⋃₀ 𝒞) := i_union_of_finset_lem_3 T hT J 𝒞 h𝒞
  have h1 : IsOpen ((⇑(sheafFinsetListDef T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)ᶜ) := by
    rw [← Set.preimage_compl]
    exact ((sheafFinsetListDef T.boundary J).subschemeι ⁻¹ᵁ ⟨(⋃₀ 𝒞)ᶜ, hK.isOpen_compl⟩).isOpen
  exact isOpen_compl_iff.mp h1

theorem eq_of_finset_i_union_lem_2 (T : AuxNs6492.{u})
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (aux_sym_9255 : IsOpen (⇑(sheafFinsetListDef T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    schemeSheafFinsetDef_4 T.boundary J 𝒞 aux_sym_9255
      = schemeSheafDef_45 (sheafFinsetListDef T.boundary J) (schemeSheafFinsetDef_2 T.boundary J 𝒞 aux_sym_9255) := by
  rw [scheme_of_sheaf_finset_lem_2, scheme_eq_of_sheaf_lem_7]

theorem aux_sym_4760 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (J : Finset (Fin T.boundary.length)),
      ∀ 𝒞 ⊆ aux_decl_433 T.boundary J,
        ∀ (aux_sym_9255 : IsOpen (⇑(sheafFinsetListDef T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
          AlgebraicGeometry.Smooth
            ((schemeSheafFinsetDef_4 T.boundary J 𝒞 aux_sym_9255).subschemeι ≫ T.aux_sym_535) := by
  intro T hT J 𝒞 h𝒞 aux_sym_9255
  have aux_sym_4595 : AlgebraicGeometry.Smooth ((sheafFinsetListDef T.boundary J).subschemeι ≫ T.aux_sym_535) :=
    SchemeSheafNs8.aux_sym_10052 T hT J
  rw [eq_of_finset_i_union_lem_2 T J 𝒞 aux_sym_9255]
  exact of_scheme_sheaf_lem_208 (sheafFinsetListDef T.boundary J)
    (schemeSheafFinsetDef_2 T.boundary J 𝒞 aux_sym_9255)
    (of_finset_i_union_lem T hT J 𝒞 h𝒞 aux_sym_9255) T.aux_sym_535

theorem aux_sym_2162 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (J : Finset (Fin T.boundary.length)),
      ∀ 𝒞 ⊆ aux_decl_433 T.boundary J,
        ∀ (aux_sym_9255 : IsOpen (⇑(sheafFinsetListDef T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
          AuxNs3933 T.aux_sym_535 (schemeSheafFinsetDef_4 T.boundary J 𝒞 aux_sym_9255) T.boundary := by
  classical
  intro T hT J 𝒞 h𝒞 aux_sym_9255
  refine of_scheme_sheaf_lem_299 ?_
  intro x hx
  have h_step_5634 : IsClosed
      ((schemeSheafFinsetDef_2 T.boundary J 𝒞 aux_sym_9255 : Set ↥(sheafFinsetListDef T.boundary J).subscheme)) :=
    of_finset_i_union_lem T hT J 𝒞 h𝒞 aux_sym_9255
  have hce : schemeSheafFinsetDef_4 T.boundary J 𝒞 aux_sym_9255
      = schemeSheafDef_45 (sheafFinsetListDef T.boundary J) (schemeSheafFinsetDef_2 T.boundary J 𝒞 aux_sym_9255) :=
    eq_of_finset_i_union_lem_2 T J 𝒞 aux_sym_9255
  have h_step_15673 : x ∈ ⇑(sheafFinsetListDef T.boundary J).subschemeι.base ''
      ((schemeSheafFinsetDef_2 T.boundary J 𝒞 aux_sym_9255 : Set ↥(sheafFinsetListDef T.boundary J).subscheme)) := by
    rw [← eq_of_scheme_sheaf_lem_392 (sheafFinsetListDef T.boundary J)
      (schemeSheafFinsetDef_2 T.boundary J 𝒞 aux_sym_9255) h_step_5634, ← hce]
    exact hx
  obtain ⟨U₁, h_step_13484, hU₁⟩ := le_of_scheme_sheaf_lem_15 (sheafFinsetListDef T.boundary J)
    (schemeSheafFinsetDef_2 T.boundary J 𝒞 aux_sym_9255) x h_step_15673
  obtain ⟨U₀, h_step_34338, m, c₀, a, aux_sym_4153, aux_sym_2090, aux_sym_8664⟩ :=
    (((iff_of_scheme_sheaf_lem_39 T.aux_sym_535 T.boundary).mp hT.aux_sym_2968).2 x).aux_lem_7012
  have hxV : x ∈ U₀ ⊓ U₁ := ⟨h_step_34338, h_step_13484⟩
  have h_step_24302 : x ∈ ((sheafFinsetListDef T.boundary J).support : Set ↥T.scheme) := by
    have hxs : x ∈ ⋃₀ 𝒞 := by
      rw [← i_union_eq_of_finset_lem_4 T hT J 𝒞 h𝒞 aux_sym_9255]
      exact hx
    obtain ⟨C, hC, hxC⟩ := hxs
    exact (h𝒞 hC).2.1 hxC
  have hbs : schemeSheafComapDef_13 (sheafFinsetListDef T.boundary J) (U₀ ⊓ U₁)
      = ⨆ j ∈ J, schemeSheafComapDef_13 (T.boundary.get j) (U₀ ⊓ U₁) :=
    SchemeSheafNs8.i_sup_eq_of_scheme_sheaf_lem (U₀ ⊓ U₁) (fun j => T.boundary.get j) J
  have h4 : schemeSheafComapDef_13 (schemeSheafFinsetDef_4 T.boundary J 𝒞 aux_sym_9255) (U₀ ⊓ U₁)
      = schemeSheafComapDef_13 (sheafFinsetListDef T.boundary J) (U₀ ⊓ U₁) := by
    rw [hce]
    exact eq_of_scheme_sheaf_lem_4 (sheafFinsetListDef T.boundary J)
      (schemeSheafFinsetDef_2 T.boundary J 𝒞 aux_sym_9255) h_step_5634 (U₀ ⊓ U₁)
      (le_trans (Scheme.Hom.preimage_mono _ inf_le_right) hU₁)
  have h_step_26436 : ∀ j ∈ J, ∃ t : Fin m, a (j : ℕ) = some t := by
    intro j hj
    by_cases hn : a (j : ℕ) = none
    · exfalso
      have htop : schemeSheafComapDef_13 (T.boundary.get j) (U₀ ⊓ U₁) = ⊤ :=
        eq_of_scheme_sheaf_lem_278 (T.boundary.get j) inf_le_left
          (aux_sym_2090 (j : ℕ) j.isLt hn)
      have hle : schemeSheafComapDef_13 (T.boundary.get j) (U₀ ⊓ U₁)
          ≤ ⨆ i ∈ J, schemeSheafComapDef_13 (T.boundary.get i) (U₀ ⊓ U₁) :=
        le_iSup₂ (f := fun (i : Fin T.boundary.length) (_ : i ∈ J) =>
          schemeSheafComapDef_13 (T.boundary.get i) (U₀ ⊓ U₁)) j hj
      rw [htop] at hle
      have h_step_32622 : schemeSheafComapDef_13 (sheafFinsetListDef T.boundary J) (U₀ ⊓ U₁) = ⊤ :=
        hbs.trans (top_le_iff.mp hle)
      exact Scheme.IdealSheafData.of_sheaf_comap_lem_4 (sheafFinsetListDef T.boundary J)
        h_step_32622 hxV h_step_24302
    · exact Option.ne_none_iff_exists'.mp hn
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin m), ∀ t : Fin m, t ∈ S ↔ ∃ j ∈ J, a (j : ℕ) = some t :=
    ⟨Finset.univ.filter (fun t => ∃ j ∈ J, a (j : ℕ) = some t), by intro t; simp⟩
  have key : ∀ j ∈ J, ∃ t : Fin m, t ∈ S ∧
      schemeSheafComapDef_13 (T.boundary.get j) (U₀ ⊓ U₁)
        = (c₀.aux_decl_105 (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).finsetDef_119 {t} := by
    intro j hj
    obtain ⟨t, hat⟩ := h_step_26436 j hj
    exact ⟨t, (hS t).mpr ⟨j, hj, hat⟩,
      eq_of_sheaf_finset_lem_3 inf_le_left c₀ (T.boundary.get j) {t}
        (aux_sym_8664 (j : ℕ) j.isLt t hat)⟩
  have aux_sym_4295 : ∀ t ∈ S, ∃ j ∈ J,
      (c₀.aux_decl_105 (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).finsetDef_119 {t}
        = schemeSheafComapDef_13 (T.boundary.get j) (U₀ ⊓ U₁) := by
    intro t ht
    obtain ⟨j, hj, hat⟩ := (hS t).mp ht
    exact ⟨j, hj, (eq_of_sheaf_finset_lem_3 inf_le_left c₀ (T.boundary.get j) {t}
      (aux_sym_8664 (j : ℕ) j.isLt t hat)).symm⟩
  refine ⟨U₀ ⊓ U₁, hxV, m, c₀.aux_decl_105 (inf_le_left : U₀ ⊓ U₁ ≤ U₀), a, S, aux_sym_4153, ?_, ?_, ?_⟩
  · intro i hi aux_sym_7472
    exact eq_of_scheme_sheaf_lem_278 _ inf_le_left (aux_sym_2090 i hi aux_sym_7472)
  · intro i hi t aux_sym_6565
    exact eq_of_sheaf_finset_lem_3 inf_le_left c₀ _ {t} (aux_sym_8664 i hi t aux_sym_6565)
  · rw [h4, hbs, SchemeSheafNs8.i_sup_eq_of_scheme_finset_lem T.aux_sym_535 (U₀ ⊓ U₁) m
      (c₀.aux_decl_105 (inf_le_left : U₀ ⊓ U₁ ≤ U₀)) S]
    refine le_antisymm (iSup₂_le ?_) (iSup₂_le ?_)
    · intro j hj
      obtain ⟨t, htS, heq⟩ := key j hj
      rw [heq]
      exact le_iSup₂ (f := fun (t : Fin m) (_ : t ∈ S) =>
        (c₀.aux_decl_105 (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).finsetDef_119 {t}) t htS
    · intro t ht
      obtain ⟨j, hj, heq⟩ := aux_sym_4295 t ht
      rw [heq]
      exact le_iSup₂ (f := fun (j : Fin T.boundary.length) (_ : j ∈ J) =>
        schemeSheafComapDef_13 (T.boundary.get j) (U₀ ⊓ U₁)) j hj

end SchemeSheafNs23

end AuxNs6572

end
