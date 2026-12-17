import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafMvpoly3
import Reductions.Scheme.SchemeSheafMvpoly5
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeMvpolyPoly2
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeMvpolyPolyLt
import Reductions.Scheme.SchemeSheafFinset6
import Reductions.Scheme.SchemeSheafFinset7
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AuxNs6572

namespace SchemeSheafNs15

theorem lt_of_scheme_lem_8 (X : Scheme.{u}) (x : ↥X) (n : ℕ)
    (hn : (n : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x))
    (hfin : topologicalKrullDim ↥X ≠ ⊤) : n < schemeDef_59 X := by
  have hn' : ((n : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x) := hn
  have hle : ((n : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim ↥X :=
    le_trans hn' (le_of_scheme_lem_34 X x)
  rw [eq_of_scheme_lem_418]
  by_cases hb : topologicalKrullDim ↥X = ⊥
  · rw [hb] at hle
    exact absurd (le_bot_iff.mp hle) WithBot.coe_ne_bot
  · obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp hb
    rw [← he] at hle hfin ⊢
    have aux_sym_7719 : e ≠ ⊤ := by
      intro hcon
      apply hfin
      rw [hcon]
      simp
    lift e to ℕ using aux_sym_7719 with m
    rw [aux_eq_lem_8081]
    have hmm : ((m : ℕ∞)).toNat = m := by simp
    rw [hmm]
    have hnm : n ≤ m := by exact_mod_cast hle
    omega

theorem finset_card_lt_lem : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
      C ∈ aux_decl_433 T.boundary J → J.card < schemeDef_59 T.scheme := by
  classical
  intro T hT J C hC
  have hC' : IsIrreducible C ∧ C ⊆ (↑(sheafFinsetListDef T.boundary J).support : Set ↥T.scheme) ∧
      ∀ C' : Set ↥T.scheme, IsIrreducible C' → C ⊆ C' →
        C' ⊆ (↑(sheafFinsetListDef T.boundary J).support : Set ↥T.scheme) → C' = C :=
    (iff_of_scheme_sheaf_lem_5 T.boundary J C).mp hC
  obtain ⟨hirr, hsub, -⟩ := hC'
  obtain ⟨x, hxC⟩ := hirr.nonempty
  have h_step_24302 : x ∈ (sheafFinsetListDef T.boundary J).support := hsub hxC
  have hxj : ∀ j ∈ J, x ∈ (T.boundary.get j).support := by
    intro j hj
    rw [iff_of_sheaf_lem_13]
    intro htop
    rw [iff_of_sheaf_lem_13] at h_step_24302
    have hle : T.boundary.get j ≤ sheafFinsetListDef T.boundary J := by
      rw [i_sup_eq_of_sheaf_finset_lem]
      exact le_iSup₂ (f := fun (i : Fin T.boundary.length) (_ : i ∈ J) => T.boundary.get i) j hj
    have h1 := le_of_sheaf_lem_7 hle x
    rw [htop] at h1
    exact h_step_24302 (top_le_iff.mp h1)
  obtain ⟨-, h_step_52795⟩ := (iff_of_scheme_sheaf_lem_39 T.aux_sym_535 T.boundary).mp hT.aux_sym_2968
  obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ := (h_step_52795 x).aux_lem_7012
  obtain ⟨V, h_step_12375, hxV, hVU⟩ :=
    Opens.isBasis_iff_nbhd.mp T.scheme.isBasis_affineOpens hxU
  have hV : IsAffineOpen V := h_step_12375
  have hex : ∀ j : Fin T.boundary.length, j ∈ J → ∃ t : Fin m, a (j : ℕ) = some t := by
    intro j hj
    have aux_sym_8036 : a (j : ℕ) ≠ none := by
      intro hj'
      have htop := hnone (j : ℕ) j.isLt hj'
      have hx' := hxj j hj
      rw [List.get_eq_getElem] at hx'
      exact Scheme.IdealSheafData.of_sheaf_comap_lem_4 _ htop hxU hx'
    exact Option.ne_none_iff_exists'.mp aux_sym_8036
  choose F h_step_35651 using hex
  have h_step_38793 : Function.Injective
      (fun p : {j : Fin T.boundary.length // j ∈ J} => F p.1 p.2) := by
    intro p q h
    have h1 : a (q.1 : ℕ) = some (F p.1 p.2) := by
      rw [h_step_35651 q.1 q.2]
      exact congrArg Option.some h.symm
    have h2 := hinj (p.1 : ℕ) p.1.isLt (q.1 : ℕ) q.1.isLt (F p.1 p.2) (h_step_35651 p.1 p.2) h1
    exact Subtype.ext (Fin.val_injective h2)
  have hcard : (J.attach.image
      (fun p : {j : Fin T.boundary.length // j ∈ J} => F p.1 p.2)).card = J.card := by
    rw [Finset.card_image_of_injective _ h_step_38793, Finset.card_attach]
  have hmem : ∀ t ∈ J.attach.image
      (fun p : {j : Fin T.boundary.length // j ∈ J} => F p.1 p.2),
      (c.aux_decl_105 hVU).aux_sym_271 t ∈ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal := by
    intro t ht
    obtain ⟨p, -, aux_sym_2202⟩ := Finset.mem_image.mp ht
    have hat : a (p.1 : ℕ) = some t := by
      rw [h_step_35651 p.1 p.2]
      exact congrArg Option.some aux_sym_2202
    have hU' := hsome (p.1 : ℕ) p.1.isLt t hat
    have hV' := eq_of_sheaf_finset_lem_3 hVU c _ {t} hU'
    have hx' := hxj p.1 p.2
    rw [List.get_eq_getElem] at hx'
    exact mem_of_sheaf_lem_10 hV
      (c.aux_decl_105 hVU) t _ hV' x hxV hx'
  have h_step_22545 := card_le_of_finset_lem_52 hV (c.aux_decl_105 hVU) x hxV
    (J.attach.image (fun p : {j : Fin T.boundary.length // j ∈ J} => F p.1 p.2)) hmem
  have hfin : topologicalKrullDim ↥T.scheme ≠ ⊤ := ne_of_lt hT.aux_lt_lem_893
  have hlt := lt_of_scheme_lem_8 T.scheme x _ h_step_22545 hfin
  rwa [hcard] at hlt

theorem card_lt_of_finset_lem_2 (T : AuxNs6492.{u}) (hT : T.AuxNs91)
    (J : Finset (Fin T.boundary.length)) (aux_sym_5952 : (aux_decl_433 T.boundary J).Nonempty) :
    J.card < schemeDef_59 T.scheme := by
  obtain ⟨C, hC⟩ := aux_sym_5952
  exact finset_card_lt_lem T hT J C hC

end SchemeSheafNs15

end AuxNs6572
