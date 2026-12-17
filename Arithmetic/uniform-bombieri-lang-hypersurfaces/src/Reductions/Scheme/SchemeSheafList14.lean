import Mathlib
import Reductions.Scheme.SchemeSheafList28
import Reductions.Scheme.SchemeSheafSubmoduleEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafDerivationSubset
import Reductions.Scheme.SchemeSheafIdealIff3
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

private theorem of_scheme_lem_396 (k : Type u) [Field k]
    {Y : Scheme.{u}} (q : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q] :
    IsLocallyNoetherian Y :=
  AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian q

theorem le_of_scheme_sheaf_lem_6 (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (d : AuxStruct155 X)
    (hd : d.AuxNs5738 p I m E) (hI : ∀ x : ↥X, aux_sym_9990 I x ≤ (m : ℕ∞))
    (t : ℕ) (ht : t ≤ d.length) :
    AlgebraicGeometry.Smooth (d.proj t ≫ p) ∧
      ∀ x : ↥(d.obj t), aux_sym_9990 (d.schemeSheafComapDef_4 I m t) x ≤ (m : ℕ∞) := by
  revert ht
  induction t with
  | zero =>
      intro _
      refine ⟨?_, ?_⟩
      · rw [AuxStruct155.aux_eq_lem_45]
        infer_instance
      · intro x
        rw [AuxStruct155.comap_eq_of_scheme_sheaf_lem_220, comap_eq_of_scheme_sheaf_lem_133]
        exact hI _
  | succ s ih =>
      intro hs
      have hs' : s < d.length := hs
      obtain ⟨h_step_14569, h_step_14862⟩ := ih (le_of_lt hs')
      have : AlgebraicGeometry.Smooth (d.proj s ≫ p) := h_step_14569
      have hπ : AuxNs5124 (d.map s) (d.center s) := d.fld_1324 s hs'
      have h_step_52795 : AuxNs3933 (d.proj s ≫ p) (d.center s) (d.aux_sym_5934 E s) := hd.aux_sym_2162 s hs'
      have h_step_45552 : AlgebraicGeometry.Smooth (d.proj (s + 1) ≫ p) := by
        rw [AuxStruct155.aux_sym_4439, Category.assoc]
        exact aux_lem_11688 h_step_52795 hπ
      refine ⟨h_step_45552, ?_⟩
      have : AlgebraicGeometry.Smooth (d.proj (s + 1) ≫ p) := h_step_45552
      have : IsLocallyNoetherian (d.obj (s + 1)) :=
        of_scheme_lem_396 k (d.proj (s + 1) ≫ p)
      have h_step_29674 : d.schemeSheafComapDef_4 I m s ≤ (d.center s) ^ m :=
        le_of_scheme_sheaf_lem_56 (d.proj s ≫ p) (d.center s) (d.schemeSheafComapDef_4 I m s) (d.aux_sym_5934 E s)
          h_step_52795 m (hd.fld_1330 s hs')
      have h_step_12015 : d.schemeSheafComapDef_4 I m (s + 1)
          = sheafComapDef_6 (d.map s) (d.center s) (d.schemeSheafComapDef_4 I m s) m hπ h_step_29674 :=
        eq_of_sheaf_comap_lem (d.map s) (d.center s) (d.schemeSheafComapDef_4 I m s) m hπ h_step_29674
          (d.schemeSheafComapDef_4 I m (s + 1)) (d.comap_of_scheme_sheaf_lem_29 I m s (hd.aux_sym_1817 s hs'))
      intro x
      rw [h_step_12015]
      exact le_of_scheme_sheaf_lem_48 k (d.proj s ≫ p) (d.map s) (d.center s)
        (d.aux_sym_5934 E s) h_step_52795 hπ (d.schemeSheafComapDef_4 I m s) m h_step_29674 h_step_14862 x

theorem le_of_scheme_sheaf_lem_14 (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (d : AuxStruct155 X)
    (hd : d.AuxNs5738 p I m E) (hI : ∀ x : ↥X, aux_sym_9990 I x ≤ (m : ℕ∞))
    (t : ℕ) (ht : t ≤ d.length) (x : ↥(d.obj t)) :
    aux_sym_9990 (d.schemeSheafComapDef_4 I m t) x ≤ (m : ℕ∞) :=
  (le_of_scheme_sheaf_lem_6 k p I m E d hd hI t ht).2 x

end AuxNs6572
