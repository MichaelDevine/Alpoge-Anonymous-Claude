import Mathlib
import Reductions.Scheme.SchemeMod
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafList50
import Reductions.Scheme.SchemeMod11
import Reductions.Scheme.SchemeSheafList16
import Reductions.Scheme.SchemeDefs3
import Reductions.Scheme.SchemeSheafListDefs5
import Reductions.Scheme.SchemeSheafListDefs7
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

theorem aux_eq_lem_10172 (k K : Type u) [Field k] [Field K] [Algebra k K]
    (n : Type u) :
    ∃ e : aux_sym_125 (schemeDef_189 k n) K ≅ schemeDef_223 K n,
      e.hom ≫ schemeDef_189 K n = schemeDef_229 (schemeDef_189 k n) K := by
  have h1 : IsPullback (schemeDef_148 (schemeDef_189 k n) K)
      (schemeDef_229 (schemeDef_189 k n) K) (schemeDef_189 k n)
      (schemeAlgHomDef_5 k K) := IsPullback.of_hasPullback _ _
  have h2 : IsPullback (AlgebraicGeometry.AffineSpace.map n (schemeAlgHomDef_5 k K))
      (schemeDef_189 K n) (schemeDef_189 k n) (schemeAlgHomDef_5 k K) :=
    AlgebraicGeometry.AffineSpace.isPullback_map (n := n) (schemeAlgHomDef_5 k K)
  exact ⟨h1.isoIsPullback _ _ h2, h1.isoIsPullback_hom_snd _ _ h2⟩

def auxDef_8064 (k K : Type u) [Field k] [Field K] [Algebra k K] (n : Type u) :
    aux_sym_125 (schemeDef_189 k n) K ≅ schemeDef_223 K n :=
  (aux_eq_lem_10172 k K n).choose

@[simp]
theorem aux_lem_16845 (k K : Type u) [Field k] [Field K] [Algebra k K]
    (n : Type u) :
    (auxDef_8064 k K n).hom ≫ schemeDef_189 K n =
      schemeDef_229 (schemeDef_189 k n) K :=
  (aux_eq_lem_10172 k K n).choose_spec

theorem of_scheme_lem_330 (k K : Type u) [Field k] [Field K]
    [Algebra k K] (n : Type u) {Z : Scheme.{u}} (g : Spec (CommRingCat.of K) ⟶ Z) :
    (auxDef_8064 k K n).hom ≫ schemeDef_189 K n ≫ g =
      schemeDef_229 (schemeDef_189 k n) K ≫ g := by
  rw [← Category.assoc, aux_lem_16845]

private theorem of_scheme_lem_174
    (h_step_13798 : schemeDef_284.{u}) (h_step_52795 : sheafListDef_8.{u})
    (aux_sym_4595 : auxDef_9415.{u}) (k K : Type u) [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    (aux_sym_5181 : AuxNs2963
      (Scheme.Hom.ker ((schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_6768 K)))
    (h_step_53589 : AuxNs918
      (schemeDef_229 (schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_sym_4708 K) []) :
    ((schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).sheafListDef_12 K aux_sym_5181 h_step_53589).aux_sym_2645 =
      aux_sym_125 (schemeDef_189 k (ULift.{u, 0} (Fin (h_step_13798 k Y aux_sym_9633).choose))) K :=
  rfl

def schemeDef_147
    (h_step_13798 : schemeDef_284.{u}) (h_step_52795 : sheafListDef_8.{u})
    (aux_sym_4595 : auxDef_9415.{u}) (k K : Type u) [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    (aux_sym_5181 : AuxNs2963
      (Scheme.Hom.ker ((schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_6768 K)))
    (h_step_53589 : AuxNs918
      (schemeDef_229 (schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_sym_4708 K) []) :
    ((schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).sheafListDef_12 K aux_sym_5181 h_step_53589).aux_sym_2645 ≅
      schemeDef_223 K (ULift.{u, 0} (Fin (h_step_13798 k Y aux_sym_9633).choose)) :=
  eqToIso (of_scheme_lem_174 h_step_13798 h_step_52795 aux_sym_4595 k K Y aux_sym_9633 aux_sym_5181 h_step_53589) ≪≫
    auxDef_8064 k K (ULift.{u, 0} (Fin (h_step_13798 k Y aux_sym_9633).choose))

private theorem of_scheme_lem_377
    (h_step_13798 : schemeDef_284.{u}) (h_step_52795 : sheafListDef_8.{u})
    (aux_sym_4595 : auxDef_9415.{u}) (k K : Type u) [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    (aux_sym_5181 : AuxNs2963
      (Scheme.Hom.ker ((schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_6768 K)))
    (h_step_53589 : AuxNs918
      (schemeDef_229 (schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_sym_4708 K) []) :
    (schemeDef_147 h_step_13798 h_step_52795 aux_sym_4595 k K Y aux_sym_9633 aux_sym_5181 h_step_53589).hom ≫
        schemeDef_189 K (ULift.{u, 0} (Fin (h_step_13798 k Y aux_sym_9633).choose)) =
      ((schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).sheafListDef_12 K aux_sym_5181 h_step_53589).aux_sym_4708 := by
  have h2 : (auxDef_8064 k K (ULift.{u, 0} (Fin (h_step_13798 k Y aux_sym_9633).choose))).hom ≫
      schemeDef_189 K (ULift.{u, 0} (Fin (h_step_13798 k Y aux_sym_9633).choose)) =
      ((schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).sheafListDef_12 K aux_sym_5181 h_step_53589).aux_sym_4708 :=
    aux_lem_16845 k K _
  have h3 : (𝟙 (aux_sym_125 (schemeDef_189 k (ULift.{u, 0} (Fin (h_step_13798 k Y aux_sym_9633).choose))) K) ≫
        (auxDef_8064 k K (ULift.{u, 0} (Fin (h_step_13798 k Y aux_sym_9633).choose))).hom) ≫
      schemeDef_189 K (ULift.{u, 0} (Fin (h_step_13798 k Y aux_sym_9633).choose)) =
      ((schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).sheafListDef_12 K aux_sym_5181 h_step_53589).aux_sym_4708 := by
    rw [Category.id_comp]
    exact h2
  exact h3

def schemeDef_11
    (h_step_13798 : schemeDef_284.{u}) (h_step_52795 : sheafListDef_8.{u})
    (aux_sym_4595 : auxDef_9415.{u}) (k K : Type u) [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    (aux_sym_5181 : AuxNs2963
      (Scheme.Hom.ker ((schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_6768 K)))
    (h_step_53589 : AuxNs918
      (schemeDef_229 (schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_sym_4708 K) []) :
    AuxNs3935
      ((schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).sheafListDef_12 K aux_sym_5181 h_step_53589) :=
  schemeDef_275 aux_sym_4595
    ((schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).sheafListDef_12 K aux_sym_5181 h_step_53589)
    (h_step_13798 k Y aux_sym_9633).choose
    (schemeDef_147 h_step_13798 h_step_52795 aux_sym_4595 k K Y aux_sym_9633 aux_sym_5181 h_step_53589)
    (of_scheme_lem_377 h_step_13798 h_step_52795 aux_sym_4595 k K Y aux_sym_9633 aux_sym_5181 h_step_53589)

end AuxNs6572

end
