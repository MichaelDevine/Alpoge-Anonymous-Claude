import Mathlib
import Reductions.Scheme.SchemeSheafComapDefs
import Reductions.Scheme.SchemeSheafComapEq19
import Reductions.Scheme.SchemeSheafComapEq15
import Reductions.Scheme.SchemeSheafListDefs5
import Reductions.Scheme.SchemeSheafListDefs7

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace AuxNs6572

namespace AuxNs2897

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
  {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {h_step_25553 : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType h_step_25553]
  {S : AuxNs3914 k Y aux_sym_9633} {S' : AuxNs3914 k' Y' h_step_25553}

private theorem eq_of_scheme_sheaf_lem_181 {X Y : Scheme.{u}} (f : X ⟶ Y) (I : X.IdealSheafData) :
    I.map f = Scheme.Hom.ker (I.subschemeι ≫ f) := rfl

theorem comap_lem_51 (F : AuxNs2897 S S') (j : ℕ) (hj : j < S'.aux_sym_272) :
    S'.sheafComapDef_4 j =
      (S.sheafComapDef_4 (F.reindex j)).comap (F.auxDef_469 j hj.le) := by
  have h1 : S'.sheafDef_18 j
      = (S.sheafDef_18 (F.reindex j)).comap (F.aux_sym_7692 j hj.le) := F.center_eq j hj
  have h2 : F.auxDef_469 j hj.le ≫ S.auxDef_6486 (F.reindex j)
      = S'.auxDef_6486 j ≫ F.aux_sym_7692 j hj.le := F.aux_eq_lem_6367 j hj.le
  calc S'.sheafComapDef_4 j = (S'.sheafDef_18 j).comap (S'.auxDef_6486 j) := rfl
    _ = ((S.sheafDef_18 (F.reindex j)).comap (F.aux_sym_7692 j hj.le)).comap (S'.auxDef_6486 j) := by
        rw [h1]
    _ = (S.sheafDef_18 (F.reindex j)).comap (S'.auxDef_6486 j ≫ F.aux_sym_7692 j hj.le) := by
        simp [Scheme.IdealSheafData.comap_comp]
    _ = (S.sheafDef_18 (F.reindex j)).comap
          (F.auxDef_469 j hj.le ≫ S.auxDef_6486 (F.reindex j)) := by rw [h2]
    _ = ((S.sheafDef_18 (F.reindex j)).comap (S.auxDef_6486 (F.reindex j))).comap
          (F.auxDef_469 j hj.le) := by simp [Scheme.IdealSheafData.comap_comp]
    _ = (S.sheafComapDef_4 (F.reindex j)).comap (F.auxDef_469 j hj.le) := rfl

theorem comap_lem_23 (F : AuxNs2897 S S') (j : ℕ) (hj : j < S'.aux_sym_272) :
    S'.schemeSheafComapDef_16 j =
      (S.schemeSheafComapDef_16 (F.reindex j)).comap (F.auxDef_469 j hj.le) := by
  have aux_sym_10493 : AlgebraicGeometry.Flat (F.auxDef_469 j hj.le) := F.aux_lem_30860 j hj.le
  have h_step_27135 : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_270 (F.reindex j)) :=
    S.aux_lem_28382 (F.reindex j) (F.aux_le_lem_2108 hj.le)
  have hqc : AlgebraicGeometry.QuasiCompact (S.auxDef_12812 (F.reindex j)).ι :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hpb : IsPullback (F.auxDef_469 j hj.le ∣_ S.auxDef_12812 (F.reindex j))
      ((F.auxDef_469 j hj.le ⁻¹ᵁ S.auxDef_12812 (F.reindex j)).ι)
      (S.auxDef_12812 (F.reindex j)).ι (F.auxDef_469 j hj.le) :=
    AlgebraicGeometry.isPullback_morphismRestrict _ _
  have key := comap_eq_of_scheme_sheaf_lem_211 hpb
      ((S.sheafComapDef_4 (F.reindex j)).comap (S.auxDef_12812 (F.reindex j)).ι)
  have htrace : S'.sheafComapDef_4 j
      = (S.sheafComapDef_4 (F.reindex j)).comap (F.auxDef_469 j hj.le) :=
    F.comap_lem_51 j hj
  have hcomap :
      ((S.sheafComapDef_4 (F.reindex j)).comap (S.auxDef_12812 (F.reindex j)).ι).comap
          (F.auxDef_469 j hj.le ∣_ S.auxDef_12812 (F.reindex j))
        = (S'.sheafComapDef_4 j).comap
            ((F.auxDef_469 j hj.le ⁻¹ᵁ S.auxDef_12812 (F.reindex j)).ι) := by
    rw [htrace, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hpb.w]
  rw [S'.scheme_comap_lem j, S.scheme_comap_lem (F.reindex j),
    ← eq_of_scheme_sheaf_lem_181 (S'.auxDef_12812 j).ι, ← eq_of_scheme_sheaf_lem_181 (S.auxDef_12812 (F.reindex j)).ι,
    F.aux_eq_lem_2515 j hj, key, hcomap]

end AuxNs2897

end AuxNs6572

end
