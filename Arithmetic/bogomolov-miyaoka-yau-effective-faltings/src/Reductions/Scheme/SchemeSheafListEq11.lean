import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafSubmoduleEq
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafCompact
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafRingHom13
import Reductions.Scheme.SchemeSheafComap6
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

theorem comap_eq_of_scheme_sheaf_lem_198
    {S S' X X' : Scheme.{u}} (i : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion i]
    (i' : S' ⟶ X') (p : X' ⟶ X) (q : S' ⟶ S) (hsq : i' ≫ p = q ≫ i)
    (Z : S.IdealSheafData) :
    (schemeSheafComapDef_21 p (Z.map i)).comap i' = schemeSheafComapDef_21 q Z := by
  rw [comap_eq_of_scheme_sheaf_lem_77, comap_eq_of_scheme_sheaf_lem_77, ← Scheme.IdealSheafData.comap_comp, hsq,
    Scheme.IdealSheafData.comap_comp, comap_eq_of_scheme_sheaf_lem_158]

theorem comap_eq_of_scheme_sheaf_lem_23
    {S S' X X' : Scheme.{u}} (i : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion i]
    (i' : S' ⟶ X') (p : X' ⟶ X) (q : S' ⟶ S) (hsq : i' ≫ p = q ≫ i)
    (Z : S.IdealSheafData) (h_step_47782 : AuxNs5008 (schemeSheafComapDef_21 q Z))
    (m : ℕ) (A : X.IdealSheafData) (A' : X'.IdealSheafData) (J' : S'.IdealSheafData)
    (hA : schemeSheafComapDef_21 p (Z.map i) ^ m * A' = A.comap p)
    (aux_sym_5952 : schemeSheafComapDef_21 q Z ^ m * J' = (A.comap i).comap q) :
    A'.comap i' = J' := by
  have h1 : (schemeSheafComapDef_21 p (Z.map i) ^ m * A').comap i' = (A.comap p).comap i' := by
    rw [hA]
  rw [Scheme.IdealSheafData.aux_sym_10190, Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2,
    comap_eq_of_scheme_sheaf_lem_198 i i' p q hsq Z,
    ← Scheme.IdealSheafData.comap_comp, hsq, Scheme.IdealSheafData.comap_comp] at h1
  have h2 : schemeSheafComapDef_21 q Z ^ m * A'.comap i' = schemeSheafComapDef_21 q Z ^ m * J' := by
    rw [h1, aux_sym_5952]
  exact (h_step_47782.pow m).aux_eq_lem_5972 h2

namespace aux_sym_694

variable (hres : AuxNs5746.{u}) (hno : schemeSheafDef_62.{u})
    (T : AuxNs6492.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData) (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)

theorem aux_lem_6069 (t : ℕ) :
    sheafListDef_3 hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
        (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t =
      s.aux_sym_1013 t ≫ sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t :=
  of_scheme_lem_102 (T.boundary.get ⟨j, hj⟩).subschemeι
    (AuxNs3839.aux_decl_829 s).toAuxStruct155 hres hno hpr t

instance h_step_45289 (t : ℕ) :
    AlgebraicGeometry.IsClosedImmersion (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t) :=
  of_scheme_lem_12 (T.boundary.get ⟨j, hj⟩).subschemeι
    (AuxNs3839.aux_decl_829 s).toAuxStruct155 hres hno hpr t

theorem aux_lem_17211 :
    sheafListDef_3 hres hno T j hj I₀ E₀ s hpr 0 =
      s.isoZero.hom ≫ (T.boundary.get ⟨j, hj⟩).subschemeι :=
  eq_of_scheme_lem_436 (T.boundary.get ⟨j, hj⟩).subschemeι
    (AuxNs3839.aux_decl_829 s).toAuxStruct155 hres hno hpr

private theorem aux_eq_lem_13298 :
    (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).isoZero.hom = 𝟙 T.scheme :=
  congrArg Iso.hom (eq_of_scheme_lem_290 (T.boundary.get ⟨j, hj⟩).subschemeι
    (AuxNs3839.aux_decl_829 s).toAuxStruct155 hres hno hpr)

theorem comap_of_sheaf_lem_7 (t : ℕ) (ht : t ≤ s.length)
    (aux_sym_2075 : ∀ i < t, ∃ B : ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      schemeSheafComapDef_21 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map i)
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center i) ^ T.mult * B =
        (((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult i).comap
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map i))) :
    ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult t).comap
        (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t) = s.ideal t := by
  revert ht aux_sym_2075
  induction t with
  | zero =>
    intro ht aux_sym_2075
    have e1 : ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult 0).comap
        (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr 0) =
          I₀.comap (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr 0 ≫
            (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).isoZero.hom) := by
      rw [AuxStruct155.comap_eq_of_scheme_sheaf_lem_220]
      exact (Scheme.IdealSheafData.comap_comp ..).symm
    have e2 : sheafListDef_3 hres hno T j hj I₀ E₀ s hpr 0 ≫
        (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).isoZero.hom =
          s.isoZero.hom ≫ (T.boundary.get ⟨j, hj⟩).subschemeι := by
      rw [aux_eq_lem_13298 hres hno T j hj I₀ E₀ s hpr,
        aux_lem_17211 hres hno T j hj I₀ E₀ s hpr]
      exact Category.comp_id _
    have aux_sym_7858 : s.ideal 0 =
        I₀.comap (s.isoZero.hom ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) :=
      s.aux_sym_3230.trans (Scheme.IdealSheafData.comap_comp ..).symm
    exact e1.trans ((congrArg (fun f => I₀.comap f) e2).trans aux_sym_7858.symm)
  | succ t IH =>
    intro ht aux_sym_2075
    have aux_sym_1270 : t < s.length := ht
    have h_step_11902 : ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult t).comap
        (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t) = s.ideal t :=
      IH (Nat.le_of_succ_le ht) (fun i hi => aux_sym_2075 i (Nat.lt_succ_of_lt hi))
    have h0 := AuxStruct155.comap_of_scheme_sheaf_lem_29 (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr) I₀ T.mult t
      (aux_sym_2075 t (Nat.lt_succ_self t))
    rw [of_sheaf_list_lem_49 hres hno T j hj I₀ E₀ s hpr t] at h0
    have aux_sym_5952 : schemeSheafComapDef_21 (s.aux_sym_1013 t) (s.center t) ^ T.mult * s.ideal (t + 1) =
        (((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult t).comap
          (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t)).comap (s.aux_sym_1013 t) := by
      rw [h_step_11902]
      exact s.fld_2193 t aux_sym_1270
    exact comap_eq_of_scheme_sheaf_lem_23
      (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t)
      (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr (t + 1))
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t) (s.aux_sym_1013 t)
      (aux_lem_6069 hres hno T j hj I₀ E₀ s hpr t) (s.center t)
      (of_scheme_sheaf_lem_269 (s.aux_lem_28122 t aux_sym_1270)) T.mult
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult t)
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult (t + 1))
      (s.ideal (t + 1)) h0 aux_sym_5952

end aux_sym_694

end AuxNs6572

end
