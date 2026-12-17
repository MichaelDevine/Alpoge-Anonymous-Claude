import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafSubmoduleEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafDerivationSubset
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafRingHom13
import Reductions.Scheme.SchemeSheafListLe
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

namespace AuxStruct155

private theorem le_of_scheme_sheaf_lem_32 {X : Scheme.{u}} (d : AuxStruct155 X)
    (K A : X.IdealSheafData) (m l : ℕ) (hbase : K ^ m ≤ A ^ (m - l)) (t : ℕ)
    (ht : t ≤ d.length)
    (h_step_23014 : ∀ i < t, ∃ B : (d.obj (i + 1)).IdealSheafData,
      schemeSheafComapDef_21 (d.map i) (d.center i) ^ m * B = (d.schemeSheafComapDef_4 A m i).comap (d.map i))
    (h_step_11124 : ∀ i < t, ∃ B : (d.obj (i + 1)).IdealSheafData,
      schemeSheafComapDef_21 (d.map i) (d.center i) ^ (m - l) * B =
        (d.schemeSheafComapDef_4 K (m - l) i).comap (d.map i)) :
    d.schemeSheafComapDef_4 K (m - l) t ^ m ≤ d.schemeSheafComapDef_4 A m t ^ (m - l) := by
  revert ht h_step_23014 h_step_11124
  induction t with
  | zero =>
      intro _ _ _
      rw [AuxStruct155.comap_eq_of_scheme_sheaf_lem_220, AuxStruct155.comap_eq_of_scheme_sheaf_lem_220,
        ← Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2, ← Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2]
      exact Scheme.IdealSheafData.comap_mono (f := d.isoZero.hom) hbase
  | succ n ih =>
      intro ht h_step_23014 h_step_11124
      have hn : n < d.length := lt_of_lt_of_le (Nat.lt_succ_self n) ht
      have h_step_47782 : AuxNs5008 (schemeSheafComapDef_21 (d.map n) (d.center n)) :=
        of_scheme_sheaf_lem_269 (d.fld_1324 n hn)
      exact le_of_scheme_sheaf_lem_8 d K A m l n h_step_47782
        (h_step_11124 n (Nat.lt_succ_self n)) (h_step_23014 n (Nat.lt_succ_self n))
        (ih (le_of_lt hn) (fun i hi => h_step_23014 i (Nat.lt_succ_of_lt hi))
          (fun i hi => h_step_11124 i (Nat.lt_succ_of_lt hi)))

theorem sheaf_comap_eq_of_scheme_lem_5 {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    (d : AuxStruct155 X) (p : X ⟶ Spec (CommRingCat.of k)) (A : X.IdealSheafData) (n t : ℕ)
    (ht : t < d.length) [AlgebraicGeometry.IsLocallyNoetherian (d.obj (t + 1))]
    [AlgebraicGeometry.Smooth (d.proj t ≫ p)]
    (E : List (d.obj t).IdealSheafData)
    (hE : AuxNs3933 (d.proj t ≫ p) (d.center t) E)
    (h_step_26621 : ↑(d.center t).support ⊆ aux_sym_2398 (d.schemeSheafComapDef_4 A n t) n) :
    ∃ B : (d.obj (t + 1)).IdealSheafData,
      schemeSheafComapDef_21 (d.map t) (d.center t) ^ n * B = (d.schemeSheafComapDef_4 A n t).comap (d.map t) := by
  have hle : d.schemeSheafComapDef_4 A n t ≤ d.center t ^ n :=
    le_of_scheme_sheaf_lem_56 (d.proj t ≫ p) (d.center t) (d.schemeSheafComapDef_4 A n t) E hE n h_step_26621
  obtain ⟨B, hB, -⟩ :=
    sheaf_comap_eq_lem_2 (d.map t) (d.center t) (d.schemeSheafComapDef_4 A n t) n
      (d.fld_1324 t ht) hle
  exact ⟨B, hB⟩

end AuxStruct155

namespace aux_sym_694

theorem le_of_sheaf_list_lem_3
    (hres : AuxNs5746.{u}) (hno : schemeSheafDef_62.{u})
    (T : AuxNs6492.{u}) [AlgebraicGeometry.IsNoetherian T.scheme]
    [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535]
    (j : ℕ) (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData) (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (h_step_43223 : AuxNs2537 T.base T.aux_sym_535 I₀ T.mult)
    (l : ℕ) (hl : l < T.mult) (t : ℕ) (ht : t ≤ s.length)
    (h_step_23014 : ∀ i < t, ∃ B : ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      schemeSheafComapDef_21 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map i)
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center i) ^ T.mult * B =
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult i).comap
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map i))
    (h_step_9048 : ∀ i < t, ∃ B : ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      schemeSheafComapDef_21 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map i)
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center i) ^ (T.mult - l) * B =
        (sheafDef_30 hres hno T j hj I₀ E₀ s hpr l i).comap
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map i)) :
    sheafDef_30 hres hno T j hj I₀ E₀ s hpr l t ^ T.mult ≤
      (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult t ^ (T.mult - l) := by
  have ht' : t ≤ (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).length := by
    rw [eq_of_sheaf_list_lem_15 hres hno T j hj I₀ E₀ s hpr]
    exact ht
  exact AuxStruct155.le_of_scheme_sheaf_lem_32 (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr)
    (schemeSheafDef_58 T.base T.aux_sym_535 l I₀) I₀ T.mult l
    (AuxNs2537.aux_sym_32 T.base T.aux_sym_535 h_step_43223 hl) t ht' h_step_23014 h_step_9048

end aux_sym_694

end AuxNs6572

end
