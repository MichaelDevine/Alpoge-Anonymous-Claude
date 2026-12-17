module

public import Proofs.Measure.MeasureMatrixTendsto2
import Proofs.Matrix.MatrixEnnrealNnreal3
import Proofs.Measure.MeasureMatrixFilter8
import Proofs.Measure.MeasureMatrixFilterEq3
import Proofs.Measure.MeasureSubmoduleFilterIff

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace aux_sym_3844
variable {R : Type} [CommRing R] {M N : aux_sym_3844.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
open aux_sym_10020
namespace AuxStruct334
variable (d : AuxStruct334 M N)
@[simp] theorem aux_sym_1662 (x : M.F) (a : ℝ) : (d.aux_sym_4638 x).step a = d.aux_sym_8744 Unit (x.step a) := rfl
include d in
theorem aux_sym_127 : N.aux_sym_127 = M.aux_sym_127 := by rw [aux_sym_3844.aux_sym_127, ← d.aux_sym_6579, d.aux_sym_6370, aux_sym_3844.aux_sym_127]
theorem aux_eq_lem_2362 : d.aux_sym_8744 ι ⊥ = ⊥ := aux_sym_6440.aux_eq_lem_5399 _ (d.aux_sym_6370 ι)
theorem eq_of_matrix_lem_506 [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1)
    (h' : s * t = 1) (A : M.Sub ι) : d.aux_sym_8744 κ (A.map t) = (d.aux_sym_8744 ι A).map t := AuxNs1952.eq_of_matrix_lem_506 d h' A
theorem aux_eq_lem_14087 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    d.aux_sym_8744 (ι × J) (AuxStruct26.Sub.aux_decl_151 A) = AuxStruct26.Sub.aux_decl_151 fun j => d.aux_sym_8744 ι (A j) := AuxNs1952.aux_eq_lem_14087 d A
theorem aux_lem_6366 : LipschitzWith 1 d.aux_sym_4638 := aux_sym_6440.aux_lem_22837 _ (d.aux_sym_6370 Unit) (d.aux_sym_6579 Unit)
theorem aux_le_lem_6218 (x y : M.F) : aux_sym_6129 x y ≤ aux_sym_6129 (d.aux_sym_4638 x) (d.aux_sym_4638 y) := (aux_sym_6440.aux_le_lem_396 _ _ _ x y).1
theorem aux_eq_lem_13179 (x : M.F) : aux_sym_2804 (d.aux_sym_4638 x) = aux_sym_2804 x := (aux_sym_6440.aux_le_lem_396 _ _ _ x x).2
theorem aux_eq_lem_9047 (x : M.F) : (d.aux_sym_4638 x).aux_decl_3 = x.aux_decl_3 := aux_sym_6440.aux_eq_lem_5424 _ _ _ x
theorem aux_eq_lem_485 (x : M.F) : (d.aux_sym_4638 x).aux_sym_181 = x.aux_sym_181 := aux_sym_6440.aux_eq_lem_4859 _ _ _ x
theorem eq_of_nnreal_lem_300 (t : ℝ≥0) (x : M.F) : d.aux_sym_4638 (t • x) = t • d.aux_sym_4638 x := aux_sym_6440.eq_of_nnreal_lem_495 _ _ _ t x
theorem aux_eq_zero_lem_919 : d.aux_sym_4638 0 = 0 := aux_sym_6440.aux_eq_zero_lem_473 _ _ _
theorem aux_eq_lem_15705 {x y : M.F} (h : aux_sym_6129 (d.aux_sym_4638 x) (d.aux_sym_4638 y) = aux_sym_6129 x y) : d.aux_sym_4638 (x ⊞₂ y) = d.aux_sym_4638 x ⊞₂ d.aux_sym_4638 y :=
  aux_sym_6440.aux_eq_lem_12610 _ _ _ x y h
theorem of_dist_lem_17 {x x' : M.F} (h : aux_sym_6440.aux_sym_9799 x x') (e : dist (d.aux_sym_4638 x) (d.aux_sym_4638 x') = dist x x') :
    aux_sym_6440.aux_sym_9799 (d.aux_sym_4638 x) (d.aux_sym_4638 x') := h.aux_decl_211 _ _ _ e
end AuxStruct334

namespace AuxNs3039
variable (C : M.AuxNs3039)
theorem aux_lem_13978 (j : Fin C.n) : C.c j.succ ≤ C.c j.castSucc := C.anti j.castSucc_le_succ
theorem aux_lem_26924 (S T : M.Sub ι) : aux_sym_6360 (C.auxDef_13070 ι S ⊓ C.auxDef_13070 ι T) =
    ∑ j, aux_sym_6360 (auxDef_14174 (C.aux_lem_13978 j) ι S ⊓ auxDef_14174 (C.aux_lem_13978 j) ι T) := AuxNs1952.aux_lem_26924 C S T
theorem aux_eq_lem_13248 : ∃ φ : (aux_sym_3844.aux_decl_151 fun j => M.auxDef_626 _ _ (C.aux_lem_13978 j)).toAuxStruct26.Hom C.aux_sym_8744.toAuxStruct26, AuxNs2400 φ ∧
    ∀ ι [Fintype ι] (S : M.Sub ι), φ.app ι (AuxStruct26.submoduleLinearMapComapDef_3 fun j => auxDef_14174 (C.aux_lem_13978 j) ι S) = C.auxDef_13070 ι S :=
  AuxNs1952.aux_eq_lem_13248 C
theorem aux_lem_23046 {G : Type} [Group G] (a : AuxStruct247 G M) (h : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j) :
    ∃ b : AuxStruct247 G C.aux_sym_8744, C.aux_sym_10573.auxDef_12249 a b ∧
      ∀ g ι [Fintype ι] S, AuxStruct328.lift ((b.hom g).app ι S) = (a.hom g).app _ (AuxStruct328.lift S) :=
  AuxNs1952.aux_lem_23046 C a h
theorem aux_lem_19743 {n n' : M.F} (h : aux_sym_6440.aux_sym_9799 n n') (hc : ∀ j, aux_sym_6440.AuxNs6352 n n' (C.c j)) :
    aux_sym_6440.aux_sym_9799 (C.aux_decl_612 n) (C.aux_decl_612 n') := AuxNs1952.aux_lem_19743 C h hc
end AuxNs3039

section h_step_4360
variable {b a : M.Sub Unit} (h : b ≤ a)
@[simp] theorem aux_eq_lem_4580 (x : M.F) (c : ℝ) : (auxDef_7096 h x).step c = auxDef_14174 h Unit (x.step c) := rfl
theorem aux_surjective_lem_58 : Function.Surjective (auxDef_14174 h ι) := fun T => ⟨_, AuxNs1697.aux_eq_lem_9687 T⟩
theorem aux_iff_lem_315 {S T : M.Sub ι} :
    auxDef_14174 h ι S ≤ auxDef_14174 h ι T ↔ S ⊓ a.pow ι ≤ T ⊓ a.pow ι ⊔ b.pow ι := by
  rw [← AuxNs1697.aux_lem_1127, AuxNs1697.aux_eq_lem_10935, AuxNs1697.aux_eq_lem_10935, sup_le_iff, and_iff_left le_sup_right]
theorem aux_eq_lem_16121 {S T : M.Sub ι} (hT : b.pow ι ≤ T) :
    auxDef_14174 h ι (S ⊓ T) = auxDef_14174 h ι S ⊓ auxDef_14174 h ι T := by
  have hb : b.pow ι ≤ T ⊓ a.pow ι := le_inf hT (AuxStruct26.Sub.aux_lem_22845 h)
  refine AuxNs1697.aux_injective_lem_12 ?_
  rw [AuxNs1697.aux_eq_lem_12681, AuxNs1697.aux_eq_lem_10935, AuxNs1697.aux_eq_lem_10935, AuxNs1697.aux_eq_lem_10935, sup_eq_left.2 hb, sup_comm (S ⊓ _),
    sup_inf_assoc_of_le _ hb, ← inf_inf_distrib_right, sup_comm]
theorem aux_eq_lem_6947 {S T : M.Sub ι} (hT : T ≤ a.pow ι) :
    auxDef_14174 h ι (S ⊔ T) = auxDef_14174 h ι S ⊔ auxDef_14174 h ι T := by
  refine AuxNs1697.aux_injective_lem_12 ?_
  rw [AuxNs1697.aux_eq_lem_13751, AuxNs1697.aux_eq_lem_10935, AuxNs1697.aux_eq_lem_10935, AuxNs1697.aux_eq_lem_10935, ← sup_sup_distrib_right,
    inf_eq_left.2 hT, sup_comm S, sup_inf_assoc_of_le _ hT, sup_comm T]
theorem le_of_matrix_lem_199 (t : Matrix κ ι R) (S : M.Sub ι) : (auxDef_14174 h ι S).map t ≤ auxDef_14174 h κ (S.map t) := by
  rw [← AuxNs1697.aux_lem_1127, AuxNs1697.aux_lem_9703, AuxNs1697.aux_eq_lem_10935, AuxNs1697.aux_eq_lem_10935]
  exact sup_le (AuxNs1697.le_of_matrix_lem_177 t S a b) le_sup_right
theorem eq_of_matrix_lem_115 (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ≤ a.pow ι) :
    auxDef_14174 h κ (S.map t) = (auxDef_14174 h ι S).map t := by
  refine le_antisymm ?_ (le_of_matrix_lem_199 h t S)
  rw [← AuxNs1697.aux_lem_1127, AuxNs1697.aux_lem_9703, AuxNs1697.aux_eq_lem_10935, AuxNs1697.aux_eq_lem_10935, inf_eq_left.2 hS]
  exact sup_le_sup_right (inf_le_left.trans (AuxStruct26.Sub.aux_lem_91 t le_sup_left)) _
theorem aux_le_lem_7936 (x y : M.F) : haveI : Fact (b ≤ a) := ⟨h⟩
    aux_sym_6440.aux_decl_825 (auxDef_7096 h x) (auxDef_7096 h y) = aux_sym_6440.aux_decl_825 (aux_sym_6440.aux_sym_81 b a x) (aux_sym_6440.aux_sym_81 b a y) := by
  have : Fact (b ≤ a) := ⟨h⟩
  rw [AuxNs1697.aux_lem_31626, AuxNs1697.aux_lem_31626]
  exact aux_sym_6440.aux_eq_lem_8766 _ _ _ (AuxNs1697.auxDef_8949 h).map_inf _ _
theorem aux_lem_26409 : LipschitzWith 1 (auxDef_7096 h) :=
  .mk_one fun x y => (aux_sym_6440.dist_le_lem_85 (auxDef_14174 h Unit) 1 _ _ _ x y).trans_eq (by simp)
end h_step_4360
end aux_sym_3844

end aux_sym_4249
