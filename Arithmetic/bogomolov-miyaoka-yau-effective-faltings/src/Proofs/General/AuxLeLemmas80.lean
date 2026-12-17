import Proofs.Galois.GaloisIntermediateFieldNumberField27
import Proofs.General.AuxLemmas863
import Proofs.Finset.FinsetLe

namespace aux_sym_5167.IteratedHeightBounds

open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs5844 AuxNs3019.AuxNs3294 aux_sym_5167.AuxNs2305.AuxNs3294

theorem aux_sym_6674 (j b : ℕ) : aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[j] vojtaConstInternal b ≤ ack (12 + j) (b + 5) := by
  have aux_sym_6589 : vojtaConstInternal = aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[7] (finsetSumDef_54 E.aux_sym_9577 aux_sym_10515) := rfl
  rw [aux_sym_6589, ← Function.iterate_add_apply]
  refine (aux_le_lem_872 aux_le_lem_1323 _ b).trans ((aux_le_lem_1409 _ 5 b).trans ?_)
  rw [Nat.add_comm 5 b]
  exact ack_mono_left _ (by omega)

theorem aux_lem_18487 (i j : ℕ) (h : i + 13 ≤ j := by norm_num) :
    AuxNs156 1 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[i] vojtaConstInternal) fun b => ack j (b + 5) :=
  ⟨(aux_sym_9103 i (i + 1) i.lt_succ_self).1, fun b => ((aux_sym_9103 i (i + 1) i.lt_succ_self).2 b).trans
    ((aux_sym_6674 (i + 1) b).trans (ack_mono_left _ (by omega)))⟩

structure AuxNs5867 : Prop where
  frobenius : auxDef_8829
  torsion : auxDef_9879
  good : auxDef_4930
  place : auxDef_6620
  retraction : auxDef_1687
  conjugate : auxDef_10121
  aux_sym_3164 : auxDef_7002
  aux_sym_1557 : auxDef_3864

variable (s : AuxNs5867)
include s

theorem aux_lem_18158 (j : ℕ) (h : 5 < j := by norm_num) : finsetDef_357 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[j] vojtaConstInternal) :=
  s.torsion _ _ _ (aux_sym_9103 4 5) (aux_sym_9103 5 j h) (aux_sym_6476 4) (aux_lem_14081 _ _ (aux_sym_9103 4 5) (aux_sym_6476 4))
    (aux_lem_18518 _ _ (aux_sym_9103 1 4) (aux_sym_6476 1)) (aux_lem_8083 _ _ (aux_sym_9103 3 4) (aux_sym_6476 3) aux_lem_26898)

theorem aux_lem_5957 (j : ℕ) (h : 6 < j := by norm_num) : finsetDef_162 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[j] vojtaConstInternal) :=
  s.good _ _ (aux_sym_9103 6 j h) (aux_sym_6476 6) (aux_lem_18158 s 6)

theorem aux_lem_23218 : galoisIntermediateFieldPolyDef_3 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[8] vojtaConstInternal) :=
  s.conjugate aux_lem_22504 aux_lem_32042 aux_lem_11420 _ _ (aux_sym_9103 7 8) (aux_sym_6476 7)
    (s.frobenius aux_lem_3970 aux_lem_29459 aux_sym_1024 aux_lem_22504 _ _ (aux_sym_9103 1 7)
      (aux_lem_21484 aux_lem_3970 _ _ (aux_lem_22510 1)))
    (aux_lem_18158 s 7) (aux_lem_5957 s 7) (s.place _ _ (aux_sym_9103 2 7) (aux_lem_28906 _ _ (aux_sym_9103 1 2)))
    (aux_lem_8083 _ _ (aux_sym_9103 3 7) (aux_sym_6476 3) aux_lem_26898)
    (s.retraction _ _ (aux_sym_9103 3 7) (aux_sym_6476 3) (aux_lem_32555 _ _ (aux_sym_9103 1 3))
      (aux_lem_20730 _ _ (aux_sym_9103 2 3) (aux_sym_6476 2) (aux_lem_32555 _ _ (aux_sym_9103 1 2))) aux_lem_26898)

omit s in
theorem aux_lem_23178 : polyAlgHomAevalDef_16 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[8] vojtaConstInternal) :=
  aux_lem_11687 aux_lem_20777 aux_lem_14352 _ _ _ (aux_sym_9103 4 5) (aux_sym_9103 5 8) (aux_sym_6476 4)
    (aux_lem_14081 _ _ (aux_sym_9103 4 5) (aux_sym_6476 4)) (aux_lem_26447 _ _ (aux_sym_9103 1 4) (aux_sym_6476 1) (aux_sym_5419 1 (by norm_num)))
    (aux_lem_8083 _ _ (aux_sym_9103 3 4) (aux_sym_6476 3) aux_lem_26898) (aux_lem_18518 _ _ (aux_sym_9103 1 4) (aux_sym_6476 1))
    (aux_lem_12251 _ _ (aux_sym_9103 1 4))

theorem aux_lem_30917 {A : ℕ → ℕ} (h : AuxNs156 1 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[10] vojtaConstInternal) A) : intermediateFieldNumberFieldPlaceDef_3 A :=
  s.aux_sym_1557 aux_lem_22504 _ _ _ (aux_sym_9103 9 10) h (aux_sym_6476 9) (aux_lem_14081 _ _ (aux_sym_9103 9 10) (aux_sym_6476 9))
    (aux_lem_7576 aux_sym_1024 _ _ (aux_sym_9103 1 9).1 (aux_lem_14081 _ _ (aux_sym_9103 1 9) (aux_sym_6476 1)))
    (aux_lem_18518 _ _ (aux_sym_9103 1 9) (aux_sym_6476 1))
    (aux_lem_21732 aux_sym_1024 _ _ (aux_sym_9103 3 9) (aux_sym_6476 3)
      (aux_lem_25895 (aux_lem_21198 aux_lem_30973) _ _ (aux_sym_9103 1 3) (aux_sym_6476 1))
      (aux_lem_21578 aux_lem_10315 aux_lem_20777 _ _ (aux_sym_9103 2 3) (aux_sym_6476 2) (aux_lem_32555 _ _ (aux_sym_9103 1 2))) aux_lem_26898)
    (s.aux_sym_3164 _ _ (aux_sym_9103 8 9) (aux_lem_23218 s) aux_lem_23178)
    (aux_lem_25895 (aux_lem_21198 aux_lem_30973) _ _ (aux_sym_9103 1 9) (aux_sym_6476 1)) (aux_lem_9530 9 (by norm_num))
    (aux_lem_15431 _ _ (aux_sym_9103 1 9) (aux_sym_6476 1)) (aux_lem_5957 s 9) (aux_lem_23161 _ _ (aux_sym_9103 1 9) (aux_sym_6476 1))
    (aux_lem_3048 _ _ (aux_sym_9103 1 9))

end aux_sym_5167.IteratedHeightBounds
