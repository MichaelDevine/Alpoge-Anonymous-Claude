import Proofs.General.AuxLemmas178
import Proofs.Computability.Computable23

namespace aux_sym_5167.E.AuxNs306
open aux_sym_5167 aux_sym_5167.E.AuxNs377

theorem computable_lem_369 (b : ℕ) : Computable (aux_sym_8287 b) := by
  have aux_sym_2075 : Computable fun l : ℕ => (l + b + 1) / 2 :=
    Primrec.nat_div.to_comp.comp (aux_sym_10502 (aux_sym_10502 Computable.id (aux_sym_435 b)) (aux_sym_435 1)) (aux_sym_435 2)
  exact (aux_lem_6421 ℕ _ _ (aux_lem_67 (aux_sym_435 4) aux_sym_2075) (aux_sym_435 1)).2.2.2.2

theorem computable_lem_797 : Computable aux_sym_3303 := aux_sym_828 (aux_sym_10502 Computable.id (aux_sym_435 1)) Computable.id

theorem computable_lem_408 : Computable auxDef_1065 := computable_lem_369 aux_sym_10347

theorem computable_lem_271 : Computable auxDef_11609 := by
  have hm := computable_lem_408
  have h1 : Computable fun l => 2 * auxDef_1065 l := aux_sym_828 (aux_sym_435 2) hm
  have h2 : Computable fun l => 2 * (8 * (auxDef_1065 l + 1) ^ 2 * (l + (aux_sym_10311 + 2))) :=
    aux_sym_828 (aux_sym_435 2) (aux_sym_828 (aux_sym_828 (aux_sym_435 8) (aux_lem_67 (aux_sym_10502 hm (aux_sym_435 1)) (aux_sym_435 2))) (aux_sym_10502 Computable.id (aux_sym_435 (aux_sym_10311 + 2))))
  exact aux_lem_8122 ℕ aux_sym_3303 _ _ computable_lem_797 h1 h2

theorem aux_le_lem_2301 (N : ℕ) : N ≤ aux_sym_3303 N := Nat.le_mul_of_pos_left N (Nat.succ_pos N)

theorem aux_le_lem_488 (S N : ℕ) : N ≤ auxDef_827 S N := by
  induction S generalizing N with
  | zero => exact le_rfl
  | succ S ih =>
    rw [auxDef_827, Function.iterate_succ_apply]
    exact (aux_le_lem_2301 N).trans (ih _)

theorem aux_eq_lem_14536 (S N : ℕ) : auxDef_827 (S + 1) N = max N (auxDef_827 S (aux_sym_3303 N)) := by
  rw [max_eq_right ((aux_le_lem_2301 N).trans (aux_le_lem_488 _ _)), auxDef_827, auxDef_827, Function.iterate_succ_apply]

end aux_sym_5167.E.AuxNs306
