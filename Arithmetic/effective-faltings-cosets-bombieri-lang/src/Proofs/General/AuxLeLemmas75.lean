import Proofs.Computability.Computable30
import Proofs.General.Sum7

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934

namespace AuxNs3098

theorem aux_le_lem_4287 {A : ℕ → ℕ} (hA : aux_sym_8606 A) (b : ℕ) :
    (aux_sym_1727^[9] A)^[99] b ≤ aux_sym_1727^[10] A b := by
  have h := (hA.aux_sym_9103 9).aux_sym_1554 (i := 1) (by norm_num) b
  rw [pow_one] at h
  rwa [Function.iterate_succ_apply' aux_sym_1727 9 A]

end AuxNs3098

open AuxNs3098 in
theorem aux_lem_19736 (all : auxDef_9066) : AuxNs3098 := by
  intro A hA G' hG'
  have hK : ∀ b, A b ≤ aux_sym_1727^[9] A b := fun b => by
    simpa using hA.1.aux_sym_4452 0 9 b
  exact aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.aux_lem_8265.quot (aux_sym_1727^[9] A) G'
    ⟨hA.1.aux_sym_9103 9, fun b => (aux_le_lem_4287 hA.1 b).trans (hG' b)⟩
    (hA.2.1 _ hK).aux_sym_5867.2.2.1 (all A hA _ fun _ => le_rfl).1

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
