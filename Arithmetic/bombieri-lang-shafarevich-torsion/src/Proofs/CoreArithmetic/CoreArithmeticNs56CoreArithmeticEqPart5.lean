import Proofs.WittSubspace.CoreArithmeticNs56CombinatoricsGraphLe

noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

theorem core_arithmetic_eq_lem_14814 : CoreArithmeticNs2648 → IsMatrixLePred14 := by
  intro congr A ι κ _ _ t t' S h
  have h_eq_hyp_2368 : A.B.tau_2 t S = A.B.tau_2 t' S := by
    unfold CoreArithmeticNs2482.tau_2
    exact tsum_congr fun ℓ => by rw [congr A ℓ t t' S h]
  unfold combinatorics_graph_le_lem_16
  rw [CombinatoricsGraphNs838.matrix_eq_lem_1124 h, CombinatoricsGraphNs838.matrix_linear_eq_of_zmod_lem h, h_eq_hyp_2368]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56
