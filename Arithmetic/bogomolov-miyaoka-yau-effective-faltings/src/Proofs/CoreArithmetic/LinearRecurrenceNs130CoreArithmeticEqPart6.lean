import Proofs.CoreArithmetic.LinearRecurrenceNs130DetExistsMatrix
import Proofs.MatrixLinear.LinearRecurrenceNs130NatDegMem

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

theorem core_arithmetic_eq_lem_572 : IsArtinGaloisEqPred146 := fun hG hF A γ k φ f hA hk hφ hf =>
  ⟨core_arithmetic_prop_lem_910 hF hA hk hφ hf,
    fun _ _ _ T hM => det_eq_of_matrix_sum_lem ((hF A γ k φ f hA hk hφ hf).2.2.1 T) hM,
    fun _ _ hD hb => hD.core_arithmetic_eq_lem_4392 hF hA hk hφ hf hb,
    fun _ _ i _ _ hB hm hm' hD hD' => nat_deg_mem_lem_8 hG hF i hA hB hk hφ hf hm hm' hD hD'⟩

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
