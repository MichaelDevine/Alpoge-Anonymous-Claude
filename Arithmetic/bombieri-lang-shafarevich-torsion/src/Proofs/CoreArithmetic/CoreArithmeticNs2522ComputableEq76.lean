import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearEqPart5
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart9
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearEqPart8
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixEq2618
import Proofs.MatrixLinear.CoreArithmeticNs2522Matrix242
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522PolynomialRingsEq
import Proofs.CoreArithmetic.CoreArithmeticNs2522InjEqPred4
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart12
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522AbelianHeightsExists
import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGalois1252
import Proofs.TensorLiouville.CoreArithmeticNs2522TendstoEq538
import Proofs.AbelianHeights.CoreArithmeticNs2522AbelianHeightsExistsPart2

namespace CoreArithmeticNs2522

variable {β : ℕ → ℕ}

theorem CoreArithmeticNs1858.computable_eq_lem_76 (h : CoreArithmeticNs1858 β) (hβ : Computable β) : IsComputableExistsPred26 β :=
  combinatorics_graph_prop_of_computable_lem_6 hβ core_arithmetic_eq_lem_21912 matrix_linear_eq_lem_11408 (core_arithmetic_eq_of_computable_lem_52 hβ h) (matrix_linear_eq_lem_11576 MatrixCardStruct10)

theorem CoreArithmeticNs1858.abelian_heights_eq_lem_1204 (h : CoreArithmeticNs1858 β) (hβ : Computable β) : IsComputableExistsPred202 β :=
  core_arithmetic_prop_of_computable_lem_44 hβ matrix_le_lem_88 finrank_matrix_ne_zero_lem h

theorem CoreArithmeticNs1858.core_arithmetic_eq_of_computable_lem_112 (h : CoreArithmeticNs1858 β) (hβ : Computable β) : IsComputableExistsPred220 β :=
  combinatorics_graph_prop_of_computable_lem hβ matrix_linear_eq_lem_10028 core_arithmetic_eq_lem_21912 (h.computable_eq_lem_76 hβ) (combinatorics_graph_eq_of_computable_lem_14 hβ (h.abelian_heights_eq_lem_1204 hβ))
    computable_exists_lem_8

theorem core_arithmetic_eq_lem_4682 (h : WittSubspaceNs424.PolynomialRingsNs106 ∨ Arithmetic2.AbelianHeights.IsLogHeightDiscrFinrankExistsPred26) : IsComputableExistsPred192 :=
  have ⟨_, _, h, level⟩ := abelian_heights_exists_lem_154 h
  combinatorics_graph_eq_lem_1128 fun b => (core_arithmetic_eq_lem_8184 h level b).core_arithmetic_eq_of_computable_lem_112 (.const b)

theorem core_arithmetic_eq_lem_3692 (h : WittSubspaceNs424.IsComputableExistsPred134) : IsComputableExistsPred44 :=
  combinatorics_graph_eq_lem_718 ((core_arithmetic_eq_lem_2684 h).core_arithmetic_eq_of_computable_lem_112 .id)

end CoreArithmeticNs2522
