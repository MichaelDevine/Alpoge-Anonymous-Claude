import Proofs.AbelianHeights.CoreArithmeticNs2522MvpolyPolyExists
import Proofs.CoreArithmetic.CoreArithmeticNs2522NormNeZero
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart30
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearIffPart2
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearEqPart3
import Proofs.ArtinGalois.CoreArithmeticNs2522NormExistsDiscr
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart24

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4

theorem CoreArithmeticNs1858.core_arithmetic_prop_of_computable_lem_26 {β : ℕ → ℕ} (h : CoreArithmeticNs1858 β) (hβ : Computable β) :
    IsDiscrFinrankComputableExistsPred6 β :=
  abelian_heights_prop_of_computable_lem_6 hβ matrix_linear_eq_lem_10028 core_arithmetic_eq_lem_21912 (core_arithmetic_eq_lem_19332 matrix_linear_eq_lem_10028 (h.computable_eq_lem_76 hβ))
    (artin_galois_eq_of_computable_lem_18 hβ (h.abelian_heights_eq_lem_1204 hβ)) core_arithmetic_eq_lem_18782 artin_galois_eq_lem_8414 submodule_sum_ne_zero_lem

theorem core_arithmetic_eq_lem_5064 [Primcodable AlgebraicNumbers] (field : IsComputableEqPred28) (search : IsComputableExistsPred224)
    (h : WittSubspaceNs424.PolynomialRingsNs106 ∨ Arithmetic2.AbelianHeights.IsLogHeightDiscrFinrankExistsPred26) (b : ℕ) : IsDiscrFinrankComputableExistsPred4 fun _ => b :=
  have ⟨_, _, h, level⟩ := abelian_heights_exists_lem_154 h
  abelian_heights_iff_lem_196 field (.const b) (matrix_linear_eq_lem_11752 core_arithmetic_eq_lem_18782)
    ((core_arithmetic_eq_lem_8184 h level b).core_arithmetic_prop_of_computable_lem_26 (.const b)) search

theorem core_arithmetic_eq_lem_11866 (search : IsComputableExistsPred224) : IsArtinGaloisExistsPred530 :=
  ⟨core_arithmetic_eq_lem_21522, fun field => ⟨fun h => core_arithmetic_eq_lem_5064 field search (.inl h), fun h =>
    abelian_heights_iff_lem_196 field .id (matrix_linear_eq_lem_11752 core_arithmetic_eq_lem_18782) ((core_arithmetic_eq_lem_2684 h).core_arithmetic_prop_of_computable_lem_26 .id) search⟩⟩

end CoreArithmeticNs2522
