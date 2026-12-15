import Proofs.CoreArithmetic.CoreArithmeticNs2522ComputableEq76
import Proofs.AbelianHeights.CoreArithmeticNs2522AbelianHeights582
import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurvesEqPart5

namespace CoreArithmeticNs2522

theorem CoreArithmeticNs1858.core_arithmetic_eq_of_computable_lem_48 {β : ℕ → ℕ} (h : CoreArithmeticNs1858 β) (hβ : Computable β) : IsDiscrFinrankComputableExistsPred16 β :=
  abelian_heights_prop_of_computable_lem_2 hβ matrix_linear_eq_lem_10028 core_arithmetic_eq_lem_21912 (core_arithmetic_eq_lem_19332 matrix_linear_eq_lem_10028 (h.computable_eq_lem_76 hβ))
    (artin_galois_eq_of_computable_lem_18 hβ (h.abelian_heights_eq_lem_1204 hβ))

theorem core_arithmetic_eq_lem_17226 (h : WittSubspaceNs424.PolynomialRingsNs106 ∨ Arithmetic2.AbelianHeights.IsLogHeightDiscrFinrankExistsPred26) (b : ℕ) : IsDiscrFinrankComputableExistsPred16 fun _ => b :=
  have ⟨_, _, h, level⟩ := abelian_heights_exists_lem_154 h
  (core_arithmetic_eq_lem_8184 h level b).core_arithmetic_eq_of_computable_lem_48 (.const b)

theorem core_arithmetic_eq_lem_8812 : IsSchemesCurvesEqPred102 :=
  ⟨fun h => core_arithmetic_eq_lem_17226 (.inl h), fun h => (core_arithmetic_eq_lem_2684 h).core_arithmetic_eq_of_computable_lem_48 .id,
    fun _ _ _ _ c c' _ h => schemes_curves_prop_lem_506 c c' h⟩

end CoreArithmeticNs2522
