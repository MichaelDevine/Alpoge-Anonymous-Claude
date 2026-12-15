import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearFinrank
import Proofs.CoreArithmetic.CoreArithmeticNs2522SchemesCurves950Part2
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart7
import Proofs.SchemesCurves.CoreArithmeticNs2522MvpolyPolyIdeal
import Proofs.ArtinGalois.ArtinGaloisNs1736ArtinGalois132

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4

variable [Primcodable AlgebraicNumbers]

theorem CoreArithmeticNs1858.computable_exists_lem_32 (field : IsComputableEqPred28) {β : ℕ → ℕ} (h : CoreArithmeticNs1858 β)
    (hβ : Computable β) : ∃ R, Computable R ∧ ∀ b, (∀ n, b ≤ n → b ≤ β n) → IsFinrankNeZeroPred18 R b := by
  have covers := core_arithmetic_eq_lem_19332 matrix_linear_eq_lem_10028 (h.computable_eq_lem_76 hβ)
  obtain ⟨q, H, hq, hH, q₀, coreArithmeticDef_826⟩ := computable_exists_lem hβ matrix_linear_eq_lem_10028 core_arithmetic_eq_lem_21912 covers
    (artin_galois_eq_of_computable_lem_18 hβ (h.abelian_heights_eq_lem_1204 hβ)) core_arithmetic_eq_lem_18782 artin_galois_eq_lem_8414 submodule_sum_ne_zero_lem
  obtain ⟨B, hB, small⟩ := computable_exists_lem_46 hβ (core_arithmetic_eq_of_computable_lem_52 hβ h)
  exact computable_exists_lem_20 field (D := fun n q => 4 ^ B n (q * q))
    (LinearRecurrenceNs142.LinearRecurrenceNatNs8.pow (.const 4) (hB.comp .fst (LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul .snd .snd))) hH hq q₀ covers core_arithmetic_eq_lem_6802 small.core_arithmetic_eq_lem_15152 coreArithmeticDef_826

theorem computable_exists_lem_26 (field : IsComputableEqPred28) (h : WittSubspaceNs424.PolynomialRingsNs106 ∨ Arithmetic2.AbelianHeights.IsLogHeightDiscrFinrankExistsPred26) (b : ℕ) :
    ∃ R, Computable R ∧ IsFinrankNeZeroPred18 R b :=
  have ⟨_, _, h, level⟩ := abelian_heights_exists_lem_154 h
  ((core_arithmetic_eq_lem_8184 h level b).computable_exists_lem_32 field (.const b)).imp fun _ k => ⟨k.1, k.2 b fun _ _ => le_rfl⟩

omit [Primcodable AlgebraicNumbers] in
theorem core_arithmetic_eq_lem_16560 : IsComputableExistsPred196 := fun field => ⟨fun h => computable_exists_lem_26 field (.inl h), fun h =>
  ((core_arithmetic_eq_lem_2684 h).computable_exists_lem_32 field .id).imp fun _ k => ⟨k.1, fun b => k.2 b fun _ l => l⟩⟩

end CoreArithmeticNs2522

theorem ArtinGaloisNs1736.core_arithmetic_eq_lem_16560 : ArtinGaloisNs1736.IsComputableExistsPred196 :=
  ArtinGaloisNs1736.artin_galois_eq_lem_6260 CoreArithmeticNs2522.core_arithmetic_eq_lem_16560
