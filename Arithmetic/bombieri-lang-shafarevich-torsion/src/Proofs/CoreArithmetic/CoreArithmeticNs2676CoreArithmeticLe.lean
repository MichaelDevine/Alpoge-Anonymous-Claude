import Proofs.CombinatoricsGraph.ConvexMeasureNs2232CombinatoricsGraphLe
import Proofs.CoreArithmetic.SharpFormCoreArithmeticEqPart5
import Proofs.WittSubspace.PolynomialRingsNs106WeightedHomogEq
import Proofs.AbelianHeights.EffectiveFormLogHeightFinrank
import Proofs.WittSubspace.CoreArithmeticNs3310InfPlaceFin
import Proofs.PolynomialRings.CoreArithmeticNs3310MvpolyPoly456
import Proofs.AbelianHeights.TensorLiouvilleTellNsMvpolyPolySupp
import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmetic2204
import Proofs.PolynomialRings.CoreArithmeticNs1848ConvexMeasureLe

namespace Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs2676
open Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.CoreArithmeticNs1306.ConvexMeasureNs2232

theorem core_arithmetic_le_lem_6142 {e e' : ℕ → ℕ} (h : IsMvpolyPolyInfPlaceLePred e e) (le : ∀ g, e g ≤ e' g) : IsMvpolyPolyInfPlaceLePred e' e' :=
  fun g σ ν _ _ _ _ ρ h₁ h₂ F _ _ h₃ x v h₄ => (h g σ ν ρ h₁ h₂ F h₃ x v h₄).imp
    (fun ⟨H, h₀, hB, hH⟩ => ⟨H, h₀, ⟨hB.1.trans (le g), hB.2.trans (Nat.pow_le_pow_right two_pos (le g))⟩, hH⟩)
    fun k a b ha hb => (k a b ha hb).trans (add_le_add le_rfl (Nat.cast_le.2 (le g)))

theorem core_arithmetic_le_lem_6160 {K : ℕ → ℕ} (h : CoreArithmeticNs3170 K) (g : ℕ) : V.SharpForm.wittSubspaceDef_714 g ≤ K^[99 ^ 1] g :=
  have a : 10 ^ 8 * (g + 1) ^ 3 ≤ K^[5] g := h.tensor_liouville_le_lem_8 (h.up ((by norm_num : 10 ^ 8 ≤ 10 ^ 9).trans (h.core_arithmetic_le_lem_134 g))
    (by omega)) (h.artin_galois_le_of_nat_deg_lem (h.log_le_lem_14 (h.core_arithmetic_le_lem_262 2 g) (sum_le_lem_896 h (by omega) le_rfl))
      (sum_le_lem_896 h (by omega) (by omega)))
  h.up (h.core_arithmetic_le_lem_770 (h.core_arithmetic_le_lem_770 (h.core_arithmetic_le_lem_770 (h.core_arithmetic_le_lem_770 (h.core_arithmetic_le_lem_770 a))))) (by omega)

theorem core_arithmetic_eq_lem_19256 {K : ℕ → ℕ} (h : CoreArithmeticNs3170 K) : TensorLiouvilleTellNs.IsMvpolyPolyFinrankLePred K^[99 ^ 2] :=
  TensorLiouvilleTellNs.abelian_heights_le_lem_824 _ _ (h.core_arithmetic_le_lem_572 1 fun _ => le_rfl) (finrank_lt_lem_22 _ _ (h.core_arithmetic_le_lem_572 0 fun _ => le_rfl))
    (core_arithmetic_le_lem_6142 V.SharpForm.core_arithmetic_eq_lem_7970.1 (core_arithmetic_le_lem_6160 h))

theorem matrix_linear_dvd_of_ideal_prime_lem {K : ℕ → ℕ} (h : CoreArithmeticNs3170 K) : IsCoreArithmeticEqPred366 (jump K) :=
  Variants.PolynomialRingsNs966.CoreArithmeticNs1848.core_arithmetic_eq_lem_5430 Variants.PolynomialRingsNs966.CoreArithmeticNs1848.abs_eq_lem_732 V.PolynomialRingsNs106.witt_subspace_eq_lem_1648 _ _
    (h.core_arithmetic_le_lem_572 2 fun b => h.core_arithmetic_le_lem_926 (by norm_num) b) (core_arithmetic_eq_lem_19256 h)
    (CoreArithmeticNs3310.witt_subspace_eq_lem_1618 _ _ (h.core_arithmetic_le_lem_572 1 fun _ => le_rfl))
    (CoreArithmeticNs3310.polynomial_rings_eq_lem_416 _ _ (h.core_arithmetic_le_lem_572 1 fun _ => le_rfl))

end Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs2676
