import Proofs.MatrixLinear.CoreArithmeticNs1530CoreArithmetic2
import Proofs.CoreArithmetic.CoreArithmeticNs1530CoreArithmeticDeg
import Proofs.ArtinGalois.CoreArithmeticNs1530ArtinGaloisLt

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.CoreArithmeticNs1530
open ArtinGaloisNs1868.V

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [CharZero k] [CoreArithmeticNs2252 k F]

def CoreArithmeticNs116 (E : CoreArithmeticNs1746 k F) (S : Finset (CoreArithmeticNs226 k F)) (τ : CoreArithmeticNs226 k F → F) (α β : k) (z₀ z₁ : F) : Prop :=
  z₀ ∈ matrixDef_200 E ∧ z₁ ∈ matrixDef_200 E ∧ z₀ ≠ 0 ∧ (∀ P, P.1 z₀ = WithZero.exp (E P) ∨ P.1 z₁ = WithZero.exp (E P)) ∧
  (∀ P ∈ S, P.ev (z₀ / τ P) = 1 - α ∧ P.ev (z₁ / τ P) = 1 - β ∧
    P.nat_deg_exists_lem (z₁ / z₀ - algebraMap k F ((1 - β) / (1 - α))) = 1) ∧
  (∀ P : CoreArithmeticNs226 k F, |P.nat_deg_exists_lem (z₁ / z₀)| ≤ 1) ∧ (val_iff_lem_160 k (z₁ / z₀))⁻.degree = E.degree ∧ Transcendental k (z₁ / z₀)

theorem InjValStruct2 (matrix_eq_zero_lem_168 : CoreArithmeticNs50.ConvexMeasureNs280) (hH : CoreArithmeticNs50.IsTendstoNeZeroPred4) {E : CoreArithmeticNs1746 k F} {S : Finset (CoreArithmeticNs226 k F)} {τ : CoreArithmeticNs226 k F → F}
    (hτ : ∀ P ∈ S, P.1 (τ P) = WithZero.exp (E P)) (hE : 2 * (genus k F : ℤ) + 2 * S.card + 1 ≤ E.degree) :
    ∃ T : Finset k, ∀ α β, α ∉ T → β ∉ T → α ≠ β → α ≠ 1 → β ≠ 1 → ∃ z₀ z₁, CoreArithmeticNs116 E S τ α β z₀ z₁ := by
  obtain ⟨y₀, hy₀, y₁, hy₁, sumDef_200, matrix_linear_prop_lem_1800, IsAbsExistsPred204⟩ := IsCoreArithmeticExistsPred22 matrix_eq_zero_lem_168 hτ hE
  have hpos : 0 < E.degree := by omega
  have hg := core_arithmetic_prop_of_deg_lem sumDef_200 matrix_linear_prop_lem_1800 hpos
  obtain ⟨T, hT⟩ := artin_galois_lt_lem_766 hH hg
  refine ⟨T, fun α β hα hβ hαβ hα1 h_le_hyp_2972 => ⟨y₁ - α • y₀, y₁ - β • y₀, ?_⟩⟩
  have mem : ∀ a : k, y₁ - a • y₀ ∈ matrixDef_200 E := fun a => sub_mem hy₁ (Submodule.smul_mem _ _ hy₀)
  have ne : ∀ a : k, y₁ - a • y₀ ≠ 0 := fun a => by
    rw [core_arithmetic_ne_lem_40 sumDef_200]
    exact mul_ne_zero sumDef_200 fun h => hg (by rw [sub_eq_zero.1 h]; exact isAlgebraic_algebraMap a)
  have combinatoricsGraphDef_40 := core_arithmetic_eq_lem_4798 hy₀ hy₁ sumDef_200 matrix_linear_prop_lem_1800 hαβ
  have MatrixLinearSizeNs := core_arithmetic_prop_of_deg_lem (ne α) combinatoricsGraphDef_40 hpos
  have matrix_linear_mem_lem_1776 : y₁ - β • y₀ ≠ 0 := fun h => MatrixLinearSizeNs (by rw [h, zero_div]; exact isAlgebraic_zero)
  refine ⟨mem α, mem β, ne α, combinatoricsGraphDef_40, fun P hP => ⟨core_arithmetic_ne_zero_lem_290 (hτ P hP) (IsAbsExistsPred204 P hP).1 (IsAbsExistsPred204 P hP).2 α,
    core_arithmetic_ne_zero_lem_290 (hτ P hP) (IsAbsExistsPred204 P hP).1 (IsAbsExistsPred204 P hP).2 β, core_arithmetic_eq_lem_22534 (hτ P hP) (IsAbsExistsPred204 P hP).1 (IsAbsExistsPred204 P hP).2 hα1 hαβ⟩,
    fun P => ?_, ?_, MatrixLinearSizeNs⟩
  · have convexMeasureDef_642 := core_arithmetic_le_lem_4808 hy₀ sumDef_200 matrix_linear_prop_lem_1800 hg (hT α hα) P
    have l1 := core_arithmetic_le_lem_4808 hy₀ sumDef_200 matrix_linear_prop_lem_1800 hg (hT β hβ) P
    have m0 := (artin_galois_iff_lem_798 (ne α)).1 (mem α) P
    have m1 := (artin_galois_iff_lem_798 matrix_linear_mem_lem_1776).1 (mem β) P
    rw [sum_prod_ne_zero_lem_10 (ne α) matrix_linear_mem_lem_1776, abs_le]
    constructor <;> omega
  · rw [core_arithmetic_eq_lem_6764 (mem α) (mem β) (ne α) matrix_linear_mem_lem_1776 combinatoricsGraphDef_40, map_add, deriv_deg_le_of_mvpoly_poly_lem, zero_add]

end Arithmetic2.CoreArithmeticNs50.CoreArithmeticNs1530
