import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.MatrixLinear.HCoreArithmeticNs158

namespace PolynomialRingsNs922.H

open NumberField ArtinGaloisNs790 SchemesCurvesNs36 Matrix Complex
open CoreArithmeticNs1168.K (V MatrixLinearNs1568 MatrixLinearNs1282 CoreArithmeticNs1748 mvpoly_poly_eq_lem_4 IsConvexMeasureExistsPred2 polynomial_rings_ne_zero_of_matrix_abs_lem sym convex_measure_exists_lem_240 suppCoeffDef ex ComplexAnalyticNs154)

theorem core_arithmetic_exists_of_computable_lem_2 {Φ : ℕ → ℕ} (h : Computable Φ) : ∃ Ψ, CoreArithmeticNs158 Ψ ∧ ∀ m n, m ≤ n → Φ m ≤ Ψ n := by
  let Ψ (n : ℕ) : ℕ := Nat.rec (Φ 0 + 1) (fun n x => x + Φ (n + 1) + 1) n
  have s (n) : Ψ (n + 1) = Ψ n + Φ (n + 1) + 1 := rfl
  have m : Monotone Ψ := monotone_nat_of_le_succ fun n => by rw [s]; omega
  refine ⟨Ψ, ⟨Computable.nat_rec .id (.const _) (h := fun _ x => x.2 + Φ (x.1 + 1) + 1)
    (show Computable fun y : ℕ × ℕ × ℕ => y.2.2 + Φ (y.2.1 + 1) + 1 by fun_prop), m, fun n => ?_⟩,
    fun a n e => le_trans ?_ (m e)⟩
  · induction n with
    | zero => exact Nat.succ_pos _
    | succ n ih => rw [s]; omega
  · cases a
    · exact Nat.le_succ _
    · rw [s]; omega

end PolynomialRingsNs922.H
