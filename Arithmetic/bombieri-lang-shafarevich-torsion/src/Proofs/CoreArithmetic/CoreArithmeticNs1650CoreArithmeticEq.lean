import Proofs.PolynomialRings.PolynomialRingsNs410PolynomialRingsStruct384
import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatId
import Proofs.SchemesCurves.SchemesCurvesNs536ComputableEq1182
import Proofs.CoreArithmetic.CoreArithmeticNs880Null

open Module Matrix CoreArithmeticNs1168.K PolynomialRingsNs410
open ArtinGaloisNs790
open scoped InnerProductSpace
noncomputable section
namespace CoreArithmeticNs1650

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : AlgClosureLoc10} [NumberField M] {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers}

theorem core_arithmetic_eq_of_matrix_lem_214 {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (b : MatrixLinearNs1568 (Fin g) 8) (h : Ω.IsSymm) :
    CoreArithmeticNs880.null Ω b = ex ((polynomialRingsDef_1072 b).1 ⬝ᵥ (polynomialRingsDef_1072 b).2 : ℚ) * CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (polynomialRingsDef_1072 b)) := by
  obtain ⟨x, hx⟩ : ∃ x : Fin g → ℂ, x = fun i => (b.1 i : ℂ) / 8 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin g → ℂ, y = fun i => (b.2 i : ℂ) / 8 := ⟨_, rfl⟩
  have a₁ : artinGaloisDef_132 (linear_recurrence_eq_of_computable_lem (polynomialRingsDef_1072 b)).1 = x := funext fun i => by simp [hx, artinGaloisDef_132, linear_recurrence_eq_of_computable_lem, polynomialRingsDef_1072]
  have a₂ : artinGaloisDef_132 (linear_recurrence_eq_of_computable_lem (polynomialRingsDef_1072 b)).2 = y := funext fun i => by simp [hy, artinGaloisDef_132, linear_recurrence_eq_of_computable_lem, polynomialRingsDef_1072]
  have a₃ : (((polynomialRingsDef_1072 b).1 ⬝ᵥ (polynomialRingsDef_1072 b).2 : ℚ) : ℂ) = x ⬝ᵥ y := by simp [hx, hy, polynomialRingsDef_1072, dotProduct]
  rw [CoreArithmeticNs1748, CoreArithmeticNs1168.K.matrixLinearDef_20, convex_measure_exists_lem_240, a₁, a₂, a₃, ← mul_assoc, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  obtain ⟨z, hz⟩ : ∃ z : Fin g → ℂ, z = fun i => (l i : ℂ) := ⟨_, rfl⟩
  have c₁ : (fun i => l i + (b.1 i : ℂ) / 8) = z + x := by rw [hx, hz]; rfl
  have c₂ : (fun i => (b.2 i : ℂ) / 4) = 2 • y := funext fun i => by
    simp only [hy, Pi.smul_apply, nsmul_eq_mul]
    push_cast
    ring
  have c₃ : x ⬝ᵥ Ω *ᵥ z = z ⬝ᵥ Ω *ᵥ x := by rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]
  rw [c₁, c₂, ← hz, ex, ex, ex, ← Complex.exp_add, ← Complex.exp_add]
  simp only [two_smul, mulVec_add, dotProduct_add, add_dotProduct, c₃]
  congr 1
  ring

end CoreArithmeticNs1650

end
