import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmetic1590
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearEqPart10

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K CoreArithmeticNs1168.K.PolynomialRingsNs1402 Matrix

variable {g h k j n r s t t' : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ} {x z : V (Fin h)}
  {B B' : V (Fin h) → V (Fin h) → ℝ} {F G : V (Fin h) → ℂ} {v w : V (Fin h) →ₗ[ℝ] V (Fin h)}

namespace CoreArithmeticNs76

theorem mono {R' : Subring ℂ} (b : CoreArithmeticNs76 r W κ R) (le : R ≤ R') : CoreArithmeticNs76 r W κ R' :=
  ⟨le b.1, fun t => le (b.2.1 t), fun a => have ⟨h₀, h₁, j, h₂, h₃⟩ := b.2.2 a
    ⟨h₀, fun i => le (h₁ i), j, h₂, le h₃⟩⟩

theorem core_arithmetic_mem_lem_192 (b : CoreArithmeticNs76 r W κ R) (hx : IsRat x) (hz : IsRat z) (t : ℤ) : ex (t * sym x z) ∈ R := by
  obtain ⟨q, e⟩ := matrix_linear_eq_lem_7506 hx hz
  simpa [e] using b.2.1 (t * q)

theorem core_arithmetic_mem_lem_138 (b : CoreArithmeticNs76 r W κ R) (hx : IsRat x) : κ * CoreArithmeticNs1748 W x ∈ R := by
  obtain ⟨a, rfl⟩ := matrix_linear_exists_lem_1302 hx
  obtain ⟨-, -, c, -⟩ := b.2.2 a
  simpa using (b.2.2 (a - PolynomialRingsNs410.polynomialRingsDef_1072 c)).2.1 c

theorem artin_galois_ne_zero_lem (b : CoreArithmeticNs76 r W κ R) (hx : IsRat x) : ∃ l, ∃ u ∈ R, u * (κ * CoreArithmeticNs1748 W (x + core_arithmetic_eq_lem_118 r l)) = 1 := by
  obtain ⟨a, rfl⟩ := matrix_linear_exists_lem_1302 hx
  obtain ⟨-, -, c, h₀, h₁⟩ := b.2.2 a
  refine ⟨up c, _, h₁, ?_⟩
  rw [core_arithmetic_eq_lem_118, ← witt_eq_of_prime_lem_20, ← core_arithmetic_lt_lem_436, ← matrix_linear_eq_zero_lem_906]
  exact div_mul_cancel₀ _ h₀

theorem core_arithmetic_mem_lem_1186 (b : CoreArithmeticNs76 r W κ R) (k₀ : k ≠ 0) (hx : IsRat x) (l) :
    coreArithmeticDef_1590 W κ k x l ∈ R := by
  have u : IsRat (core_arithmetic_eq_lem_118 k l) := matrix_linear_eq_lem_12716 (matrix_linear_eq_lem_1662 l) k₀
  rw [coreArithmeticDef_1590, mvpoly_poly_eq_lem_4, mul_left_comm]
  exact R.mul_mem (by simpa using b.core_arithmetic_mem_lem_192 u hx 1) (b.core_arithmetic_mem_lem_138 (matrix_linear_eq_lem_1376 hx u))

theorem core_arithmetic_eq_lem_278 (b : CoreArithmeticNs76 r W κ R) (hW : MatrixLinearNs1282 W) (k₀ : k ≠ 0) (l) : ∃ u ∈ R, ∃ c : MatrixLinearNs1568 (Fin h) k,
    ∀ z, coreArithmeticDef_1590 W κ k z l = u * coreArithmeticDef_1590 W κ k z (up c) := by
  have := NeZero.mk k₀
  obtain ⟨c, hc⟩ := zmodZmodDef (m := k) l
  obtain ⟨m, hm⟩ := hc 0
  rw [show up (0 : MatrixLinearNs1568 (Fin h) k) = 0 by ext <;> simp [up], zero_add, zero_add] at hm
  have e₁ : core_arithmetic_eq_lem_118 k l = IsConvexMeasureExistsPred2 c + polynomial_rings_ne_zero_of_matrix_abs_lem m := by
    rw [core_arithmetic_eq_lem_118, hm, matrix_linear_lt_lem_124, matrix_linear_eq_zero_lem_1018, smul_add, witt_eq_of_prime_lem_20, Int.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 k₀)]
  have e₂ := core_arithmetic_eq_of_matrix_lem_796 1 (IsConvexMeasureExistsPred2 c) (polynomial_rings_ne_zero_of_matrix_abs_lem m) (CoreArithmeticNs1748 W)
  rw [hW.complex_analytic_eq_lem_544, sum_mem_lem_46, ← artin_galois_ne_zero_lem_124, ← inv_smul_eq_iff₀ (torus_fourier_ne_zero_lem_4 _)] at e₂
  refine ⟨_, R.mul_mem (b.core_arithmetic_mem_lem_192 (matrix_linear_eq_lem_1662 m) (matrix_linear_exists_lem_354 c) (-1)) (b.2.1 (m.1 ⬝ᵥ m.2 : ℤ)), c, fun z => ?_⟩
  rw [coreArithmeticDef_1590, coreArithmeticDef_1590, e₁, ← e₂, core_arithmetic_eq_lem_118, ← witt_eq_of_prime_lem_20]
  simp only [Pi.smul_apply, smul_eq_mul, ex, ← Complex.exp_neg]
  push_cast
  ring_nf

end CoreArithmeticNs76

end CoreArithmeticNs2522
