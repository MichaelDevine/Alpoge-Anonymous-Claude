module
public import Proofs.CoreArithmetic.CurveReductionDeriv26
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs2982
public import Proofs.CoreArithmetic.CurveReductionDerivEq402

@[expose] public section

noncomputable section
namespace Arithmetic2.CurveReduction
open Polynomial WittSubspaceCarryNs
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (WittSubspaceCarryNs p k) A] [CharP K p] {M : CoreArithmeticNs3300 p k K A} {x y : A} {G : (WittSubspaceCarryNs p k)[X][Y]}

theorem deriv_eq_lem_512 (hG : aevalAeval x y G = 0) {φ : M.Lift} (hφ : φ.IsAbsPropPred x = 0)
    (Q : (WittSubspaceCarryNs p k)[X][Y]) :
    aevalAeval (M.red x) (M.red y) (derivative (coeff_nat_deg_mem_lem G)) ^ p * φ.IsAbsPropPred (aevalAeval x y Q) =
      aevalAeval (M.red x) (M.red y) (derivDef_26 G Q) := by
  have hx : φ.hom x = witt_teichmuller_prop_lem_4 (M.red x) := by
    rw [witt_surj_eq_lem hφ, φ.prop_fld_722]
  have key : ∀ P : (WittSubspaceCarryNs p k)[X][Y], φ.IsAbsPropPred (aevalAeval x y P) =
      aevalAeval (M.red x) (M.red y) (derivDef_44 P) +
        aevalAeval (M.red x) (M.red y) (derivative (coeff_nat_deg_mem_lem P)) ^ p * φ.IsAbsPropPred y := by
    intro P
    rw [CoreArithmeticNs3270.IsAbsPropPred, φ.core_arithmetic_eq_lem_24336, hx, deriv_eq_lem_818, φ.prop_fld_722]
    rfl
  have h0 := key G
  rw [hG, CoreArithmeticNs3270.IsAbsPropPred, map_zero, witt_coeff_eq_zero_lem_4] at h0
  rw [key Q, derivDef_26, map_sub, map_mul, map_mul, map_pow, map_pow]
  linear_combination -(aevalAeval (M.red x) (M.red y) (derivative (coeff_nat_deg_mem_lem Q))) ^ p * h0

theorem core_arithmetic_eq_lem_8254 {d : Derivation k K K} (hd : d M.ArtinGaloisStruct12 = 1) (hx : d (M.red x) ≠ 0)
    (hG : aevalAeval x y G = 0)
    {x' : A} {num den : (WittSubspaceCarryNs p k)[X][Y]} (h : x' * aevalAeval x y den = aevalAeval x y num) {ψ : M.Lift}
    (hψ : ψ.IsAbsPropPred x' = 0) :
    ψ.IsAbsPropPred x * aevalAeval (M.red x) (M.red y) (polynomial_rings_eq_lem_1032 (coeff_nat_deg_mem_lem G) (coeff_nat_deg_mem_lem den) (coeff_nat_deg_mem_lem num)) ^ p =
      -aevalAeval (M.red x) (M.red y) (coreArithmeticDef_982 G num den) := by
  obtain ⟨φ, hφ⟩ := M.core_arithmetic_eq_zero_lem_650 hx
  have h_mem_hyp_3442 : aevalAeval (M.red x) (M.red y) (coeff_nat_deg_mem_lem G) = 0 := by
    rw [← M.core_arithmetic_eq_lem_23876, hG, map_zero]
  have e1 := deriv_eq_lem_512 hG hφ num
  have e2 := deriv_eq_lem_512 hG hφ den
  have matrix_linear_eq_lem_9940 := φ.core_arithmetic_eq_lem_7814 x' (aevalAeval x y den)
  rw [h, M.core_arithmetic_eq_lem_23876] at matrix_linear_eq_lem_9940
  have matrix_linear_eq_lem_662 : M.red x' * aevalAeval (M.red x) (M.red y) (coeff_nat_deg_mem_lem den) =
      aevalAeval (M.red x) (M.red y) (coeff_nat_deg_mem_lem num) := by
    rw [← M.core_arithmetic_eq_lem_23876, ← M.core_arithmetic_eq_lem_23876, ← map_mul, h]
  have matrix_linear_eq_lem_8308 := M.core_arithmetic_eq_lem_24600 hd φ ψ x
  have core_arithmetic_eq_lem_18972 := M.core_arithmetic_eq_lem_24600 hd φ ψ x'
  rw [hφ, sub_zero] at matrix_linear_eq_lem_8308
  rw [hψ] at core_arithmetic_eq_lem_18972
  set g := aevalAeval (M.red x) (M.red y) (derivative (coeff_nat_deg_mem_lem G))
  set CoreArithmeticNs3878 := aevalAeval (M.red x) (M.red y) (coeff_nat_deg_mem_lem den)
  set MatrixLinearNs1586 := aevalAeval (M.red x) (M.red y) (coeff_nat_deg_mem_lem num)
  set ξ := M.red x'
  have hl : d MatrixLinearNs1586 = ξ * d CoreArithmeticNs3878 + CoreArithmeticNs3878 * d ξ := by
    rw [← matrix_linear_eq_lem_662, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hn := deriv_eq_lem_636 d h_mem_hyp_3442 (coeff_nat_deg_mem_lem num)
  have hd' := deriv_eq_lem_636 d h_mem_hyp_3442 (coeff_nat_deg_mem_lem den)
  have h_eq_hyp_5750 : aevalAeval (M.red x) (M.red y) (polynomial_rings_eq_lem_1032 (coeff_nat_deg_mem_lem G) (coeff_nat_deg_mem_lem den) (coeff_nat_deg_mem_lem num)) *
      d (M.red x) = g * CoreArithmeticNs3878 ^ 2 * d ξ := by
    simp only [polynomial_rings_eq_lem_1032, map_sub, map_mul]
    linear_combination CoreArithmeticNs3878 * hn - MatrixLinearNs1586 * hd' + g * CoreArithmeticNs3878 * hl + g * d CoreArithmeticNs3878 * matrix_linear_eq_lem_662
  have h_eq_hyp_5112 := congrArg (· ^ p) h_eq_hyp_5750
  have h_eq_hyp_892 := congrArg (· ^ p) matrix_linear_eq_lem_662
  rw [coreArithmeticDef_982, map_sub, map_mul, map_mul, map_pow, map_pow]
  linear_combination
    (aevalAeval (M.red x) (M.red y) (polynomial_rings_eq_lem_1032 (coeff_nat_deg_mem_lem G) (coeff_nat_deg_mem_lem den) (coeff_nat_deg_mem_lem num))) ^ p * matrix_linear_eq_lem_8308
      + (ψ.IsAbsPropPred M.coord - φ.IsAbsPropPred M.coord) * h_eq_hyp_5112 - g ^ p * CoreArithmeticNs3878 ^ p * CoreArithmeticNs3878 ^ p * core_arithmetic_eq_lem_18972 - CoreArithmeticNs3878 ^ p * e1
      + MatrixLinearNs1586 ^ p * e2 + g ^ p * CoreArithmeticNs3878 ^ p * matrix_linear_eq_lem_9940 + g ^ p * φ.IsAbsPropPred (aevalAeval x y den) * h_eq_hyp_892

end Arithmetic2.CurveReduction
