module
public import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticEq
public import Proofs.CoreArithmetic.MatrixLinearNs2526CoreArithmeticEq
public import Proofs.PolynomialRings.FieldJacobianPolynomialRingsMvpoly
public import Proofs.ArtinGalois.FieldMvpolyPolyIdeal
public import Proofs.PolynomialRings.FieldMatrixDetDeriv

@[expose] public section

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
open Arithmetic2.V.EffectiveForm

namespace CoreArithmeticNs2904

private theorem core_arithmetic_le_lem_508 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) :
    (jump^[3] G)^[99] b ≤ jump^[8] G b := by
  have h := (hG.abs_le_lem_2052 3).core_arithmetic_le_lem_926 (i := 1) (by norm_num) b
  rw [pow_one, ← Function.iterate_succ_apply' jump 3 G] at h
  exact h.trans (hG.core_arithmetic_le_lem_2706 4 4 b)

end CoreArithmeticNs2904

theorem core_arithmetic_eq_lem_25790 (size : IsCoreArithmeticEqPred2182) : CoreArithmeticNs2904 := by
  intro G hG h_eq_hyp_5490 G' hG'
  exact Field.polynomial_rings_eq_lem_2990 Arithmetic2.V.MatrixLinearNs2526.core_arithmetic_eq_lem_3742 Field.mvpoly_poly_prime_eq_lem Field.polynomial_rings_eq_lem_4634 (jump^[3] G) G'
    ⟨hG.abs_le_lem_2052 3, fun b => (CoreArithmeticNs2904.core_arithmetic_le_lem_508 hG b).trans (hG' b)⟩
    (size G hG h_eq_hyp_5490 _ fun _ => le_rfl)

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
