import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.MatrixLinear.MatrixLinearNs1886Fin

set_option autoImplicit false

theorem ProjectiveVarieties.matrix_linear_eq_lem_6026 : ProjectiveVarieties.CoreArithmeticNs14 → ProjectiveVarieties.CoreArithmeticStruct16 → ProjectiveVarieties.ValStruct42 → ProjectiveVarieties.IsArtinGaloisEqPred2126 → ProjectiveVarieties.IsArtinGaloisMemPred12 → ProjectiveVarieties.ComplexAnalyticNs154 := by
  intro _ _ ha fn polynomial_rings_eq_lem_2330 k L _ _ _ _ B _ fg σ _ _ D m g hD hg
  refine ProjectiveVarieties.MatrixLinearNs1886.artin_galois_prop_lem_1672 B fg (fn k L B fg) g fun _ _ _ => ha (integralClosure B L) L g fun O val_iff_lem_160 h => ?_
  obtain ⟨u, h1, h2⟩ := hg O ⟨val_iff_lem_160, (ProjectiveVarieties.MatrixLinearNs1886.core_arithmetic_eq_lem_236 B 0 (fun _ _ => isIntegral_zero) O h).1⟩
  have j : MatrixLinearNs2160.MatrixLinearNs718.J.IsDerivExistsPred14 D u ∈ O := by
    rw [MatrixLinearNs2160.MatrixLinearNs718.J.IsDerivExistsPred14, Matrix.det_apply']
    exact sum_mem fun τ _ => mul_mem (intCast_mem O _) (prod_mem fun i _ =>
      (ProjectiveVarieties.MatrixLinearNs1886.core_arithmetic_eq_lem_236 B (D (τ i)) (polynomial_rings_eq_lem_2330 k L B fg _ (hD _)) O h).2 _ (h1 i))
  rw [one_mul] at h2
  exact (O.valuation_le_one_iff g).1 (h2.trans (pow_le_one' ((O.valuation_le_one_iff _).2 j) m))
