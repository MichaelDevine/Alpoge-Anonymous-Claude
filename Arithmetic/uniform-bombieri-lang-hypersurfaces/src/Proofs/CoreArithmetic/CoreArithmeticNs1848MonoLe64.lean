import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticNs1656
import Proofs.CoreArithmetic.CoreArithmeticNs1714CoreArithmeticEq

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
open Arithmetic2.E Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714

namespace CoreArithmeticNs1656

theorem mono_le_lem_64 : Monotone coreArithmeticDef_936 := fun _ _ h => ack_le_ack (by omega) (by omega)

theorem core_arithmetic_le_lem_1714 (b : ℕ) : coreArithmeticDef_2840 b ≤ coreArithmeticDef_936 b := ack_le_ack (by omega) le_rfl

end CoreArithmeticNs1656

open CoreArithmeticNs1656 in
theorem core_arithmetic_eq_lem_20062 : IsComputableEqPred30 → CoreArithmeticNs1656 := by
  intro weak
  obtain ⟨h₀, hc⟩ := core_arithmetic_le_lem_3196 constantZero blockSize core_arithmetic_eq_lem_1372 core_arithmetic_prop_lem_326
  have hA := core_arithmetic_le_lem_2058
  generalize baseBound constantZero blockSize = G at h₀ hc hA
  have core_arithmetic_eq_lem_13418 : CoreArithmeticNs3494 (jump^[4] G) WittSubspaceNs958 := fun _ h => core_arithmetic_eq_lem_9220 core_arithmetic_eq_lem_14566 _ _ ⟨h₀, h⟩ hc
  have artin_galois_iff_of_mvpoly_poly_lem_72 := core_arithmetic_prop_lem_3522 core_arithmetic_eq_lem_13762 core_arithmetic_prop_lem_884 (h₀.abs_le_lem_2052 4) (core_arithmetic_eq_lem_1850 core_arithmetic_eq_lem_13418)
  have h₈ := (h₀.abs_le_lem_2052 4).abs_le_lem_2052 4
  obtain ⟨hC, hle, -⟩ := core_arithmetic_prop_lem_962.tac_step_30 core_arithmetic_prop_lem_884.mono _ h₈
  refine ⟨⟨mono_le_lem_64, fun b => (hC.2 b).trans (hA b)⟩, fun G' h => weak.2.2 G' fun b =>
    (core_arithmetic_le_lem_1714 b).trans (h b), fun G' h => artin_galois_iff_of_mvpoly_poly_lem_72 G' fun b => ((hle b).trans (hA b)).trans (h b),
    fun G' h => core_arithmetic_eq_lem_8364 core_arithmetic_eq_lem_13762 core_arithmetic_prop_lem_884 core_arithmetic_prop_lem_962 h₈ artin_galois_iff_of_mvpoly_poly_lem_72 G' fun b => (hA b).trans (h b)⟩

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
