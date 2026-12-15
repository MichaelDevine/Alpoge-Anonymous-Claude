import Proofs.CoreArithmetic.GeneratedCotangentCoreArithmetic1868
import Proofs.CoreArithmetic.VojtaEffectiveCoreArithmetic2072

namespace Arithmetic2.CoreArithmeticNs1306.GeneratedCotangent

open Arithmetic2 Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.VojtaEffective Corollaries.GeneratedCotangent

private theorem core_arithmetic_eq_lem_7816 (m n : ℕ) (H : ℕ → ℕ) (b : ℕ) :
    Arithmetic2.V.EffectiveForm.jump^[m] (Arithmetic2.V.EffectiveForm.jump^[n] H) b = Arithmetic2.V.EffectiveForm.jump^[m + n] H b :=
  congrFun (Function.iterate_add_apply Arithmetic2.V.EffectiveForm.jump m n H).symm b

private theorem core_arithmetic_le_lem_2838 : CoreArithmeticNs3170 (baseBound E.constantZero blockSize) :=
  (core_arithmetic_le_lem_3196 E.constantZero blockSize core_arithmetic_eq_lem_1372 core_arithmetic_prop_lem_326).1

private theorem core_arithmetic_prop_lem_3184 {n : ℕ} (G' : ℕ → ℕ) (h : ∀ b, Arithmetic2.V.EffectiveForm.jump^[3 + n] (baseBound E.constantZero blockSize) b ≤ G' b) :
    PolynomialRingsNs10.CoreArithmeticNs134 G' :=
  core_arithmetic_eq_lem_17696 (Arithmetic2.V.EffectiveForm.jump^[n] (baseBound E.constantZero blockSize)) G' ⟨core_arithmetic_le_lem_2838.abs_le_lem_2052 n, fun b => (core_arithmetic_eq_lem_7816 3 n _ b).trans_le (h b)⟩

theorem core_arithmetic_eq_lem_7556 : CoreArithmeticNs3494 vojtaConst PolynomialRingsNs10.CoreArithmeticNs134 :=
  fun G' h => core_arithmetic_prop_lem_3184 (n := 4) G' h

private theorem core_arithmetic_prop_lem_1578 (G' : ℕ → ℕ) (h : ∀ b, vojtaConst b ≤ G' b) :
    Lift (Arithmetic2.V.EffectiveForm.jump^[6] (baseBound E.constantZero blockSize)) G' :=
  CoreArithmeticNs78.lift (i := 0) ⟨core_arithmetic_le_lem_2838.abs_le_lem_2052 6, fun b => (core_arithmetic_eq_lem_7816 (0 + 1) 6 _ b).trans_le (h b)⟩

theorem core_arithmetic_eq_lem_25260 : CoreArithmeticNs3494 vojtaConst Field.IsMvpolyPolyExistsPred206 :=
  fun G' h => Field.artin_galois_mem_lem_264 _ G' (core_arithmetic_prop_lem_1578 G' h) (core_arithmetic_prop_lem_3184 (n := 3) _ fun b => le_of_eq rfl)

theorem core_arithmetic_eq_lem_12002 : CoreArithmeticNs3494 vojtaConst Field.IsPolynomialRingsExistsPred480 :=
  fun G' h => Field.coeff_eq_lem_964 _ G' (core_arithmetic_prop_lem_1578 G' h) (core_arithmetic_prop_lem_3184 (n := 3) _ fun b => le_of_eq rfl)

theorem core_arithmetic_eq_lem_1272 : CoreArithmeticNs78 4 vojtaConst (Arithmetic2.V.EffectiveForm.jump^[4] vojtaConst) :=
  ⟨core_arithmetic_eq_lem_9540, fun _ => le_rfl⟩

theorem core_arithmetic_prop_lem_486 :
    IsMvpolyPolyLePred24 (Arithmetic2.V.EffectiveForm.jump^[4] vojtaConst) (wittSubspaceDef_390 (Arithmetic2.V.EffectiveForm.jump^[4] vojtaConst)) :=
  core_arithmetic_prop_lem_1868 core_arithmetic_eq_lem_1272 core_arithmetic_eq_lem_7556 Field.mvpoly_poly_prime_eq_lem
    Field.polynomial_rings_eq_lem_4634 (Field.matrix_linear_eq_lem_8642 MatrixLinearNs2526.core_arithmetic_eq_lem_3742 MatrixLinearNs2526.artin_galois_eq_lem_1400)
    core_arithmetic_eq_lem_25260 core_arithmetic_eq_lem_12002 Arithmetic2.VojtaEffective.core_arithmetic_eq_lem_15724

theorem core_arithmetic_prop_lem_862 : IsMvpolyPolyLogHeightEqZeroPred (wittSubspaceDef_390 (Arithmetic2.V.EffectiveForm.jump^[4] vojtaConst)) :=
  core_arithmetic_prop_lem_504 (G' := Arithmetic2.V.EffectiveForm.jump^[4] vojtaConst) core_arithmetic_eq_lem_1272 core_arithmetic_eq_lem_7556
    Field.polynomial_rings_eq_lem_4634 Arithmetic2.VojtaEffective.core_arithmetic_eq_lem_15724

theorem computable_prop_lem_38 :
    Computable (Arithmetic2.V.EffectiveForm.jump^[4] vojtaConst) ∧ Computable₂ (wittSubspaceDef_390 (Arithmetic2.V.EffectiveForm.jump^[4] vojtaConst)) :=
  ⟨computable_prop_lem_100 linear_recurrence_eq_lem_118 Arithmetic2.VojtaEffective.computable_eq_lem_632.1 4,
    computable_eq_lem_654 (computable_prop_lem_100 linear_recurrence_eq_lem_118 Arithmetic2.VojtaEffective.computable_eq_lem_632.1 4)⟩

theorem core_arithmetic_eq_lem_6364 : MvpolyPolyFinrankStruct28 :=
  artin_galois_prop_lem_958 _ _ core_arithmetic_prop_lem_486

theorem core_arithmetic_eq_lem_10252 : MvpolyPolyFinrankStruct36 :=
  artin_galois_eq_lem_2430 _ core_arithmetic_prop_lem_862

end Arithmetic2.CoreArithmeticNs1306.GeneratedCotangent
