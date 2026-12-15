import Proofs.CoreArithmetic.CoreArithmeticNs3284CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs2256CoreArithmetic2498
import Proofs.CoreArithmetic.PolynomialRingsNs1904CoreArithmeticLt

namespace Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs2256

open Arithmetic2.AbelianHeights Arithmetic2.AbelianHeights.PolynomialRingsNs1904 Arithmetic2.AbelianHeights.CoreArithmeticNs58 Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256

def coreArithmeticDef_1314 (t : ℕ) : ℕ := 2 * sumDef_410 (sumDef_392 IsLogAbsLePred) t

theorem core_arithmetic_eq_lem_872 : IsPolynomialRingsExistsPred398 coreArithmeticDef_1314 coreArithmeticDef_2010 := by
  intro g hg
  obtain ⟨h₀, h⟩ := (computable_eq_lem_66 CoreArithmeticNs3284.core_arithmetic_eq_lem_24628 PolynomialRingsNs10.artin_galois_eq_lem_1552).1 g hg
  refine ⟨h₀, fun M hM hd => ?_⟩
  obtain ⟨𝒞, hθ, hs, hS⟩ := h M hM hd
  have le : coreArithmeticDef_2678 g M ≤ coreArithmeticDef_1314 (g + M) := Nat.le_mul_of_pos_left _ two_pos
  exact ⟨𝒞, _, le, hθ, linear_recurrence_prop_lem_166 le hs, hS⟩

def coreArithmeticDef_248 : ℕ → ℕ → ℕ := coreArithmeticDef_2498 coreArithmeticDef_2010

def coreArithmeticDef_300 : ℕ → ℕ → ℕ → ℕ → ℕ := coreArithmeticDef_2018 coreArithmeticDef_1314 matrixLinearDef_1368 (jump (jump matrixLinearDef_1368))

theorem core_arithmetic_eq_lem_22082 : IsLogHeightDiscrFinrankLePred2 coreArithmeticDef_248 coreArithmeticDef_300 :=
  have l := (CoreArithmeticNs3284.core_arithmetic_eq_lem_14920.2.2.2.2 _ fun _ => le_rfl).2.1
  core_arithmetic_prop_lem_566 l.2.2.2.2.1 l.2.2.1 (CoreArithmeticNs3284.core_arithmetic_eq_lem_4258 CoreArithmeticNs3284.core_arithmetic_eq_lem_14920.2.1 _ fun _ => le_rfl) core_arithmetic_eq_lem_872

theorem core_arithmetic_eq_lem_4180 : IsComputableExistsPred2 :=
  computable_eq_lem_832 (core_arithmetic_prop_lem_1730 CoreArithmeticNs3284.core_arithmetic_eq_lem_24628 PolynomialRingsNs10.artin_galois_eq_lem_1552)

end Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs2256
