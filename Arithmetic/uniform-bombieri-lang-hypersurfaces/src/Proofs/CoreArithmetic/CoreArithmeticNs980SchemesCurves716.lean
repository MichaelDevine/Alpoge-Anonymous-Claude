module
public import Proofs.CoreArithmetic.CoreArithmeticNs980CoreArithmetic200
import Proofs.CombinatoricsGraph.CoreArithmeticNs144SumMem2000

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs980

open Arithmetic2.V Arithmetic2.V.CoreArithmeticNs144 Arithmetic2.V.MatrixLinearNs768

private def schemesCurvesDef_716 {M : Type} [Field M] [CharZero M] {s : ℕ} (D : Fin s → Derivation ℚ M M) (τ : Fin s → M)
    (b : Fin s) : Derivation ℚ M M :=
  ∑ a, ((Matrix.of fun a i => D a (τ i) / τ i).adjugate b a / abelianHeightsDef_608 D τ) • D a

private theorem core_arithmetic_eq_lem_20846 {M : Type} [Field M] [CharZero M] {s : ℕ} (D : Fin s → Derivation ℚ M M)
    (τ : Fin s → M) (b : Fin s) (f : M) : schemesCurvesDef_716 D τ b f / f = coreArithmeticDef_200 D τ b f :=
  matrix_sum_eq_lem_156 D τ b f

private theorem core_arithmetic_iff_lem_884 {M : Type} [Field M] [CharZero M] (O : ValuationSubring M) (strict : Prop) {s : ℕ}
    (D : Fin s → Derivation ℚ M M) (τ : Fin s → M) (b : Fin s) (f : M) :
    IsValLePred16 O strict (coreArithmeticDef_200 D τ b f) f ↔ IsValLePred10 O strict (schemesCurvesDef_716 D τ b) f := by
  unfold IsValLePred16 IsValLePred10
  rw [core_arithmetic_eq_lem_20846]

theorem core_arithmetic_eq_lem_1702 : CoreArithmeticNs3070 := by
  intro G hG E _ O g s γ _ c D τ b hq hc _ strict hf x hx hxs
  have h := hG E O g γ c hq hc strict (schemesCurvesDef_716 D τ b)
    (fun f hf' matrix_eq_lem_1888 => (core_arithmetic_iff_lem_884 O strict D τ b f).1 (hf f hf' matrix_eq_lem_1888)) x hx hxs
  exact (core_arithmetic_iff_lem_884 O strict D τ b x).2 h

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs980
