module

public import Proofs.ConvexMeasure.MatrixLinearNs370SplitNatDeg16Part2
import Proofs.MatrixLinear.PolynomialRingsNs1494CoreArithmetic12Part2
import Proofs.CoreArithmetic.PolynomialRingsNs1494CoreArithmeticEqPart2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370

variable {k : Type} [Field k] [DecidableEq k] {ι : Type}
def coeffSumDef_16 (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) : k[X] :=
  ∑ i ∈ Finset.range (D + 1),
    C (q.coeff i) * (C (γ 0 0) * X + C (γ 0 1)) ^ i * (C (γ 1 0) * X + C (γ 1 1)) ^ (D - i)
omit [DecidableEq k] in
private theorem coprime_eq_lem_56 (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) :
    coeffSumDef_16 γ D q = PolynomialRingsNs1494.core_arithmetic_prop_lem_12 γ D q := by
  simp only [coeffSumDef_16, PolynomialRingsNs1494.core_arithmetic_prop_lem_12, PolynomialRingsNs1494.coeff_sum_mem_lem_34, algebraMap_eq]
theorem coprime_eq_lem_6 (γ : GL (Fin 2) k) (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k)
    {f g : k[X]}
    (h : IsCoprime f g) : IsCoprime (coeffSumDef_16 γ (natDegDef_16 f g) f) (coeffSumDef_16 γ (natDegDef_16 f g) g) ∧
      sumDef_72 a N b l (coeffSumDef_16 γ (natDegDef_16 f g) f) (coeffSumDef_16 γ (natDegDef_16 f g) g) =
        sumDef_72 a N (fun v => γ • b v) l f g ∧
      ∀ s, coeffDef_78 (coeffSumDef_16 γ (natDegDef_16 f g) f) (coeffSumDef_16 γ (natDegDef_16 f g) g) s =
        coeffDef_78 f g (γ • s) := by
  simp only [coprime_eq_lem_56]
  exact ⟨PolynomialRingsNs1494.coprime_prop_of_prime_lem_2 γ h,
    by simp only [sumDef_72, PolynomialRingsNs1494.matrix_linear_eq_of_coprime_lem_14 γ h, PolynomialRingsNs1494.matrix_linear_eq_of_coprime_lem_8 γ _ _ _ h],
    PolynomialRingsNs1494.matrix_linear_eq_of_coprime_lem_10 γ h⟩
theorem coprime_eq_lem_26 (γ : GL (Fin 2) k) (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k)
    {f g : k[X]}
    (h : IsCoprime f g) :
    IsCoprime (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) ∧
      sumDef_72 a N b (fun v => γ • l v) (C (γ 1 0) * g + C (γ 1 1) * f)
          (C (γ 0 0) * g + C (γ 0 1) * f) =
        sumDef_72 a N b l f g ∧
      ∀ s, coeffDef_78 (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) s =
        γ • coeffDef_78 f g s := by
  exact ⟨PolynomialRingsNs1494.coprime_prop_lem_4 γ h,
    by simp only [sumDef_72, PolynomialRingsNs1494.matrix_linear_eq_of_coprime_lem_12 γ h, PolynomialRingsNs1494.matrix_linear_eq_of_coprime_lem_2 γ _ _ _ h],
    PolynomialRingsNs1494.matrix_linear_eq_of_coprime_lem γ h⟩
omit [DecidableEq k] in
theorem convex_measure_eq_lem_3360 {k' : Type} [Field k'] (φ : k →+* k') (a : ι → ℕ) (N : Finset ι)
    (b l : ι → OnePoint k)
    (f g : k[X]) : sumDef_72 a N (fun v => (b v).map φ) (fun v => (l v).map φ) (f.map φ) (g.map φ) =
      sumDef_72 a N b l f g ∧
      ∀ s, coeffDef_78 (f.map φ) (g.map φ) (s.map φ) = (coeffDef_78 f g s).map φ := by
  exact ⟨by simp only [sumDef_72, PolynomialRingsNs1494.core_arithmetic_eq_lem_12996, PolynomialRingsNs1494.core_arithmetic_eq_lem_7514],
    PolynomialRingsNs1494.core_arithmetic_eq_lem_14900 φ f g⟩
end PlacedTensorLiouville.MatrixLinearNs370
