module
public import Proofs.WittSubspace.AbelianHeightsWittSubspaceStruct322
public import Proofs.CoreArithmetic.PolynomialRingsNs260CoreArithmetic1126

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial Complex Arithmetic2.PolynomialRingsNs260

variable {g : ℕ}

def matrixLinearDef_674 (g M : ℕ) : Subalgebra ℚ (WittSubspaceStruct322 g) :=
  (IsAbsMemPred30 g M).map (IsScalarTower.toAlgHom ℚ (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g))

def matrixLinearDef_302 (g M : ℕ) : Subfield (WittSubspaceStruct322 g) :=
  Subfield.closure (matrixLinearDef_674 g M : Set (WittSubspaceStruct322 g))

def sumDef_478 (M : ℕ) (n : (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) → ℤ) : combinatoricsGraphDef_64 g :=
  ∑ σ, (n σ : combinatoricsGraphDef_64 g) * (IsProdIffPred4 M σ).1

def cardDef_110 (t : matrixDef_596 g) : WittSubspaceStruct322 g :=
  if t = none then
    algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)
      (algebraMap ℂ (combinatoricsGraphDef_64 g) ((2 * Real.pi * I) ^ Fintype.card (matrixDef_580 g))⁻¹ * combinatoricsGraphDef_670 g ^ (2 * g + 3))
  else 1

def matrixLinearDef_372 (t : matrixDef_596 g) : Derivation ℚ (WittSubspaceStruct322 g) (WittSubspaceStruct322 g) :=
  cardDef_110 t •
    Derivation.coreArithmeticDef_2034 (K := WittSubspaceStruct322 g)
      ((MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1)).restrictScalars ℚ :
        Derivation ℚ (combinatoricsGraphDef_64 g) (combinatoricsGraphDef_64 g))

theorem matrix_det_eq_lem_284 (F : matrixDef_596 g → combinatoricsGraphDef_64 g) :
    (Matrix.of fun a j : matrixDef_596 g => matrixLinearDef_372 a (algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (F j))).det =
      algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (cardDef_72 F) := by
  have hentry : ∀ a j, matrixLinearDef_372 a (algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (F j)) =
      cardDef_110 a * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)
        (MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single a 1) (F j)) := by
    intro a j
    rw [matrixLinearDef_372, Derivation.smul_apply, smul_eq_mul, Derivation.core_arithmetic_prop_lem_1504]
    rfl
  have h_eq_hyp_8270 : (Matrix.of fun a j : matrixDef_596 g =>
      matrixLinearDef_372 a (algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (F j))) =
      Matrix.of fun a j => cardDef_110 a *
        Matrix.transpose ((Matrix.of fun s t : matrixDef_596 g =>
          MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1) (F s)).map (algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g))) a j := by
    ext a j
    simp only [Matrix.of_apply, hentry, Matrix.transpose_apply, Matrix.map_apply]
  rw [h_eq_hyp_8270, Matrix.det_mul_column, Matrix.det_transpose, Fintype.prod_option]
  simp only [cardDef_110, ↓reduceIte, Option.some_ne_none, Finset.prod_const_one, mul_one]
  rw [cardDef_72, Algebra.smul_def, ← mul_assoc, MatrixLinearNs2920.matrixDetDerivDef, map_mul _ _ (Matrix.det _),
    RingHom.map_det, RingHom.mapMatrix_apply]

theorem matrix_linear_mem_lem_862 (M : ℕ) (n : (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) → ℤ) :
    sumDef_478 M n ∈ IsAbsMemPred30 g M := by
  refine Subalgebra.sum_mem _ fun σ _ => Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) ?_
  exact (IsProdIffPred4 M σ).2

theorem matrix_linear_subset_lem_82 (g M : ℕ) :
    (matrixLinearDef_674 g M : Set (WittSubspaceStruct322 g)) ⊆ matrixLinearDef_302 g M :=
  Subfield.subset_closure

end Arithmetic2.AbelianHeights
