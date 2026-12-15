module
public import Proofs.AbelianHeights.AbcStatementMvpolyPolyAbs

@[expose] public section

namespace AbcStatement.Pair

open MvPolynomial

variable (P : Pair)

def matrixLinearDef_4 (g : MvPolynomial (Fin (P.M + 1)) ℚ) : Subalgebra ℚ P.K :=
  Algebra.adjoin ℚ (insert (aeval P.x g)⁻¹ (Set.range P.x))

theorem mvpoly_poly_mem_lem_84 (g : MvPolynomial (Fin (P.M + 1)) ℚ) (i : Fin (P.M + 1)) : P.x i ∈ P.matrixLinearDef_4 g :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

theorem core_arithmetic_mem_lem_550 (g : MvPolynomial (Fin (P.M + 1)) ℚ) : (aeval P.x g)⁻¹ ∈ P.matrixLinearDef_4 g :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

theorem mvpoly_poly_mem_lem_16 (g : MvPolynomial (Fin (P.M + 1)) ℚ) : (P.matrixLinearDef_4 g).FG := by
  classical
  refine ⟨insert (aeval P.x g)⁻¹ (Finset.univ.image P.x), ?_⟩
  simp [matrixLinearDef_4]

def PolynomialRingsNs1768.mvpolyPolyDef_1048 {N : ℕ} {f : Fin N → P.K} (g : MvPolynomial (Fin (P.M + 1)) ℚ)
    (hf : ∀ i, f i ∈ P.matrixLinearDef_4 g) : P.PolynomialRingsNs1768 f where
  A := P.matrixLinearDef_4 g
  fg := P.mvpoly_poly_mem_lem_16 g
  matrix_linear_mem_lem_1556 := P.mvpoly_poly_mem_lem_84 g
  artin_galois_mem_lem_482 := hf

end AbcStatement.Pair
