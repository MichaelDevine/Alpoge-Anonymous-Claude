module
public import Proofs.WittSubspace.CoreArithmeticNs156WittSubspaceNs630
public import Proofs.WittSubspace.WittSubspaceNs404Matrix228Part2

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace PolynomialRingsNs674

theorem polynomial_rings_lt_lem_114 {A : Type} [CommRing A] (θ : A) : matrixDef_690 θ * !![-θ, 1; 1, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixDef_690]

end PolynomialRingsNs674

theorem polynomial_rings_eq_lem_3468 (hF : WittSubspaceNs630) : PolynomialRingsNs674 := by
  intro p _ K _ _ _ m q θ μ₁ μ₂ T Q hP v e he I a ha
  have : Infinite (WittSubspaceNs404.ConvexMeasureNs1122 K m) :=
    Infinite.of_injective _ (algebraMap K (WittSubspaceNs404.ConvexMeasureNs1122 K m)).injective
  refine WittSubspaceNs404.witt_subspace_le_of_poly_supp_lem ?_ ha
  have coeff_ne_zero_of_val_lem : ∀ l : Fin 3, l ≠ 1 → (⟨(l, 0), Nat.succ_pos m⟩ : ConvexMeasureNs106 (primeDef_54 3 (m + 1))) ≠ submoduleDef_8 m :=
    fun l hl h => hl (congrArg (fun w : ConvexMeasureNs106 (primeDef_54 3 (m + 1)) => w.1.1) h)
  rw [witt_eq_lem_238, hF p K m _ (WittSubspaceNs404.polyDef_50 K m) (θ v) e]
  refine WittSubspaceNs404.poly_prop_of_witt_lem hP v (PolynomialRingsNs674.polynomial_rings_lt_lem_114 (θ v)) he ?_ ?_ ?_ I
  · rw [WittSubspaceNs404.coeff_eq_lem_390]; exact WittSubspaceNs404.poly_ne_zero_lem_6
  · rw [WittSubspaceNs404.coeff_eq_lem_390]; exact WittSubspaceNs404.witt_poly_ne_zero_lem (coeff_ne_zero_of_val_lem 2 (by decide))
  · rw [WittSubspaceNs404.coeff_eq_lem_390]; exact WittSubspaceNs404.witt_poly_ne_zero_lem (coeff_ne_zero_of_val_lem 0 (by decide))

end Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156
