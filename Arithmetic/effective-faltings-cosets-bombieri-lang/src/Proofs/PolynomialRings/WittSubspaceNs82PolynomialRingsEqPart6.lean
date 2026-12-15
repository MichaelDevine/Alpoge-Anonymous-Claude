import Proofs.WittSubspace.WittSubspaceNs82MvpolyPolyFinrank

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open MvPolynomial NumberField
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex)

namespace PolynomialRingsNs1880

theorem polynomial_rings_eq_of_mvpoly_poly_lem_684 {S : Type} [CommRing S] {r : ℕ} (z : CoreArithmeticNs2806 r → S) (G : MvPolynomial (Fin 2) S) :
    eval z (mvpolyPolyDef_66 S r G) = coeffSumDef_4 G (z CoreArithmeticNs2806.coreArithmeticDef_472) (z CoreArithmeticNs2806.mvpolyPolyDerivDef) := by
  have h : mvpolyPolyDef_66 S r G = rename ![CoreArithmeticNs2806.coreArithmeticDef_472, CoreArithmeticNs2806.mvpolyPolyDerivDef] G := by
    rw [mvpolyPolyDef_66, rename_eq_aeval]
    congr 2
    funext i
    fin_cases i <;> rfl
  rw [h, eval_rename, coeffSumDef_4]
  congr 2
  funext i
  fin_cases i <;> rfl

variable {F : Type} [Field F] [NumberField F] {r : ℕ}

theorem prod_eq_of_mvpoly_poly_lem_12 (R : WittSubspaceNs1016 F r) (G : MvPolynomial (Fin 2) (𝓞 F)) (K' : ℕ) :
    eval (R.IsCardAbsSumLePred2 G K') (mvpolyPolyProdDef_48 (𝓞 F) r) = ∏ j, R.part j ^ ex r j := by
  simp [mvpolyPolyProdDef_48, map_prod, WittSubspaceNs1016.IsCardAbsSumLePred2]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_286 (R : WittSubspaceNs1016 F r) (G : MvPolynomial (Fin 2) (𝓞 F)) (K' : ℕ) :
    eval (R.IsCardAbsSumLePred2 G K') (mvpolyPolyProdDef_18 (𝓞 F) r) = R.wittSubspaceDef_534 := by
  simp [mvpolyPolyProdDef_18, map_prod, WittSubspaceNs1016.IsCardAbsSumLePred2, WittSubspaceNs1016.wittSubspaceDef_534]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_544 (R : WittSubspaceNs1016 F r) (G : MvPolynomial (Fin 2) (𝓞 F)) (K' : ℕ) :
    eval (R.IsCardAbsSumLePred2 G K') (mvpolyPolyDef_66 (𝓞 F) r (R.sum_eq_lem_32 G)) = R.value_2 G := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_684]
  rfl

end PolynomialRingsNs1880

open PolynomialRingsNs1880 in
theorem polynomial_rings_eq_lem_1304 : PolynomialRingsNs1880 := by
  intro F _ _ q r K' G B a b R hR i
  have core_arithmetic_eq_lem_15176 := polynomial_rings_eq_of_mvpoly_poly_lem_544 R G K'
  have hp := prod_eq_of_mvpoly_poly_lem_12 R G K'
  have hg := polynomial_rings_eq_of_mvpoly_poly_lem_286 R G K'
  match i with
  | 0 =>
    simp only [mvpolyPolyAbsDef_2, Matrix.cons_val_zero, map_sub, map_mul, map_pow, eval_C, eval_X, core_arithmetic_eq_lem_15176]
    simp only [WittSubspaceNs1016.IsCardAbsSumLePred2, Sum.elim_inl, Matrix.cons_val]
    rw [← hR.sum_ne_zero_of_abs_lem]
    ring
  | 1 =>
    simp only [mvpolyPolyAbsDef_2, Matrix.cons_val_one, Matrix.cons_val_zero, map_sub, map_mul, eval_C, eval_X, core_arithmetic_eq_lem_15176, hp]
    simp only [WittSubspaceNs1016.IsCardAbsSumLePred2, Sum.elim_inl, Matrix.cons_val]
    linear_combination hR.split
  | 2 =>
    simp only [mvpolyPolyAbsDef_2, Matrix.cons_val, map_sub, map_mul, eval_C, eval_X]
    simp only [WittSubspaceNs1016.IsCardAbsSumLePred2, Sum.elim_inl, Matrix.cons_val]
    linear_combination hR.sum_ne_zero_of_abs_lem
  | 3 =>
    simp only [mvpolyPolyAbsDef_2, Matrix.cons_val, map_sub, map_mul, map_pow, eval_X, hg]
    simp only [WittSubspaceNs1016.IsCardAbsSumLePred2, Sum.elim_inl, Matrix.cons_val, sub_self]
  | 4 =>
    simp only [mvpolyPolyAbsDef_2, Matrix.cons_val, map_sub, map_add, map_mul, eval_C, eval_X]
    simp only [WittSubspaceNs1016.IsCardAbsSumLePred2, Sum.elim_inl, Matrix.cons_val]
    linear_combination hR.artin_galois_eq_lem_1140

end Arithmetic2.WittSubspaceNs82
