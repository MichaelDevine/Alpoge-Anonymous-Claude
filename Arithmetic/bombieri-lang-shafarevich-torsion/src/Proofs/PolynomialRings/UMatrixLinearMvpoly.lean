import Proofs.PolynomialRings.PolynomialRingsNs1370ArtinGaloisNs2300
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinGaloisNs2890.PolynomialRingsNs1370.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open PolynomialRingsNs (ArtinGaloisStruct462 MatrixLinearNs2040 PolynomialRingsNs232)
open ArtinGaloisNs2890.ArtinGaloisNs2840 (ArtinGaloisNs846 ArtinGaloisNs1262 PolynomialRingsNs1702)
open scoped Classical
open Projectivization (mk)
def matrix_linear_prop_of_mvpoly_poly_lem_16 (t : Fin 2 → ArtinGaloisStruct462) : MatrixLinearNs2040 ArtinGaloisStruct462 1 := C (t 1) * X 0 - C (t 0) * X 1
theorem polynomial_rings_iff_lem_338 (t) : (matrix_linear_prop_of_mvpoly_poly_lem_16 t).IsHomogeneous 1 := ((isHomogeneous_X _ _).C_mul _).sub ((isHomogeneous_X _ _).C_mul _)
theorem polynomial_rings_iff_lem_148 {t u : Fin 2 → ArtinGaloisStruct462} (h : t ≠ 0) (k : u ≠ 0) : eval u (matrix_linear_prop_of_mvpoly_poly_lem_16 t) = 0 ↔ mk ArtinGaloisStruct462 u k = mk ArtinGaloisStruct462 t h := by
  rw [Projectivization.mk_eq_mk_iff']
  simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, map_sub, map_mul, eval_C, eval_X, sub_eq_zero]
  refine ⟨fun e => ?_, fun ⟨a, e⟩ => by simp [← e]; ring⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  refine ⟨u i / t i, funext fun j => (div_mul_eq_mul_div _ _ _).trans ((div_eq_iff hi).2 ?_)⟩
  fin_cases i <;> fin_cases j
  exacts [rfl, (mul_comm _ _).trans (e.trans (mul_comm _ _)), (mul_comm _ _).trans (e.symm.trans (mul_comm _ _)), rfl]
theorem polynomial_rings_eq_lem_668 {t u : Fin 2 → ArtinGaloisStruct462} (h : t ≠ 0) : ¬ IsDerivEqZeroPred10 (matrix_linear_prop_of_mvpoly_poly_lem_16 t) u := fun d => h (funext fun i => by
  have a := d.2 0
  have b := d.2 1
  fin_cases i <;> simp_all [matrix_linear_prop_of_mvpoly_poly_lem_16])
theorem sum_eq_lem_888 {A B : MatrixLinearNs2040 ArtinGaloisStruct462 1} {t} : IsDerivEqZeroPred10 (A * B) t ↔ IsDerivEqZeroPred10 A t ∨ IsDerivEqZeroPred10 B t ∨ eval t A = 0 ∧ eval t B = 0 := by
  by_cases a : eval t A = 0 <;> by_cases b : eval t B = 0 <;> simp [IsDerivEqZeroPred10, pderiv_mul, a, b]
theorem deriv_iff_lem_6 {G : MatrixLinearNs2040 ArtinGaloisStruct462 1} {d : ℕ} (h : G.IsHomogeneous d) {c : ArtinGaloisStruct462} (c0 : c ≠ 0) {t} : IsDerivEqZeroPred10 G (c • t) ↔ IsDerivEqZeroPred10 G t := by
  simp only [IsDerivEqZeroPred10, matrix_linear_eq_lem_136 h, fun i => matrix_linear_eq_lem_136 (h.pderiv (i := i)), mul_eq_zero, pow_eq_zero_iff', c0, false_and, false_or]
def toD {N e : ℕ} (Ψ : ArtinGaloisNs2890.ArtinGaloisNs82 ArtinGaloisStruct462 N e) (e0 : 0 < e) : PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N :=
  ⟨Ψ.F, e, e0, Ψ.hom, fun _ h => by_contra fun n => Ψ.polynomial_rings_ne_zero_lem_482 n (funext h)⟩
theorem deriv_iff_lem {c : ArtinGaloisStruct462} (h : c ≠ 0) {G : MatrixLinearNs2040 ArtinGaloisStruct462 1} {t} : IsDerivEqZeroPred10 (C c * G) t ↔ IsDerivEqZeroPred10 G t := by simp [IsDerivEqZeroPred10, pderiv_C_mul, h]

end ArtinGaloisNs2890.PolynomialRingsNs1370.U
