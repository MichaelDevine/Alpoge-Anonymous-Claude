module
public import Proofs.CoreArithmetic.FilterPolynomialRingsExists

@[expose] public section

open Polynomial
open scoped BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.CoreArithmeticNs2826

theorem core_arithmetic_lt_lem_726 (v : Fin 3) : 0 < polynomial_rings_exists_lem_10 v * A v := by
  fin_cases v <;> norm_num [polynomial_rings_exists_lem_10, A]

theorem sqrt_lt_lem_16 (v : Fin 3) : 0 < la v := Real.sqrt_pos.2 (core_arithmetic_lt_lem_726 v)

theorem combinatorics_graph_eq_lem_2926 (v : Fin 3) : la v ^ 2 = polynomial_rings_exists_lem_10 v * A v := Real.sq_sqrt (core_arithmetic_lt_lem_726 v).le

theorem det_eq_of_matrix_lem_142 : det = 4 / 125 := by norm_num [det, coreArithmeticDef_632, coreArithmeticDef_1294, coreArithmeticDef_976]

theorem det_lt_lem : 0 < det := by rw [det_eq_of_matrix_lem_142]; norm_num

theorem det_sqrt_prod_eq_lem : Real.sqrt det ^ 2 = det := Real.sq_sqrt det_lt_lem.le

theorem core_arithmetic_eq_lem_76 : det = ∏ v, A v := by
  rw [Fin.prod_univ_three, det_eq_of_matrix_lem_142]; norm_num [A]

theorem matrix_linear_eq_lem_10264 {v : Fin 3} {t : ℤ} (h : polynomial_rings_dvd_of_mvpoly_poly_lem v = some t) : ArtinGaloisNs1484 t t = polynomial_rings_exists_lem_10 v * A v := by
  fin_cases v <;> simp [polynomial_rings_dvd_of_mvpoly_poly_lem] at h <;> subst h <;> norm_num [ArtinGaloisNs1484, polynomial_rings_exists_lem_10, A, coreArithmeticDef_632, coreArithmeticDef_1294, coreArithmeticDef_976]

theorem matrix_linear_eq_lem_5498 : coreArithmeticDef_976 = polynomial_rings_exists_lem_10 2 * A 2 := by norm_num [coreArithmeticDef_976, polynomial_rings_exists_lem_10, A]

theorem core_arithmetic_eq_lem_1956 : submoduleDef_8 0 = C ((coreArithmeticDef_632 + coreArithmeticDef_1294 * (-1)) / la 0) + C ((coreArithmeticDef_1294 + coreArithmeticDef_976 * (-1)) / la 0) * X := by
  simp [submoduleDef_8, polynomial_rings_dvd_of_mvpoly_poly_lem]

theorem core_arithmetic_eq_lem_25012 : submoduleDef_8 1 = C ((coreArithmeticDef_632 + coreArithmeticDef_1294 * (-2)) / la 1) + C ((coreArithmeticDef_1294 + coreArithmeticDef_976 * (-2)) / la 1) * X := by
  simp [submoduleDef_8, polynomial_rings_dvd_of_mvpoly_poly_lem]

theorem combinatorics_graph_eq_lem_352 : submoduleDef_8 2 = C (coreArithmeticDef_1294 / la 2) + C (coreArithmeticDef_976 / la 2) * X := by
  simp [submoduleDef_8, polynomial_rings_dvd_of_mvpoly_poly_lem]

theorem det_sqrt_eq_lem_6 : core_arithmetic_eq_lem_18 0 = C (Real.sqrt det / la 0) * (X - C (-1)) := by
  simp [core_arithmetic_eq_lem_18, polynomial_rings_dvd_of_mvpoly_poly_lem]

theorem det_sqrt_eq_lem : core_arithmetic_eq_lem_18 1 = C (Real.sqrt det / la 1) * (X - C (-2)) := by
  simp [core_arithmetic_eq_lem_18, polynomial_rings_dvd_of_mvpoly_poly_lem]

theorem combinatorics_graph_eq_lem_5140 : core_arithmetic_eq_lem_18 2 = C (Real.sqrt det / la 2) := by
  simp [core_arithmetic_eq_lem_18, polynomial_rings_dvd_of_mvpoly_poly_lem]

theorem core_arithmetic_eq_lem_12920 {ℓ s q d a b t σ τ B : ℝ} (hℓ : ℓ ≠ 0) (hq : ℓ ^ 2 = q) (hd : s ^ 2 = d)
    (hk : (a + b * σ) * (a + b * τ) + d * ((σ - t) * (τ - t)) = q * B) :
    B = (a / ℓ + b / ℓ * σ) * (a / ℓ + b / ℓ * τ) + s / ℓ * (σ - t) * (s / ℓ * (τ - t)) := by
  have e : (a / ℓ + b / ℓ * σ) * (a / ℓ + b / ℓ * τ) + s / ℓ * (σ - t) * (s / ℓ * (τ - t)) =
      ((a + b * σ) * (a + b * τ) + s ^ 2 * ((σ - t) * (τ - t))) / ℓ ^ 2 := by
    field_simp
  rw [e, hd, hk, ← hq]
  field_simp

theorem ideal_prime_zmod_exists_lem {ℓ s q d a b σ τ B : ℝ} (hℓ : ℓ ≠ 0) (hq : ℓ ^ 2 = q) (hd : s ^ 2 = d)
    (hk : (a + b * σ) * (a + b * τ) + d = q * B) :
    B = (a / ℓ + b / ℓ * σ) * (a / ℓ + b / ℓ * τ) + s / ℓ * (s / ℓ) := by
  have e : (a / ℓ + b / ℓ * σ) * (a / ℓ + b / ℓ * τ) + s / ℓ * (s / ℓ) =
      ((a + b * σ) * (a + b * τ) + s ^ 2) / ℓ ^ 2 := by
    field_simp
  rw [e, hd, hk, ← hq]
  field_simp

theorem matrix_linear_eq_lem_1974 (v : Fin 3) (σ τ : ℝ) :
    ArtinGaloisNs1484 σ τ = (submoduleDef_8 v).eval σ * (submoduleDef_8 v).eval τ + (core_arithmetic_eq_lem_18 v).eval σ * (core_arithmetic_eq_lem_18 v).eval τ := by
  fin_cases v
  · show ArtinGaloisNs1484 σ τ = (submoduleDef_8 0).eval σ * (submoduleDef_8 0).eval τ + (core_arithmetic_eq_lem_18 0).eval σ * (core_arithmetic_eq_lem_18 0).eval τ
    rw [core_arithmetic_eq_lem_1956, det_sqrt_eq_lem_6]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub]
    refine core_arithmetic_eq_lem_12920 (sqrt_lt_lem_16 0).ne' (combinatorics_graph_eq_lem_2926 0) det_sqrt_prod_eq_lem ?_
    rw [det_eq_of_matrix_lem_142]; norm_num [ArtinGaloisNs1484, polynomial_rings_exists_lem_10, A, coreArithmeticDef_632, coreArithmeticDef_1294, coreArithmeticDef_976]; ring
  · show ArtinGaloisNs1484 σ τ = (submoduleDef_8 1).eval σ * (submoduleDef_8 1).eval τ + (core_arithmetic_eq_lem_18 1).eval σ * (core_arithmetic_eq_lem_18 1).eval τ
    rw [core_arithmetic_eq_lem_25012, det_sqrt_eq_lem]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub]
    refine core_arithmetic_eq_lem_12920 (sqrt_lt_lem_16 1).ne' (combinatorics_graph_eq_lem_2926 1) det_sqrt_prod_eq_lem ?_
    rw [det_eq_of_matrix_lem_142]; norm_num [ArtinGaloisNs1484, polynomial_rings_exists_lem_10, A, coreArithmeticDef_632, coreArithmeticDef_1294, coreArithmeticDef_976]; ring
  · show ArtinGaloisNs1484 σ τ = (submoduleDef_8 2).eval σ * (submoduleDef_8 2).eval τ + (core_arithmetic_eq_lem_18 2).eval σ * (core_arithmetic_eq_lem_18 2).eval τ
    rw [combinatorics_graph_eq_lem_352, combinatorics_graph_eq_lem_5140]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    refine ideal_prime_zmod_exists_lem (sqrt_lt_lem_16 2).ne' (combinatorics_graph_eq_lem_2926 2) det_sqrt_prod_eq_lem ?_
    rw [det_eq_of_matrix_lem_142]; norm_num [ArtinGaloisNs1484, polynomial_rings_exists_lem_10, A, coreArithmeticDef_632, coreArithmeticDef_1294, coreArithmeticDef_976]; ring

theorem core_arithmetic_eq_lem_21482 {ℓ q α a b σ τ : ℝ} (hℓ : ℓ ≠ 0) (hq : ℓ ^ 2 = q) :
    α * ((a / ℓ + b / ℓ * σ) * (a / ℓ + b / ℓ * τ)) = α / q * ((a + b * σ) * (a + b * τ)) := by
  rw [← hq]
  field_simp

theorem sum_eq_lem_1264 (σ τ : ℝ) : ∑ v, polynomial_rings_exists_lem_10 v * ((submoduleDef_8 v).eval σ * (submoduleDef_8 v).eval τ) = ArtinGaloisNs1484 σ τ := by
  rw [Fin.sum_univ_three, core_arithmetic_eq_lem_1956, core_arithmetic_eq_lem_25012, combinatorics_graph_eq_lem_352]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  rw [core_arithmetic_eq_lem_21482 (sqrt_lt_lem_16 0).ne' (combinatorics_graph_eq_lem_2926 0), core_arithmetic_eq_lem_21482 (sqrt_lt_lem_16 1).ne' (combinatorics_graph_eq_lem_2926 1),
    core_arithmetic_eq_lem_21482 (sqrt_lt_lem_16 2).ne' (combinatorics_graph_eq_lem_2926 2)]
  norm_num [ArtinGaloisNs1484, polynomial_rings_exists_lem_10, A, coreArithmeticDef_632, coreArithmeticDef_1294, coreArithmeticDef_976]
  ring

end ArtinDedekindLSeries.Filter.CoreArithmeticNs2826
