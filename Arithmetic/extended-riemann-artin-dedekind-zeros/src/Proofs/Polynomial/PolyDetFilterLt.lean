module
public import Proofs.Polynomial.PolyMatrixDet56

@[expose] public section

open Polynomial
open scoped BigOperators

noncomputable section

namespace aux_sym_10207.Filter.PolyDetNs

theorem aux_lt_lem_1074 (v : Fin 3) : 0 < aux_decl_274 v * A v := by
  fin_cases v <;> norm_num [aux_decl_274, A]

theorem aux_lt_lem_900 (v : Fin 3) : 0 < la v := Real.sqrt_pos.2 (aux_lt_lem_1074 v)

theorem aux_eq_lem_7873 (v : Fin 3) : la v ^ 2 = aux_decl_274 v * A v := Real.sq_sqrt (aux_lt_lem_1074 v).le

theorem det_eq_lem_35 : det = 4 / 125 := by norm_num [det, auxDef_2872, aux_sym_4933, aux_sym_3650]

theorem det_lt_lem : 0 < det := by rw [det_eq_lem_35]; norm_num

theorem det_sqrt_eq_lem_3 : Real.sqrt det ^ 2 = det := Real.sq_sqrt det_lt_lem.le

theorem aux_lem_137 : det = ∏ v, A v := by
  rw [Fin.prod_univ_three, det_eq_lem_35]; norm_num [A]

theorem aux_eq_lem_12063 {v : Fin 3} {t : ℤ} (h : aux_sym_115 v = some t) : aux_sym_5171 t t = aux_decl_274 v * A v := by
  fin_cases v <;> simp [aux_sym_115] at h <;> subst h <;> norm_num [aux_sym_5171, aux_decl_274, A, auxDef_2872, aux_sym_4933, aux_sym_3650]

theorem aux_eq_lem_6505 : aux_sym_3650 = aux_decl_274 2 * A 2 := by norm_num [aux_sym_3650, aux_decl_274, A]

theorem aux_eq_lem_1389 : aux_decl_227 0 = C ((auxDef_2872 + aux_sym_4933 * (-1)) / la 0) + C ((aux_sym_4933 + aux_sym_3650 * (-1)) / la 0) * X := by
  simp [aux_decl_227, aux_sym_115]

theorem aux_eq_lem_16136 : aux_decl_227 1 = C ((auxDef_2872 + aux_sym_4933 * (-2)) / la 1) + C ((aux_sym_4933 + aux_sym_3650 * (-2)) / la 1) * X := by
  simp [aux_decl_227, aux_sym_115]

theorem aux_eq_lem_1227 : aux_decl_227 2 = C (aux_sym_4933 / la 2) + C (aux_sym_3650 / la 2) * X := by
  simp [aux_decl_227, aux_sym_115]

theorem det_sqrt_eq_lem_6 : aux_decl_28 0 = C (Real.sqrt det / la 0) * (X - C (-1)) := by
  simp [aux_decl_28, aux_sym_115]

theorem det_sqrt_eq_lem : aux_decl_28 1 = C (Real.sqrt det / la 1) * (X - C (-2)) := by
  simp [aux_decl_28, aux_sym_115]

theorem aux_eq_lem_13552 : aux_decl_28 2 = C (Real.sqrt det / la 2) := by
  simp [aux_decl_28, aux_sym_115]

theorem aux_eq_lem_8324 {ℓ s q d a b t σ τ B : ℝ} (hℓ : ℓ ≠ 0) (hq : ℓ ^ 2 = q) (hd : s ^ 2 = d)
    (hk : (a + b * σ) * (a + b * τ) + d * ((σ - t) * (τ - t)) = q * B) :
    B = (a / ℓ + b / ℓ * σ) * (a / ℓ + b / ℓ * τ) + s / ℓ * (σ - t) * (s / ℓ * (τ - t)) := by
  have e : (a / ℓ + b / ℓ * σ) * (a / ℓ + b / ℓ * τ) + s / ℓ * (σ - t) * (s / ℓ * (τ - t)) =
      ((a + b * σ) * (a + b * τ) + s ^ 2 * ((σ - t) * (τ - t))) / ℓ ^ 2 := by
    field_simp
  rw [e, hd, hk, ← hq]
  field_simp

theorem aux_eq_lem_13236 {ℓ s q d a b σ τ B : ℝ} (hℓ : ℓ ≠ 0) (hq : ℓ ^ 2 = q) (hd : s ^ 2 = d)
    (hk : (a + b * σ) * (a + b * τ) + d = q * B) :
    B = (a / ℓ + b / ℓ * σ) * (a / ℓ + b / ℓ * τ) + s / ℓ * (s / ℓ) := by
  have e : (a / ℓ + b / ℓ * σ) * (a / ℓ + b / ℓ * τ) + s / ℓ * (s / ℓ) =
      ((a + b * σ) * (a + b * τ) + s ^ 2) / ℓ ^ 2 := by
    field_simp
  rw [e, hd, hk, ← hq]
  field_simp

theorem eval_eq_lem_18 (v : Fin 3) (σ τ : ℝ) :
    aux_sym_5171 σ τ = (aux_decl_227 v).eval σ * (aux_decl_227 v).eval τ + (aux_decl_28 v).eval σ * (aux_decl_28 v).eval τ := by
  fin_cases v
  · show aux_sym_5171 σ τ = (aux_decl_227 0).eval σ * (aux_decl_227 0).eval τ + (aux_decl_28 0).eval σ * (aux_decl_28 0).eval τ
    rw [aux_eq_lem_1389, det_sqrt_eq_lem_6]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub]
    refine aux_eq_lem_8324 (aux_lt_lem_900 0).ne' (aux_eq_lem_7873 0) det_sqrt_eq_lem_3 ?_
    rw [det_eq_lem_35]; norm_num [aux_sym_5171, aux_decl_274, A, auxDef_2872, aux_sym_4933, aux_sym_3650]; ring
  · show aux_sym_5171 σ τ = (aux_decl_227 1).eval σ * (aux_decl_227 1).eval τ + (aux_decl_28 1).eval σ * (aux_decl_28 1).eval τ
    rw [aux_eq_lem_16136, det_sqrt_eq_lem]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub]
    refine aux_eq_lem_8324 (aux_lt_lem_900 1).ne' (aux_eq_lem_7873 1) det_sqrt_eq_lem_3 ?_
    rw [det_eq_lem_35]; norm_num [aux_sym_5171, aux_decl_274, A, auxDef_2872, aux_sym_4933, aux_sym_3650]; ring
  · show aux_sym_5171 σ τ = (aux_decl_227 2).eval σ * (aux_decl_227 2).eval τ + (aux_decl_28 2).eval σ * (aux_decl_28 2).eval τ
    rw [aux_eq_lem_1227, aux_eq_lem_13552]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    refine aux_eq_lem_13236 (aux_lt_lem_900 2).ne' (aux_eq_lem_7873 2) det_sqrt_eq_lem_3 ?_
    rw [det_eq_lem_35]; norm_num [aux_sym_5171, aux_decl_274, A, auxDef_2872, aux_sym_4933, aux_sym_3650]; ring

theorem aux_sym_9230 {ℓ q α a b σ τ : ℝ} (hℓ : ℓ ≠ 0) (hq : ℓ ^ 2 = q) :
    α * ((a / ℓ + b / ℓ * σ) * (a / ℓ + b / ℓ * τ)) = α / q * ((a + b * σ) * (a + b * τ)) := by
  rw [← hq]
  field_simp

theorem eval_sum_eq_lem_9 (σ τ : ℝ) : ∑ v, aux_decl_274 v * ((aux_decl_227 v).eval σ * (aux_decl_227 v).eval τ) = aux_sym_5171 σ τ := by
  rw [Fin.sum_univ_three, aux_eq_lem_1389, aux_eq_lem_16136, aux_eq_lem_1227]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  rw [aux_sym_9230 (aux_lt_lem_900 0).ne' (aux_eq_lem_7873 0), aux_sym_9230 (aux_lt_lem_900 1).ne' (aux_eq_lem_7873 1),
    aux_sym_9230 (aux_lt_lem_900 2).ne' (aux_eq_lem_7873 2)]
  norm_num [aux_sym_5171, aux_decl_274, A, auxDef_2872, aux_sym_4933, aux_sym_3650]
  ring

end aux_sym_10207.Filter.PolyDetNs
