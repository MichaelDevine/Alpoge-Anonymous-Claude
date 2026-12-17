module
public import Proofs.Polynomial.PolyDetFilterLt
public import Proofs.Polynomial.PolyMatrixRingHom8
public import Proofs.Topology.DetFilterLogLt
public import Proofs.Polynomial.PolyMatrixDetEq29
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open Polynomial
open scoped BigOperators Matrix

noncomputable section

namespace aux_sym_10207.Filter.aux_sym_10303

open aux_sym_10207.Filter

theorem finset_coeff_mem_of_poly_lem_4 (t : ℝ) (p : ℝ[X]) (r k : ℕ) (hp : p.natDegree ≤ r) :
    (taylor t p).coeff k =
      ∑ i ∈ Finset.range (r + 1), ((i.choose k : ℕ) : ℝ) * t ^ (i - k) * p.coeff i := by
  rw [taylor_coeff, hasseDeriv_apply,
    sum_over_range' p (f := fun i a => monomial (i - k) (((i.choose k : ℕ) : ℝ) * a))
      (fun n => by simp) (r + 1) (by omega), eval_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_monomial]
  ring

theorem aux_sym_10657 (v : Fin 3) : (∃ t : ℤ, aux_sym_115 v = some t) ∨ v = 2 := by
  fin_cases v
  · exact Or.inl ⟨-1, rfl⟩
  · exact Or.inl ⟨-2, rfl⟩
  · exact Or.inr rfl

theorem poly_le_lem_88 (x β : ℝ) : (C x + C β * X).natDegree ≤ 1 := by
  rw [add_comm]
  exact natDegree_linear_le

theorem poly_le_lem_180 (v : Fin 3) : (aux_decl_227 v).natDegree ≤ 1 := by
  rcases aux_sym_10657 v with ⟨t, h⟩ | rfl
  · simp only [aux_decl_227, h]
    exact poly_le_lem_88 _ _
  · rw [PolyDetNs.aux_eq_lem_1227]
    exact poly_le_lem_88 _ _

theorem poly_le_lem_116 (v : Fin 3) : (aux_decl_28 v).natDegree ≤ 1 := by
  rcases aux_sym_10657 v with ⟨t, h⟩ | rfl
  · simp only [aux_decl_28, h]
    exact (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _)
  · rw [PolyDetNs.aux_eq_lem_13552, natDegree_C]
    exact zero_le_one

theorem poly_le_lem_141 (r : ℕ) (v : Fin 3) (l : ℕ) (hl : l ≤ r) :
    (PolyMatrixNs3.aux_sym_139 r v l).natDegree ≤ r := by
  unfold PolyMatrixNs3.aux_sym_139
  have h1 := natDegree_pow_le_of_le (r - l) (poly_le_lem_180 v)
  have h2 := natDegree_pow_le_of_le l (poly_le_lem_116 v)
  have h3 := natDegree_C_mul_le (Real.sqrt ((r.choose l : ℕ) : ℝ)) (aux_decl_227 v ^ (r - l))
  have h4 := natDegree_mul_le (p := C (Real.sqrt ((r.choose l : ℕ) : ℝ)) * aux_decl_227 v ^ (r - l))
    (q := aux_decl_28 v ^ l)
  omega

theorem aux_eq_lem_4403 {v : Fin 3} {t : ℤ} (h : aux_sym_115 v = some t) :
    taylor (t : ℝ) (aux_decl_227 v) = C (la v) + C ((aux_sym_4933 + aux_sym_3650 * t) / la v) * X := by
  have hl := PolyDetNs.aux_lt_lem_900 v
  have hsq : la v * la v = aux_sym_5171 t t := by
    rw [← sq, PolyDetNs.aux_eq_lem_7873, PolyDetNs.aux_eq_lem_12063 h]
  have e : (auxDef_2872 + aux_sym_4933 * t) / la v + (aux_sym_4933 + aux_sym_3650 * t) / la v * t = la v := by
    rw [div_mul_eq_mul_div, ← add_div, div_eq_iff hl.ne', hsq]
    simp only [aux_sym_5171]
    ring
  simp only [aux_decl_227, h, map_add, taylor_C, taylor_mul, taylor_X]
  set p := (auxDef_2872 + aux_sym_4933 * (t : ℝ)) / la v
  set q := (aux_sym_4933 + aux_sym_3650 * (t : ℝ)) / la v
  rw [← e, map_add, map_mul]
  ring

theorem det_sqrt_eq_lem_4 {v : Fin 3} {t : ℤ} (h : aux_sym_115 v = some t) :
    taylor (t : ℝ) (aux_decl_28 v) = C (Real.sqrt det / la v) * X := by
  simp only [aux_decl_28, h, taylor_mul, taylor_C, map_sub, taylor_X]
  ring

theorem det_sqrt_eq_lem_2 {v : Fin 3} {t : ℤ} (h : aux_sym_115 v = some t) (r l : ℕ) :
    taylor (t : ℝ) (PolyMatrixNs3.aux_sym_139 r v l) = C (Real.sqrt ((r.choose l : ℕ) : ℝ)) *
      (C (la v) + C ((aux_sym_4933 + aux_sym_3650 * t) / la v) * X) ^ (r - l) *
        (C (Real.sqrt det / la v) * X) ^ l := by
  rw [PolyMatrixNs3.aux_sym_139, taylor_mul, taylor_mul, taylor_C, taylor_pow, taylor_pow, aux_eq_lem_4403 h,
    det_sqrt_eq_lem_4 h]

theorem coeff_le_lem_17 (a x β c : ℝ) (m l k : ℕ) :
    (C a * (C x + C β * X) ^ m * (C c * X) ^ l).coeff k =
      if l ≤ k then (C a * (C x + C β * X) ^ m * C (c ^ l)).coeff (k - l) else 0 := by
  rw [mul_pow, ← C_pow, ← mul_assoc, coeff_mul_X_pow']

theorem coeff_eq_lem_125 (x β : ℝ) (m : ℕ) : ((C x + C β * X) ^ m).coeff m = β ^ m := by
  have h := coeff_pow_of_natDegree_le (m := m) (poly_le_lem_88 x β)
  rw [mul_one] at h
  rw [h]
  simp

theorem coeff_eq_zero_lem_46 (x β : ℝ) (m n : ℕ) (h : m < n) : ((C x + C β * X) ^ m).coeff n = 0 :=
  coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt ((natDegree_pow_le_of_le m (poly_le_lem_88 x β)).trans (mul_one m).le) h)

theorem coeff_eq_lem_123 {v : Fin 3} {t : ℤ} (h : aux_sym_115 v = some t) (r : ℕ) (k l : Fin (r + 1)) :
    (matrixDef_64 (R := ℝ) r v * aux_sym_998 r v) k l = (taylor (t : ℝ) (PolyMatrixNs3.aux_sym_139 r v l)).coeff k := by
  rw [finset_coeff_mem_of_poly_lem_4 _ _ r _ (poly_le_lem_141 r v l (Nat.lt_succ_iff.mp l.isLt))]
  refine Eq.trans ?_ (Fin.sum_univ_eq_sum_range (fun i => ((i.choose k : ℕ) : ℝ) * (t : ℝ) ^ (i - k) *
    (PolyMatrixNs3.aux_sym_139 r v l).coeff i) (r + 1))
  simp only [Matrix.mul_apply, matrixDef_64, h, matrixDef_35, PolyMatrixNs3.coeff_eq_lem_9]
  all_goals rfl

theorem coeff_eq_lem_7 (r : ℕ) (k l : Fin (r + 1)) :
    (matrixDef_64 (R := ℝ) r 2 * aux_sym_998 r 2) k l = (PolyMatrixNs3.aux_sym_139 r 2 l).coeff (r - k) := by
  have h2 : aux_sym_115 2 = none := rfl
  rw [Matrix.mul_apply]
  simp only [matrixDef_64, h2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, PolyMatrixNs3.coeff_eq_lem_9, Fin.val_rev]
  congr 1
  omega

theorem det_sqrt_eq_lem_5 (r l n : ℕ) :
    (PolyMatrixNs3.aux_sym_139 r 2 l).coeff n = Real.sqrt ((r.choose l : ℕ) : ℝ) *
      ((C (aux_sym_4933 / la 2) + C (aux_sym_3650 / la 2) * X) ^ (r - l)).coeff n * (Real.sqrt det / la 2) ^ l := by
  rw [PolyMatrixNs3.aux_sym_139, PolyDetNs.aux_eq_lem_1227, PolyDetNs.aux_eq_lem_13552, ← C_pow, coeff_mul_C, coeff_C_mul]

theorem aux_eq_lem_1024 : aux_sym_3650 / la 2 = la 2 := by
  rw [div_eq_iff (PolyDetNs.aux_lt_lem_900 2).ne', ← sq, PolyDetNs.aux_eq_lem_7873, PolyDetNs.aux_eq_lem_6505]

theorem aux_le_lem_10342 (v : Fin 3) : (1 / 3 : ℝ) ≤ la v := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3), la]
  apply Real.sqrt_le_sqrt
  fin_cases v <;> norm_num [aux_decl_274, A]

theorem det_sqrt_le_lem (v : Fin 3) : (1 / 3 : ℝ) ≤ Real.sqrt det / la v := by
  have hla := PolyDetNs.aux_lt_lem_900 v
  rw [le_div_iff₀ hla, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / 3 * la v)]
  apply Real.sqrt_le_sqrt
  rw [mul_pow, PolyDetNs.aux_eq_lem_7873, PolyDetNs.det_eq_lem_35]
  fin_cases v <;> norm_num [aux_decl_274, A]

theorem matrix_sum_eq_lem_14 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (w z : Fin n → ℝ) :
    ∑ l, w l * (Mᵀ *ᵥ z) l ^ 2 = z ⬝ᵥ ((M * Matrix.diagonal w * Mᵀ) *ᵥ z) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem sum_eq_of_matrix_lem_53 {n : ℕ} (c : Fin 3 → ℝ) (Y : Fin 3 → Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    ∑ v, c v * (z ⬝ᵥ (Y v *ᵥ z)) = z ⬝ᵥ ((∑ v, c v • Y v) *ᵥ z) := by
  simp only [Fin.sum_univ_three, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]

end aux_sym_10207.Filter.aux_sym_10303

namespace aux_sym_10207.Filter

theorem aux_lem_137 : det = ∏ v, A v := PolyDetNs.aux_lem_137

theorem aux_eq_lem_12063 {v : Fin 3} {t : ℤ} (h : aux_sym_115 v = some t) : aux_sym_5171 t t = aux_decl_274 v * A v :=
  PolyDetNs.aux_eq_lem_12063 h

theorem aux_eq_lem_6505 : aux_sym_3650 = aux_decl_274 2 * A 2 := PolyDetNs.aux_eq_lem_6505

theorem aux_eq_lem_7873 (v : Fin 3) : la v ^ 2 = aux_decl_274 v * A v := PolyDetNs.aux_eq_lem_7873 v

theorem eval_eq_lem_18 (v : Fin 3) (σ τ : ℝ) :
    aux_sym_5171 σ τ = (aux_decl_227 v).eval σ * (aux_decl_227 v).eval τ + (aux_decl_28 v).eval σ * (aux_decl_28 v).eval τ :=
  PolyDetNs.eval_eq_lem_18 v σ τ

theorem eval_sum_eq_lem_9 (σ τ : ℝ) : ∑ v, aux_decl_274 v * ((aux_decl_227 v).eval σ * (aux_decl_227 v).eval τ) = aux_sym_5171 σ τ :=
  PolyDetNs.eval_sum_eq_lem_9 σ τ

theorem aux_eq_lem_10205 (r : ℕ) (v : Fin 3) : aux_sym_998 r v * (aux_sym_998 r v)ᵀ = auxDef_4613 r :=
  PolyMatrixNs3.aux_eq_lem_10205 r v

theorem matrix_sum_eq_lem_3 (r : ℕ) :
    ∑ v, aux_decl_274 v • (aux_sym_998 r v * Matrix.diagonal (fun l : Fin (r + 1) => (r : ℝ) - ((l : ℕ) : ℝ)) *
      (aux_sym_998 r v)ᵀ) = (r : ℝ) • auxDef_4613 r :=
  PolyMatrixNs3.matrix_sum_eq_lem_3 r

theorem aux_sym_414 (r : ℕ) (v : Fin 3) {k l : Fin (r + 1)} (h : k < l) :
    (matrixDef_64 (R := ℝ) r v * aux_sym_998 r v) k l = 0 := by
  have aux_sym_8910 : (k : ℕ) < l := h
  have hl := l.isLt
  rcases aux_sym_10303.aux_sym_10657 v with ⟨t, ht⟩ | rfl
  · rw [aux_sym_10303.coeff_eq_lem_123 ht, aux_sym_10303.det_sqrt_eq_lem_2 ht, aux_sym_10303.coeff_le_lem_17, if_neg (by omega)]
  · rw [aux_sym_10303.coeff_eq_lem_7, aux_sym_10303.det_sqrt_eq_lem_5, aux_sym_10303.coeff_eq_zero_lem_46 _ _ _ _ (by omega),
      mul_zero, zero_mul]

theorem aux_eq_lem_15974 (r : ℕ) (v : Fin 3) (l : Fin (r + 1)) :
    (matrixDef_64 (R := ℝ) r v * aux_sym_998 r v) l l = sd r v l := by
  rcases aux_sym_10303.aux_sym_10657 v with ⟨t, ht⟩ | rfl
  · rw [aux_sym_10303.coeff_eq_lem_123 ht, aux_sym_10303.det_sqrt_eq_lem_2 ht, aux_sym_10303.coeff_le_lem_17, if_pos le_rfl,
      Nat.sub_self, coeff_zero_eq_eval_zero]
    simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, mul_zero, add_zero, sd]
  · rw [aux_sym_10303.coeff_eq_lem_7, aux_sym_10303.det_sqrt_eq_lem_5, aux_sym_10303.coeff_eq_lem_125, aux_sym_10303.aux_eq_lem_1024]
    rfl

theorem aux_le_lem_3129 (r : ℕ) (v : Fin 3) (l : Fin (r + 1)) : (1 / 3 : ℝ) ^ r ≤ sd r v l := by
  have hlr : (l : ℕ) ≤ r := Nat.lt_succ_iff.mp l.isLt
  have h1 : (1 : ℝ) ≤ Real.sqrt ((r.choose l : ℕ) : ℝ) := by
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    exact_mod_cast Nat.choose_pos hlr
  have h2 := aux_sym_10303.aux_le_lem_10342 v
  have h3 := aux_sym_10303.det_sqrt_le_lem v
  have e : (1 / 3 : ℝ) ^ r = 1 * (1 / 3) ^ (r - (l : ℕ)) * (1 / 3) ^ (l : ℕ) := by
    rw [one_mul, ← pow_add, Nat.sub_add_cancel hlr]
  rw [e, sd]
  gcongr

theorem det_lem_40 (r : ℕ) (v : Fin 3) : IsUnit (aux_sym_998 r v).det := by
  have hT : (matrixDef_64 (R := ℝ) r v * aux_sym_998 r v).det = ∏ l, sd r v l := by
    rw [Matrix.det_of_isLowerTriangular _
      (by intro i j h; exact aux_sym_414 r v (OrderDual.toDual_lt_toDual.mp h))]
    exact Finset.prod_congr rfl fun l _ => aux_eq_lem_15974 r v l
  have aux_sym_8036 : (matrixDef_64 (R := ℝ) r v * aux_sym_998 r v).det ≠ 0 := by
    rw [hT]
    exact Finset.prod_ne_zero_iff.mpr fun l _ =>
      (lt_of_lt_of_le (by positivity) (aux_le_lem_3129 r v l)).ne'
  rw [Matrix.det_mul] at aux_sym_8036
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul aux_sym_8036)

theorem det_lem_59 (r : ℕ) : IsUnit (auxDef_4613 r).det := by
  rw [← PolyMatrixNs3.aux_eq_lem_10205 r 0, Matrix.det_mul, Matrix.det_transpose]
  exact (det_lem_40 r 0).mul (det_lem_40 r 0)

theorem aux_eq_lem_3459 (r : ℕ) (v : Fin 3) : (aux_sym_998 r v)⁻¹ = (aux_sym_998 r v)ᵀ * (auxDef_4613 r)⁻¹ := by
  have h1 : (aux_sym_998 r v)⁻¹ * aux_sym_998 r v = 1 := Matrix.nonsing_inv_mul _ (det_lem_40 r v)
  have h2 : auxDef_4613 r * (auxDef_4613 r)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (det_lem_59 r)
  calc (aux_sym_998 r v)⁻¹ = (aux_sym_998 r v)⁻¹ * (auxDef_4613 r * (auxDef_4613 r)⁻¹) := by rw [h2, Matrix.mul_one]
    _ = ((aux_sym_998 r v)⁻¹ * aux_sym_998 r v) * (aux_sym_998 r v)ᵀ * (auxDef_4613 r)⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc            (aux_sym_998 r v),
          PolyMatrixNs3.aux_eq_lem_10205]
    _ = (aux_sym_998 r v)ᵀ * (auxDef_4613 r)⁻¹ := by rw [h1, Matrix.one_mul]

theorem aux_eq_lem_7713 (r : ℕ) (y : Fin (r + 1) → ℝ) : auxDef_4613 r *ᵥ ((auxDef_4613 r)⁻¹ *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (det_lem_59 r), Matrix.one_mulVec]

theorem sum_eq_lem_81 (r : ℕ) (v : Fin 3) (y : Fin (r + 1) → ℝ) :
    ∑ l, ((aux_sym_998 r v)⁻¹ *ᵥ y) l ^ 2 = aux_sym_6353 r y := by
  have h := aux_sym_10303.matrix_sum_eq_lem_14 (aux_sym_998 r v) (fun _ => 1) ((auxDef_4613 r)⁻¹ *ᵥ y)
  rw [Matrix.diagonal_one, Matrix.mul_one, PolyMatrixNs3.aux_eq_lem_10205, aux_eq_lem_7713,
    dotProduct_comm] at h
  rw [aux_eq_lem_3459, ← Matrix.mulVec_mulVec, aux_sym_6353, ← h]
  simp only [one_mul]

theorem sum_lem_15 (r : ℕ) (y : Fin (r + 1) → ℝ) :
    ∑ v, aux_decl_274 v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * ((aux_sym_998 r v)⁻¹ *ᵥ y) l ^ 2 =
      r * aux_sym_6353 r y := by
  have aux_sym_6589 : ∀ v, ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * ((aux_sym_998 r v)⁻¹ *ᵥ y) l ^ 2 =
      ((auxDef_4613 r)⁻¹ *ᵥ y) ⬝ᵥ ((aux_sym_998 r v * Matrix.diagonal (fun l : Fin (r + 1) => (r : ℝ) - ((l : ℕ) : ℝ)) *
        (aux_sym_998 r v)ᵀ) *ᵥ ((auxDef_4613 r)⁻¹ *ᵥ y)) := fun v => by
    rw [aux_eq_lem_3459, ← Matrix.mulVec_mulVec]
    exact aux_sym_10303.matrix_sum_eq_lem_14 _ _ _
  simp only [aux_sym_6589]
  refine (aux_sym_10303.sum_eq_of_matrix_lem_53 aux_decl_274 (fun v => aux_sym_998 r v *
    Matrix.diagonal (fun l : Fin (r + 1) => (r : ℝ) - ((l : ℕ) : ℝ)) * (aux_sym_998 r v)ᵀ)
    ((auxDef_4613 r)⁻¹ *ᵥ y)).trans ?_
  beta_reduce
  rw [PolyMatrixNs3.matrix_sum_eq_lem_3, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    aux_eq_lem_7713, aux_sym_6353, dotProduct_comm]

theorem sum_le_lem_465 : ∃ C : ℝ, 1 ≤ C ∧ ∀ (r : ℕ) (y : Fin (r + 1) → ℝ),
    aux_sym_6353 r y ≤ C ^ r * ∑ l, y l ^ 2 ∧ ∑ l, y l ^ 2 ≤ C ^ r * aux_sym_6353 r y := by
  obtain ⟨K, hK, hb⟩ := PolyMatrixNs37.sum_le_lem_256
  refine ⟨K, hK, fun r y => ?_⟩
  have hy : aux_sym_998 r 2 *ᵥ ((aux_sym_998 r 2)⁻¹ *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (det_lem_40 r 2), Matrix.one_mulVec]
  have hq := sum_eq_lem_81 r 2 y
  obtain ⟨h1, h2⟩ := hb r ((aux_sym_998 r 2)⁻¹ *ᵥ y)
  rw [hy, hq] at h1
  rw [hy, hq] at h2
  exact ⟨h2, h1⟩

theorem log_sum_eq_lem_13 (r : ℕ) (v v' : Fin 3) :
    ∑ l, Real.log (sd r v l) = ∑ l, Real.log (sd r v' l) :=
  DetFilterNs.log_sum_eq_lem_13 r v v'

theorem log_sum_lem_4 (r : ℕ) (v' : Fin 3) :
    ∑ v, aux_decl_274 v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log (sd r v l) =
      r * ∑ l, Real.log (sd r v' l) + (aux_sym_7106 r : ℝ) * aux_sym_9676 :=
  DetFilterNs.log_sum_lem_4 r v'

theorem det_log_eq_lem_3 : ∑ v, aux_decl_274 v * Real.log (la v ^ 2 / Real.sqrt det) / 2 = aux_sym_9676 :=
  DetFilterNs.det_log_eq_lem_3

end aux_sym_10207.Filter
