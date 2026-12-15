module
public import Proofs.CoreArithmetic.CoreArithmeticNs2826CoreArithmeticLt
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs132ConvexMeasure624
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs798CombinatoricsGraphLt
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs1086CombinatoricsGraphEq
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open Polynomial
open scoped BigOperators Matrix

noncomputable section

namespace ArtinDedekindLSeries.Filter.MatrixLinearNs2756

open ArtinDedekindLSeries.Filter

theorem coeff_sum_mem_of_nat_deg_lem_22 (t : ℝ) (p : ℝ[X]) (r k : ℕ) (hp : p.natDegree ≤ r) :
    (taylor t p).coeff k =
      ∑ i ∈ Finset.range (r + 1), ((i.choose k : ℕ) : ℝ) * t ^ (i - k) * p.coeff i := by
  rw [taylor_coeff, hasseDeriv_apply,
    sum_over_range' p (f := fun i a => monomial (i - k) (((i.choose k : ℕ) : ℝ) * a))
      (fun n => by simp) (r + 1) (by omega), eval_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_monomial]
  ring

theorem nat_deg_exists_lem_42 (v : Fin 3) : (∃ t : ℤ, polynomial_rings_dvd_of_mvpoly_poly_lem v = some t) ∨ v = 2 := by
  fin_cases v
  · exact Or.inl ⟨-1, rfl⟩
  · exact Or.inl ⟨-2, rfl⟩
  · exact Or.inr rfl

theorem nat_deg_abs_le_lem_12 (x β : ℝ) : (C x + C β * X).natDegree ≤ 1 := by
  rw [add_comm]
  exact natDegree_linear_le

theorem nat_deg_abs_le_lem_24 (v : Fin 3) : (submoduleDef_8 v).natDegree ≤ 1 := by
  rcases nat_deg_exists_lem_42 v with ⟨t, h⟩ | rfl
  · simp only [submoduleDef_8, h]
    exact nat_deg_abs_le_lem_12 _ _
  · rw [CoreArithmeticNs2826.combinatorics_graph_eq_lem_352]
    exact nat_deg_abs_le_lem_12 _ _

theorem nat_deg_abs_le_lem_14 (v : Fin 3) : (core_arithmetic_eq_lem_18 v).natDegree ≤ 1 := by
  rcases nat_deg_exists_lem_42 v with ⟨t, h⟩ | rfl
  · simp only [core_arithmetic_eq_lem_18, h]
    exact (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _)
  · rw [CoreArithmeticNs2826.combinatorics_graph_eq_lem_5140, natDegree_C]
    exact zero_le_one

theorem coeff_nat_deg_ne_zero_lem (r : ℕ) (v : Fin 3) (l : ℕ) (hl : l ≤ r) :
    (CombinatoricsGraphNs132.suppSumDef r v l).natDegree ≤ r := by
  unfold CombinatoricsGraphNs132.suppSumDef
  have h1 := natDegree_pow_le_of_le (r - l) (nat_deg_abs_le_lem_24 v)
  have h2 := natDegree_pow_le_of_le l (nat_deg_abs_le_lem_14 v)
  have h3 := natDegree_C_mul_le (Real.sqrt ((r.choose l : ℕ) : ℝ)) (submoduleDef_8 v ^ (r - l))
  have h4 := natDegree_mul_le (p := C (Real.sqrt ((r.choose l : ℕ) : ℝ)) * submoduleDef_8 v ^ (r - l))
    (q := core_arithmetic_eq_lem_18 v ^ l)
  omega

theorem matrix_linear_eq_lem_3646 {v : Fin 3} {t : ℤ} (h : polynomial_rings_dvd_of_mvpoly_poly_lem v = some t) :
    taylor (t : ℝ) (submoduleDef_8 v) = C (la v) + C ((coreArithmeticDef_1294 + coreArithmeticDef_976 * t) / la v) * X := by
  have hl := CoreArithmeticNs2826.sqrt_lt_lem_16 v
  have hsq : la v * la v = ArtinGaloisNs1484 t t := by
    rw [← sq, CoreArithmeticNs2826.combinatorics_graph_eq_lem_2926, CoreArithmeticNs2826.matrix_linear_eq_lem_10264 h]
  have e : (coreArithmeticDef_632 + coreArithmeticDef_1294 * t) / la v + (coreArithmeticDef_1294 + coreArithmeticDef_976 * t) / la v * t = la v := by
    rw [div_mul_eq_mul_div, ← add_div, div_eq_iff hl.ne', hsq]
    simp only [ArtinGaloisNs1484]
    ring
  simp only [submoduleDef_8, h, map_add, taylor_C, taylor_mul, taylor_X]
  set p := (coreArithmeticDef_632 + coreArithmeticDef_1294 * (t : ℝ)) / la v
  set q := (coreArithmeticDef_1294 + coreArithmeticDef_976 * (t : ℝ)) / la v
  rw [← e, map_add, map_mul]
  ring

theorem det_sqrt_eq_lem_4 {v : Fin 3} {t : ℤ} (h : polynomial_rings_dvd_of_mvpoly_poly_lem v = some t) :
    taylor (t : ℝ) (core_arithmetic_eq_lem_18 v) = C (Real.sqrt det / la v) * X := by
  simp only [core_arithmetic_eq_lem_18, h, taylor_mul, taylor_C, map_sub, taylor_X]
  ring

theorem det_sqrt_eq_lem_2 {v : Fin 3} {t : ℤ} (h : polynomial_rings_dvd_of_mvpoly_poly_lem v = some t) (r l : ℕ) :
    taylor (t : ℝ) (CombinatoricsGraphNs132.suppSumDef r v l) = C (Real.sqrt ((r.choose l : ℕ) : ℝ)) *
      (C (la v) + C ((coreArithmeticDef_1294 + coreArithmeticDef_976 * t) / la v) * X) ^ (r - l) *
        (C (Real.sqrt det / la v) * X) ^ l := by
  rw [CombinatoricsGraphNs132.suppSumDef, taylor_mul, taylor_mul, taylor_C, taylor_pow, taylor_pow, matrix_linear_eq_lem_3646 h,
    det_sqrt_eq_lem_4 h]

theorem coeff_le_lem_64 (a x β c : ℝ) (m l k : ℕ) :
    (C a * (C x + C β * X) ^ m * (C c * X) ^ l).coeff k =
      if l ≤ k then (C a * (C x + C β * X) ^ m * C (c ^ l)).coeff (k - l) else 0 := by
  rw [mul_pow, ← C_pow, ← mul_assoc, coeff_mul_X_pow']

theorem coeff_eq_lem_642 (x β : ℝ) (m : ℕ) : ((C x + C β * X) ^ m).coeff m = β ^ m := by
  have h := coeff_pow_of_natDegree_le (m := m) (nat_deg_abs_le_lem_12 x β)
  rw [mul_one] at h
  rw [h]
  simp

theorem coeff_nat_deg_eq_zero_lem_20 (x β : ℝ) (m n : ℕ) (h : m < n) : ((C x + C β * X) ^ m).coeff n = 0 :=
  coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt ((natDegree_pow_le_of_le m (nat_deg_abs_le_lem_12 x β)).trans (mul_one m).le) h)

theorem matrix_linear_prop_lem_1516 {v : Fin 3} {t : ℤ} (h : polynomial_rings_dvd_of_mvpoly_poly_lem v = some t) (r : ℕ) (k l : Fin (r + 1)) :
    (matrixAbsDef_2 (R := ℝ) r v * MatrixLinearNs298 r v) k l = (taylor (t : ℝ) (CombinatoricsGraphNs132.suppSumDef r v l)).coeff k := by
  rw [coeff_sum_mem_of_nat_deg_lem_22 _ _ r _ (coeff_nat_deg_ne_zero_lem r v l (Nat.lt_succ_iff.mp l.isLt))]
  refine Eq.trans ?_ (Fin.sum_univ_eq_sum_range (fun i => ((i.choose k : ℕ) : ℝ) * (t : ℝ) ^ (i - k) *
    (CombinatoricsGraphNs132.suppSumDef r v l).coeff i) (r + 1))
  simp only [Matrix.mul_apply, matrixAbsDef_2, h, matrixDef_98, CombinatoricsGraphNs132.poly_coeff_eq_lem_4]
  all_goals rfl

theorem matrix_linear_prop_lem_64 (r : ℕ) (k l : Fin (r + 1)) :
    (matrixAbsDef_2 (R := ℝ) r 2 * MatrixLinearNs298 r 2) k l = (CombinatoricsGraphNs132.suppSumDef r 2 l).coeff (r - k) := by
  have h2 : polynomial_rings_dvd_of_mvpoly_poly_lem 2 = none := rfl
  rw [Matrix.mul_apply]
  simp only [matrixAbsDef_2, h2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, CombinatoricsGraphNs132.poly_coeff_eq_lem_4, Fin.val_rev]
  congr 1
  omega

theorem det_sqrt_coeff_eq_lem (r l n : ℕ) :
    (CombinatoricsGraphNs132.suppSumDef r 2 l).coeff n = Real.sqrt ((r.choose l : ℕ) : ℝ) *
      ((C (coreArithmeticDef_1294 / la 2) + C (coreArithmeticDef_976 / la 2) * X) ^ (r - l)).coeff n * (Real.sqrt det / la 2) ^ l := by
  rw [CombinatoricsGraphNs132.suppSumDef, CoreArithmeticNs2826.combinatorics_graph_eq_lem_352, CoreArithmeticNs2826.combinatorics_graph_eq_lem_5140, ← C_pow, coeff_mul_C, coeff_C_mul]

theorem matrix_linear_le_lem_150 : coreArithmeticDef_976 / la 2 = la 2 := by
  rw [div_eq_iff (CoreArithmeticNs2826.sqrt_lt_lem_16 2).ne', ← sq, CoreArithmeticNs2826.combinatorics_graph_eq_lem_2926, CoreArithmeticNs2826.matrix_linear_eq_lem_5498]

theorem det_sqrt_le_lem_2 (v : Fin 3) : (1 / 3 : ℝ) ≤ la v := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3), la]
  apply Real.sqrt_le_sqrt
  fin_cases v <;> norm_num [polynomial_rings_exists_lem_10, A]

theorem det_sqrt_le_lem (v : Fin 3) : (1 / 3 : ℝ) ≤ Real.sqrt det / la v := by
  have hla := CoreArithmeticNs2826.sqrt_lt_lem_16 v
  rw [le_div_iff₀ hla, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / 3 * la v)]
  apply Real.sqrt_le_sqrt
  rw [mul_pow, CoreArithmeticNs2826.combinatorics_graph_eq_lem_2926, CoreArithmeticNs2826.det_eq_of_matrix_lem_142]
  fin_cases v <;> norm_num [polynomial_rings_exists_lem_10, A]

theorem matrix_sum_eq_lem_110 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (w z : Fin n → ℝ) :
    ∑ l, w l * (Mᵀ *ᵥ z) l ^ 2 = z ⬝ᵥ ((M * Matrix.diagonal w * Mᵀ) *ᵥ z) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem sum_eq_of_matrix_lem_204 {n : ℕ} (c : Fin 3 → ℝ) (Y : Fin 3 → Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    ∑ v, c v * (z ⬝ᵥ (Y v *ᵥ z)) = z ⬝ᵥ ((∑ v, c v • Y v) *ᵥ z) := by
  simp only [Fin.sum_univ_three, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]

end ArtinDedekindLSeries.Filter.MatrixLinearNs2756

namespace ArtinDedekindLSeries.Filter

theorem core_arithmetic_eq_lem_76 : det = ∏ v, A v := CoreArithmeticNs2826.core_arithmetic_eq_lem_76

theorem matrix_linear_eq_lem_10264 {v : Fin 3} {t : ℤ} (h : polynomial_rings_dvd_of_mvpoly_poly_lem v = some t) : ArtinGaloisNs1484 t t = polynomial_rings_exists_lem_10 v * A v :=
  CoreArithmeticNs2826.matrix_linear_eq_lem_10264 h

theorem matrix_linear_eq_lem_5498 : coreArithmeticDef_976 = polynomial_rings_exists_lem_10 2 * A 2 := CoreArithmeticNs2826.matrix_linear_eq_lem_5498

theorem combinatorics_graph_eq_lem_2926 (v : Fin 3) : la v ^ 2 = polynomial_rings_exists_lem_10 v * A v := CoreArithmeticNs2826.combinatorics_graph_eq_lem_2926 v

theorem matrix_linear_eq_lem_1974 (v : Fin 3) (σ τ : ℝ) :
    ArtinGaloisNs1484 σ τ = (submoduleDef_8 v).eval σ * (submoduleDef_8 v).eval τ + (core_arithmetic_eq_lem_18 v).eval σ * (core_arithmetic_eq_lem_18 v).eval τ :=
  CoreArithmeticNs2826.matrix_linear_eq_lem_1974 v σ τ

theorem sum_eq_lem_1264 (σ τ : ℝ) : ∑ v, polynomial_rings_exists_lem_10 v * ((submoduleDef_8 v).eval σ * (submoduleDef_8 v).eval τ) = ArtinGaloisNs1484 σ τ :=
  CoreArithmeticNs2826.sum_eq_lem_1264 σ τ

theorem coeff_sum_mem_lem_74 (r : ℕ) (v : Fin 3) : MatrixLinearNs298 r v * (MatrixLinearNs298 r v)ᵀ = absDef_208 r :=
  CombinatoricsGraphNs132.coeff_sum_mem_lem_74 r v

theorem matrix_sum_eq_lem_30 (r : ℕ) :
    ∑ v, polynomial_rings_exists_lem_10 v • (MatrixLinearNs298 r v * Matrix.diagonal (fun l : Fin (r + 1) => (r : ℝ) - ((l : ℕ) : ℝ)) *
      (MatrixLinearNs298 r v)ᵀ) = (r : ℝ) • absDef_208 r :=
  CombinatoricsGraphNs132.matrix_sum_eq_lem_30 r

theorem matrix_linear_prop_lem_48 (r : ℕ) (v : Fin 3) {k l : Fin (r + 1)} (h : k < l) :
    (matrixAbsDef_2 (R := ℝ) r v * MatrixLinearNs298 r v) k l = 0 := by
  have artin_galois_exists_lem_838 : (k : ℕ) < l := h
  have hl := l.isLt
  rcases MatrixLinearNs2756.nat_deg_exists_lem_42 v with ⟨t, ht⟩ | rfl
  · rw [MatrixLinearNs2756.matrix_linear_prop_lem_1516 ht, MatrixLinearNs2756.det_sqrt_eq_lem_2 ht, MatrixLinearNs2756.coeff_le_lem_64, if_neg (by omega)]
  · rw [MatrixLinearNs2756.matrix_linear_prop_lem_64, MatrixLinearNs2756.det_sqrt_coeff_eq_lem, MatrixLinearNs2756.coeff_nat_deg_eq_zero_lem_20 _ _ _ _ (by omega),
      mul_zero, zero_mul]

theorem matrix_linear_prop_lem_2484 (r : ℕ) (v : Fin 3) (l : Fin (r + 1)) :
    (matrixAbsDef_2 (R := ℝ) r v * MatrixLinearNs298 r v) l l = sd r v l := by
  rcases MatrixLinearNs2756.nat_deg_exists_lem_42 v with ⟨t, ht⟩ | rfl
  · rw [MatrixLinearNs2756.matrix_linear_prop_lem_1516 ht, MatrixLinearNs2756.det_sqrt_eq_lem_2 ht, MatrixLinearNs2756.coeff_le_lem_64, if_pos le_rfl,
      Nat.sub_self, coeff_zero_eq_eval_zero]
    simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, mul_zero, add_zero, sd]
  · rw [MatrixLinearNs2756.matrix_linear_prop_lem_64, MatrixLinearNs2756.det_sqrt_coeff_eq_lem, MatrixLinearNs2756.coeff_eq_lem_642, MatrixLinearNs2756.matrix_linear_le_lem_150]
    rfl

theorem matrix_linear_le_lem_732 (r : ℕ) (v : Fin 3) (l : Fin (r + 1)) : (1 / 3 : ℝ) ^ r ≤ sd r v l := by
  have hlr : (l : ℕ) ≤ r := Nat.lt_succ_iff.mp l.isLt
  have h1 : (1 : ℝ) ≤ Real.sqrt ((r.choose l : ℕ) : ℝ) := by
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    exact_mod_cast Nat.choose_pos hlr
  have h2 := MatrixLinearNs2756.det_sqrt_le_lem_2 v
  have h3 := MatrixLinearNs2756.det_sqrt_le_lem v
  have e : (1 / 3 : ℝ) ^ r = 1 * (1 / 3) ^ (r - (l : ℕ)) * (1 / 3) ^ (l : ℕ) := by
    rw [one_mul, ← pow_add, Nat.sub_add_cancel hlr]
  rw [e, sd]
  gcongr

theorem det_eq_lem_248 (r : ℕ) (v : Fin 3) : IsUnit (MatrixLinearNs298 r v).det := by
  have hT : (matrixAbsDef_2 (R := ℝ) r v * MatrixLinearNs298 r v).det = ∏ l, sd r v l := by
    rw [Matrix.det_of_isLowerTriangular _
      (by intro i j h; exact matrix_linear_prop_lem_48 r v (OrderDual.toDual_lt_toDual.mp h))]
    exact Finset.prod_congr rfl fun l _ => matrix_linear_prop_lem_2484 r v l
  have coeff_ne_zero_of_val_lem : (matrixAbsDef_2 (R := ℝ) r v * MatrixLinearNs298 r v).det ≠ 0 := by
    rw [hT]
    exact Finset.prod_ne_zero_iff.mpr fun l _ =>
      (lt_of_lt_of_le (by positivity) (matrix_linear_le_lem_732 r v l)).ne'
  rw [Matrix.det_mul] at coeff_ne_zero_of_val_lem
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul coeff_ne_zero_of_val_lem)

theorem matrix_det_eq_lem_376 (r : ℕ) : IsUnit (absDef_208 r).det := by
  rw [← CombinatoricsGraphNs132.coeff_sum_mem_lem_74 r 0, Matrix.det_mul, Matrix.det_transpose]
  exact (det_eq_lem_248 r 0).mul (det_eq_lem_248 r 0)

theorem matrix_linear_eq_lem_2802 (r : ℕ) (v : Fin 3) : (MatrixLinearNs298 r v)⁻¹ = (MatrixLinearNs298 r v)ᵀ * (absDef_208 r)⁻¹ := by
  have h1 : (MatrixLinearNs298 r v)⁻¹ * MatrixLinearNs298 r v = 1 := Matrix.nonsing_inv_mul _ (det_eq_lem_248 r v)
  have h2 : absDef_208 r * (absDef_208 r)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (matrix_det_eq_lem_376 r)
  calc (MatrixLinearNs298 r v)⁻¹ = (MatrixLinearNs298 r v)⁻¹ * (absDef_208 r * (absDef_208 r)⁻¹) := by rw [h2, Matrix.mul_one]
    _ = ((MatrixLinearNs298 r v)⁻¹ * MatrixLinearNs298 r v) * (MatrixLinearNs298 r v)ᵀ * (absDef_208 r)⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc            (MatrixLinearNs298 r v),
          CombinatoricsGraphNs132.coeff_sum_mem_lem_74]
    _ = (MatrixLinearNs298 r v)ᵀ * (absDef_208 r)⁻¹ := by rw [h1, Matrix.one_mul]

theorem matrix_sum_eq_lem_102 (r : ℕ) (y : Fin (r + 1) → ℝ) : absDef_208 r *ᵥ ((absDef_208 r)⁻¹ *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (matrix_det_eq_lem_376 r), Matrix.one_mulVec]

theorem sum_eq_lem_290 (r : ℕ) (v : Fin 3) (y : Fin (r + 1) → ℝ) :
    ∑ l, ((MatrixLinearNs298 r v)⁻¹ *ᵥ y) l ^ 2 = CoreArithmeticNs2378 r y := by
  have h := MatrixLinearNs2756.matrix_sum_eq_lem_110 (MatrixLinearNs298 r v) (fun _ => 1) ((absDef_208 r)⁻¹ *ᵥ y)
  rw [Matrix.diagonal_one, Matrix.mul_one, CombinatoricsGraphNs132.coeff_sum_mem_lem_74, matrix_sum_eq_lem_102,
    dotProduct_comm] at h
  rw [matrix_linear_eq_lem_2802, ← Matrix.mulVec_mulVec, CoreArithmeticNs2378, ← h]
  simp only [one_mul]

theorem matrix_linear_eq_of_sum_lem_6 (r : ℕ) (y : Fin (r + 1) → ℝ) :
    ∑ v, polynomial_rings_exists_lem_10 v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * ((MatrixLinearNs298 r v)⁻¹ *ᵥ y) l ^ 2 =
      r * CoreArithmeticNs2378 r y := by
  have core_arithmetic_eq_lem_15176 : ∀ v, ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * ((MatrixLinearNs298 r v)⁻¹ *ᵥ y) l ^ 2 =
      ((absDef_208 r)⁻¹ *ᵥ y) ⬝ᵥ ((MatrixLinearNs298 r v * Matrix.diagonal (fun l : Fin (r + 1) => (r : ℝ) - ((l : ℕ) : ℝ)) *
        (MatrixLinearNs298 r v)ᵀ) *ᵥ ((absDef_208 r)⁻¹ *ᵥ y)) := fun v => by
    rw [matrix_linear_eq_lem_2802, ← Matrix.mulVec_mulVec]
    exact MatrixLinearNs2756.matrix_sum_eq_lem_110 _ _ _
  simp only [core_arithmetic_eq_lem_15176]
  refine (MatrixLinearNs2756.sum_eq_of_matrix_lem_204 polynomial_rings_exists_lem_10 (fun v => MatrixLinearNs298 r v *
    Matrix.diagonal (fun l : Fin (r + 1) => (r : ℝ) - ((l : ℕ) : ℝ)) * (MatrixLinearNs298 r v)ᵀ)
    ((absDef_208 r)⁻¹ *ᵥ y)).trans ?_
  beta_reduce
  rw [CombinatoricsGraphNs132.matrix_sum_eq_lem_30, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    matrix_sum_eq_lem_102, CoreArithmeticNs2378, dotProduct_comm]

theorem sum_le_lem_1564 : ∃ C : ℝ, 1 ≤ C ∧ ∀ (r : ℕ) (y : Fin (r + 1) → ℝ),
    CoreArithmeticNs2378 r y ≤ C ^ r * ∑ l, y l ^ 2 ∧ ∑ l, y l ^ 2 ≤ C ^ r * CoreArithmeticNs2378 r y := by
  obtain ⟨K, hK, hb⟩ := CombinatoricsGraphNs1086.sum_le_lem_862
  refine ⟨K, hK, fun r y => ?_⟩
  have hy : MatrixLinearNs298 r 2 *ᵥ ((MatrixLinearNs298 r 2)⁻¹ *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (det_eq_lem_248 r 2), Matrix.one_mulVec]
  have hq := sum_eq_lem_290 r 2 y
  obtain ⟨h1, h2⟩ := hb r ((MatrixLinearNs298 r 2)⁻¹ *ᵥ y)
  rw [hy, hq] at h1
  rw [hy, hq] at h2
  exact ⟨h2, h1⟩

theorem log_sum_eq_lem_2 (r : ℕ) (v v' : Fin 3) :
    ∑ l, Real.log (sd r v l) = ∑ l, Real.log (sd r v' l) :=
  CombinatoricsGraphNs798.log_sum_eq_lem_2 r v v'

theorem log_sum_eq_lem_16 (r : ℕ) (v' : Fin 3) :
    ∑ v, polynomial_rings_exists_lem_10 v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log (sd r v l) =
      r * ∑ l, Real.log (sd r v' l) + (ArtinGaloisNs2082 r : ℝ) * artinGaloisDef_1432 :=
  CombinatoricsGraphNs798.log_sum_eq_lem_16 r v'

theorem det_log_sqrt_eq_lem_6 : ∑ v, polynomial_rings_exists_lem_10 v * Real.log (la v ^ 2 / Real.sqrt det) / 2 = artinGaloisDef_1432 :=
  CombinatoricsGraphNs798.det_log_sqrt_eq_lem_6

end ArtinDedekindLSeries.Filter
