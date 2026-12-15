module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1988

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace ConvexMeasureNs2026
namespace CoreArithmeticNs112
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem deg_nat_deg_ne_zero_lem {f : K[X]} {e : ℕ} (h : f.natDegree < e) : f.degree < e :=
  degree_le_natDegree.trans_lt (by exact_mod_cast h)

theorem deg_nat_deg_abs_le_lem {f : K[X]} {e : ℕ} (h : f ≠ 0 → f.natDegree < e) : f.degree < e := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · exact deg_nat_deg_ne_zero_lem (h hf)

theorem deg_lt_of_nat_deg_lem {u f : K[X]} {e m e' : ℕ} (hu : u.natDegree ≤ m) (hf : f.degree < e)
    (h : e + m ≤ e') :
    (u * f).degree < e' := by
  refine deg_nat_deg_abs_le_lem fun h0 => ?_
  have := (natDegree_lt_iff_degree_lt (right_ne_zero_of_mul h0)).2 hf
  have := natDegree_mul_le (p := u) (q := f)
  omega

theorem matrix_deg_nat_deg_le_lem {i e : ℕ} (h : i < e) : (X ^ i : K[X]).degree < e :=
  deg_nat_deg_ne_zero_lem (by rw [natDegree_X_pow]; exact h)

theorem matrix_nat_deg_le_lem_2 (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : (matrixMatrixDef_274 g i).natDegree ≤ 1 :=
  natDegree_linear_le

theorem matrix_nat_deg_le_lem_4 (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) (n : ℕ) :
    (matrixMatrixDef_274 g i ^ n).natDegree ≤ n :=
  by simpa using natDegree_pow_le_of_le n (matrix_nat_deg_le_lem_2 g i)

def matrix_linear_eq_of_mvpoly_poly_lem (g : Matrix (Fin 2) (Fin 2) K) (e j : ℕ) : K[X] := matrixMatrixDef_274 g 0 ^ j * matrixMatrixDef_274 g 1 ^ (e - 1 - j)

theorem deg_lt_of_matrix_lem_2 (g : Matrix (Fin 2) (Fin 2) K) {e j : ℕ} (h : j < e) :
    (matrixMatrixDef_274 g 1 ^ (e - 1 - j)).degree < (e - j : ℕ) :=
  deg_nat_deg_ne_zero_lem ((matrix_nat_deg_le_lem_4 g 1 _).trans_lt (by omega))

theorem matrix_det_deg_exists_lem (g : Matrix (Fin 2) (Fin 2) K) {e j : ℕ} (h : j < e) : (matrix_linear_eq_of_mvpoly_poly_lem g e j).degree < e :=
  deg_lt_of_nat_deg_lem (matrix_nat_deg_le_lem_4 g 0 j) (deg_lt_of_matrix_lem_2 g h) (by omega)

theorem sum_eq_of_matrix_det_lem_8 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {e : ℕ} {f : K[X]}
    (hf : f.degree < e) :
    ∃ c : Fin e → K, f = ∑ j, c j • matrix_linear_eq_of_mvpoly_poly_lem g e j := by
  classical
  obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (det_ne_zero_of_matrix_lem_50 hg e)))
    fun i : Fin e => f.coeff i
  refine ⟨c, ext fun n => ?_⟩
  rw [finsetSum_coeff]
  simp only [coeff_smul, smul_eq_mul]
  by_cases hn : n < e
  · simp [← congrFun hc ⟨n, hn⟩, Matrix.mulVec, dotProduct, matrixDef_736, matrix_linear_eq_of_mvpoly_poly_lem, mul_comm]
  · have hn : (e : WithBot ℕ) ≤ n := by exact_mod_cast not_lt.1 hn
    simp [coeff_eq_zero_of_degree_lt (hf.trans_le hn),
      fun j : Fin e => coeff_eq_zero_of_degree_lt ((matrix_det_deg_exists_lem g j.2).trans_le hn)]

def suppCoeffDef (e : ℕ) (f : K[X]) (w : M.W) : Fin e → M.W := fun r => f.coeff r • w
def matrixCoeffDef_4 (T : K[X] →ₗ[K] K[X]) (e e' : ℕ) : Matrix (Fin e') (Fin e) K :=
  fun r i => (T (X ^ (i : ℕ))).coeff r

theorem artin_galois_eq_lem_86 (e : ℕ) (c : K) (f : K[X]) (w : M.W) : suppCoeffDef e (c • f) w = c • suppCoeffDef e f w := by
  funext r
  simp [suppCoeffDef, mul_smul]

theorem sum_mem_lem_232 {J : Type*} (s : Finset J) (e : ℕ) (f : J → K[X]) (w : M.W) :
    suppCoeffDef e (∑ j ∈ s, f j) w = ∑ j ∈ s, suppCoeffDef e (f j) w := by
  funext r
  simp [suppCoeffDef, finsetSum_coeff, Finset.sum_smul]

theorem coeff_deg_sum_lt_lem_2 (u : K[X]) (e e' : ℕ) : matrixCoeffDef_6 u e e' = matrixCoeffDef_4 (LinearMap.mulLeft K u) e e' := rfl

theorem coeff_eq_of_deg_sum_lem_2 (T : K[X] →ₗ[K] K[X]) {e : ℕ} {f : K[X]} (hf : f.degree < e) (r : ℕ) :
    ∑ i : Fin e, (T (X ^ (i : ℕ))).coeff r * f.coeff i = (T f).coeff r := by
  by_cases h0 : f = 0
  · simp [h0]
  have hn := (natDegree_lt_iff_degree_lt h0).2 hf
  conv_rhs => rw [as_sum_range' f e hn]
  simp [finsetSum_coeff, Finset.sum_range, ← smul_X_eq_monomial, mul_comm]

theorem matrix_linear_eq_of_deg_lem_2 (T : K[X] →ₗ[K] K[X]) {e : ℕ} (e' : ℕ) {f : K[X]} (hf : f.degree < e)
    (w : M.W) :
    arithmeticAction M.W (matrixCoeffDef_4 T e e') (suppCoeffDef e f w) = suppCoeffDef e' (T f) w := by
  funext r
  simp only [matrix_sum_iff_lem_12, matrixCoeffDef_4, suppCoeffDef, smul_smul, ← Finset.sum_smul, coeff_eq_of_deg_sum_lem_2 T hf]

theorem matrix_linear_eq_of_deg_lem (S T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (e'' : ℕ)
    (h : ∀ i < e, (T (X ^ i)).degree < e') :
    matrixCoeffDef_4 S e' e'' * matrixCoeffDef_4 T e e' = matrixCoeffDef_4 (S ∘ₗ T) e e'' := by
  ext r i
  simp only [Matrix.mul_apply, matrixCoeffDef_4, LinearMap.comp_apply]
  exact coeff_eq_of_deg_sum_lem_2 S (h i i.2) r

theorem matrix_linear_eq_of_deg_lem_8 (S T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (e'' : ℕ)
    (h : ∀ i < e, (T (X ^ i)).degree < e')
    (A : M.Sub (Fin e)) :
    (A.map (matrixCoeffDef_4 T e e')).map (matrixCoeffDef_4 S e' e'') = A.map (matrixCoeffDef_4 (S ∘ₗ T) e e'') := by
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, matrix_linear_eq_of_deg_lem S T e'' h]

theorem matrix_linear_eq_of_nat_deg_lem_4 (u v : K[X]) {e e' : ℕ} (e'' : ℕ) (h : e + u.natDegree ≤ e')
    (A : M.Sub (Fin e)) :
    (A.map (matrixCoeffDef_6 u e e')).map (matrixCoeffDef_6 v e' e'') = A.map (matrixCoeffDef_6 (v * u) e e'') := by
  simp only [coeff_deg_sum_lt_lem_2]
  rw [matrix_linear_eq_of_deg_lem_8 _ _ e'' fun i hi => deg_lt_of_nat_deg_lem le_rfl (matrix_deg_nat_deg_le_lem hi) h]
  congr 2
  exact LinearMap.ext fun p => by simp

theorem matrix_coeff_sum_mem_lem (e : ℕ) : matrixCoeffDef_4 (LinearMap.id : K[X] →ₗ[K] K[X]) e e = 1 := by
  ext r i
  simp [matrixCoeffDef_4, Matrix.one_apply, coeff_X_pow, Fin.val_inj]

theorem sum_mem_lem_1248 {J : Type*} (s : Finset J) (T : J → K[X] →ₗ[K] K[X]) (e e' : ℕ) :
    matrixCoeffDef_4 (∑ j ∈ s, T j) e e' = ∑ j ∈ s, matrixCoeffDef_4 (T j) e e' := by
  ext r i
  simp [matrixCoeffDef_4, Matrix.sum_apply, LinearMap.sum_apply, finsetSum_coeff]

theorem sum_mem_of_matrix_lem_2 {ι κ J : Type} [Fintype ι] (s : Finset J) (t : J → Matrix κ ι K) (x : ι → M.W) :
    arithmeticAction M.W (∑ j ∈ s, t j) x = ∑ j ∈ s, arithmeticAction M.W (t j) x := by
  ext k
  simp only [matrix_sum_iff_lem_12, Finset.sum_apply, Matrix.sum_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem matrix_linear_prop_of_matrix_sum_lem_4 (g : Matrix (Fin 2) (Fin 2) K) (e : ℕ) (x : Fin e → M.W) :
    arithmeticAction M.W (matrixDef_736 g e) x = ∑ i : Fin e, suppCoeffDef e (matrix_linear_eq_of_mvpoly_poly_lem g e i) (x i) := by
  funext r
  rw [matrix_sum_iff_lem_12, Finset.sum_apply]
  rfl

def complex_analytic_mem_lem (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) (e : ℕ) : M.Sub (Fin e) :=
  (sum_eq_of_has_deriv_lem fun j : Fin e => A j).map (matrixDef_736 g e)

theorem matrix_lt_lem_100 (A : ℕ → M.Sub Unit) (e : ℕ) : complex_analytic_mem_lem 1 A e = sum_eq_of_has_deriv_lem fun j : Fin e => A j := by
  simp only [complex_analytic_mem_lem, matrix_det_coeff_ne_zero_lem, CoreArithmeticNs170.Sub.matrix_eq_lem]

theorem matrix_linear_mem_of_matrix_lem_30 (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) {e j : ℕ} (hj : j < e)
    {w : M.W}
    (hw : (fun _ => w) ∈ (A j).1) : suppCoeffDef e (matrix_linear_eq_of_mvpoly_poly_lem g e j) w ∈ (complex_analytic_mem_lem g A e).1 := by
  classical
  rw [complex_analytic_mem_lem, CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6]
  refine ⟨Pi.single (⟨j, hj⟩ : Fin e) w, (matrix_linear_iff_lem_502 _ _).2 fun i => ?_, ?_⟩
  · rcases eq_or_ne i ⟨j, hj⟩ with rfl | hi
    · simpa using hw
    · convert (A i).1.zero_mem using 1
      exact funext fun _ => by simp [Pi.single_eq_of_ne hi]
  · rw [matrix_linear_prop_of_matrix_sum_lem_4, Fintype.sum_eq_single (⟨j, hj⟩ : Fin e)]
    · simp
    exact fun i hi => funext fun r => by simp [suppCoeffDef, Pi.single_eq_of_ne hi]

theorem matrix_linear_mem_of_matrix_det_lem_6 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (A : ℕ → M.Sub Unit)
    {e i : ℕ} {w : M.W}
    (hw : ∀ r, i ≤ r → (fun _ => w) ∈ (A r).1) {f : K[X]} (hf : f.degree < (e - i : ℕ)) :
    suppCoeffDef e (matrixMatrixDef_274 g 0 ^ i * f) w ∈ (complex_analytic_mem_lem g A e).1 := by
  obtain ⟨c, rfl⟩ := sum_eq_of_matrix_det_lem_8 hg hf
  rw [Finset.mul_sum, sum_mem_lem_232]
  refine (complex_analytic_mem_lem g A e).1.sum_mem fun k _ => ?_
  have hk : i + k < e := by have := k.2; omega
  have hb : matrixMatrixDef_274 g 0 ^ i * (c k • matrix_linear_eq_of_mvpoly_poly_lem g (e - i) k) = c k • matrix_linear_eq_of_mvpoly_poly_lem g e (i + k) := by
    simp only [mul_smul_comm, matrix_linear_eq_of_mvpoly_poly_lem, ← mul_assoc, ← pow_add,
      show e - i - 1 - (k : ℕ) = e - 1 - (i + k) by omega]
  rw [hb, artin_galois_eq_lem_86]
  exact (complex_analytic_mem_lem g A e).1.smul_mem _ (matrix_linear_mem_of_matrix_lem_30 g A hk (hw _ (Nat.le_add_right i k)))

theorem matrix_linear_le_of_matrix_lem_18 (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) (T : K[X] →ₗ[K] K[X])
    {e e' : ℕ}
    {B : M.Sub (Fin e')}
    (h : ∀ i < e, ∀ w, (fun _ => w) ∈ (A i).1 → suppCoeffDef e' (T (matrix_linear_eq_of_mvpoly_poly_lem g e i)) w ∈ B.1) :
    (complex_analytic_mem_lem g A e).map (matrixCoeffDef_4 T e e') ≤ B := by
  rw [complex_analytic_mem_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_46, CoreArithmeticNs170.Sub.matrix_iff_lem_18, CoreArithmeticNs170.Sub.convex_measure_iff_lem]
  intro x hx
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, core_arithmetic_eq_lem_24950, matrix_linear_prop_of_matrix_sum_lem_4, map_sum]
  refine B.1.sum_mem fun i _ => ?_
  rw [matrix_linear_eq_of_deg_lem_2 T e' (matrix_det_deg_exists_lem g i.2)]
  exact h i i.2 _ ((matrix_linear_iff_lem_502 _ x).1 hx i)

theorem matrix_linear_le_of_matrix_det_lem_34 (g : Matrix (Fin 2) (Fin 2) K) {g' : Matrix (Fin 2) (Fin 2) K}
    (hg' : g'.det ≠ 0)
    {A A' : ℕ → M.Sub Unit} (T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (σ : ℕ → ℕ)
    (hA : ∀ i r, σ i ≤ r → A i ≤ A' r)
    (h : ∀ i < e, ∃ f : K[X], f.degree < (e' - σ i : ℕ) ∧ T (matrix_linear_eq_of_mvpoly_poly_lem g e i) = matrixMatrixDef_274 g' 0 ^ σ i * f) :
    (complex_analytic_mem_lem g A e).map (matrixCoeffDef_4 T e e') ≤ complex_analytic_mem_lem g' A' e' := by
  refine matrix_linear_le_of_matrix_lem_18 g A T fun i hi w hw => ?_
  obtain ⟨f, hf, hT⟩ := h i hi
  rw [hT]
  exact matrix_linear_mem_of_matrix_det_lem_6 hg' A' (fun r hr => CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 (hA i r hr) hw) hf

private theorem nat_deg_le_lem_230 (e : ℕ) : matrixCoeffDef_6 (1 : K[X]) e e = 1 := by
  rw [coeff_deg_sum_lt_lem_2, LinearMap.mulLeft_one, matrix_coeff_sum_mem_lem]

private theorem core_arithmetic_le_of_nat_deg_lem {a : ConvexMeasureNs1988 M} {v : K[X]} (core_arithmetic_eq_lem_15176 : v.natDegree ≤ 1)
    (h : ∀ n, (a n).map (matrixCoeffDef_6 v n (n + 1)) ≤ a (n + 1)) (e d : ℕ) :
    (a e).map (matrixCoeffDef_6 (v ^ d) e (e + d)) ≤ a (e + d) := by
  induction d with
  | zero => rw [pow_zero, add_zero, nat_deg_le_lem_230, CoreArithmeticNs170.Sub.matrix_eq_lem]
  | succ d ih =>
    have := natDegree_pow_le_of_le d core_arithmetic_eq_lem_15176
    rw [pow_succ', ← matrix_linear_eq_of_nat_deg_lem_4 (e' := e + d) _ _ _ (by omega)]
    exact (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ ih).trans (h _)

theorem abs_le_lem_300 {a : ConvexMeasureNs1988 M} (h : a.ConvexMeasureNs82) {e e' : ℕ} (he : e ≤ e') :
    (a e).map (matrixCoeffDef_6 1 e e') ≤ a e' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  simpa using core_arithmetic_le_of_nat_deg_lem (v := 1) (by simp) (fun n => by simpa [matrix_coeff_eq_lem_4] using h 0 1 n) e d

theorem matrix_linear_le_lem_2082 {a : ConvexMeasureNs1988 M} (h : a.ConvexMeasureNs82) (i : ℕ) {e e' : ℕ} (he : e + i ≤ e') :
    (a e).map (matrixCoeffDef_6 (X ^ i) e e') ≤ a e' := by
  rw [← one_mul (X ^ i : K[X]), ← matrix_linear_eq_of_nat_deg_lem_4 (e' := e + i) _ _ _ (by simp)]
  exact (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (core_arithmetic_le_of_nat_deg_lem natDegree_X_le
    (fun n => by simpa [matrix_coeff_eq_lem_4] using h 1 0 n) e i)).trans (abs_le_lem_300 h he)

theorem matrix_linear_le_of_nat_deg_lem_4 {a : ConvexMeasureNs1988 M} (h : a.ConvexMeasureNs82) {u : K[X]} {e e' : ℕ} (he : e + u.natDegree ≤ e') :
    (a e).map (matrixCoeffDef_6 u e e') ≤ a e' := by
  have h_exists_hyp_268 : matrixCoeffDef_6 u e e' =
      ∑ k ∈ Finset.range (u.natDegree + 1), u.coeff k • matrixCoeffDef_6 (X ^ k) e e' := by
    ext r i
    simp only [matrixCoeffDef_6, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    conv_lhs => rw [u.as_sum_range_C_mul_X_pow]
    simp only [Finset.sum_mul, finsetSum_coeff, mul_assoc, coeff_C_mul]
  rw [CoreArithmeticNs170.Sub.matrix_iff_lem_18, CoreArithmeticNs170.Sub.convex_measure_iff_lem]
  intro x hx
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, h_exists_hyp_268, sum_mem_of_matrix_lem_2]
  refine (a e').1.sum_mem fun k hk => ?_
  rw [convex_measure_eq_lem_5700]
  refine (a e').1.smul_mem _
    (CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 (matrix_linear_le_lem_2082 h k ?_) (CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨x, hx, rfl⟩))
  have := Finset.mem_range.1 hk
  omega

end CoreArithmeticNs112
end ConvexMeasureNs2026
end PlacedTensorLiouville
