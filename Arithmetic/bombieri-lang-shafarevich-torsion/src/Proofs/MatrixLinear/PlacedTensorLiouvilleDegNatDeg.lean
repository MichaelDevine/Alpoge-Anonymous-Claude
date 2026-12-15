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
  · exact WithBot.bot_lt_coe e
  · exact deg_nat_deg_ne_zero_lem (h hf)

theorem deg_lt_of_nat_deg_lem {u f : K[X]} {e m e' : ℕ} (hu : u.natDegree ≤ m) (hf : f.degree < e) (h : e + m ≤ e') :
    (u * f).degree < e' := deg_nat_deg_abs_le_lem fun coeff_ne_zero_of_val_lem => by
  have := (natDegree_lt_iff_degree_lt (right_ne_zero_of_mul coeff_ne_zero_of_val_lem)).2 hf
  have := natDegree_mul_le (p := u) (q := f)
  omega

theorem matrix_deg_nat_deg_le_lem {i e : ℕ} (h : i < e) : (X ^ i : K[X]).degree < e := deg_nat_deg_ne_zero_lem (by simpa using h)

theorem matrix_nat_deg_le_lem_2 (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : (matrixMatrixDef_274 g i).natDegree ≤ 1 := natDegree_linear_le

theorem matrix_nat_deg_le_lem_4 (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) (n : ℕ) : (matrixMatrixDef_274 g i ^ n).natDegree ≤ n := by
  simpa using natDegree_pow_le_of_le n (matrix_nat_deg_le_lem_2 g i)

def matrix_linear_eq_of_mvpoly_poly_lem (g : Matrix (Fin 2) (Fin 2) K) (e j : ℕ) : K[X] := matrixMatrixDef_274 g 0 ^ j * matrixMatrixDef_274 g 1 ^ (e - 1 - j)

theorem deg_lt_of_matrix_lem_2 (g : Matrix (Fin 2) (Fin 2) K) {e j : ℕ} (h : j < e) : (matrixMatrixDef_274 g 1 ^ (e - 1 - j)).degree < (e - j : ℕ) :=
  deg_nat_deg_ne_zero_lem (by have := matrix_nat_deg_le_lem_4 g 1 (e - 1 - j); omega)

theorem matrix_det_deg_exists_lem (g : Matrix (Fin 2) (Fin 2) K) {e j : ℕ} (h : j < e) : (matrix_linear_eq_of_mvpoly_poly_lem g e j).degree < e :=
  deg_lt_of_nat_deg_lem (matrix_nat_deg_le_lem_4 g 0 j) (deg_lt_of_matrix_lem_2 g h) (by omega)

theorem sum_eq_of_matrix_det_lem_8 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {e : ℕ} {f : K[X]} (hf : f.degree < e) :
    ∃ c : Fin e → K, f = ∑ j, c j • matrix_linear_eq_of_mvpoly_poly_lem g e j := by
  have hu : IsUnit (matrixDef_736 g e).det := (det_ne_zero_of_matrix_lem_50 hg e).isUnit
  refine ⟨(matrixDef_736 g e)⁻¹.mulVec fun i => f.coeff i, ?_⟩
  ext n
  rw [finsetSum_coeff]
  rcases lt_or_ge n e with hn | hn
  · have : (matrixDef_736 g e).mulVec ((matrixDef_736 g e)⁻¹.mulVec fun i => f.coeff i) ⟨n, hn⟩ = f.coeff n := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    rw [← this, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by simp [matrixDef_736, matrix_linear_eq_of_mvpoly_poly_lem, mul_comm]
  · rw [(degree_lt_iff_coeff_zero f e).1 hf n hn]
    exact (Finset.sum_eq_zero fun j _ => by
      rw [coeff_smul, (degree_lt_iff_coeff_zero _ e).1 (matrix_det_deg_exists_lem g j.2) n hn, smul_zero]).symm

def suppCoeffDef (e : ℕ) (f : K[X]) (w : M.W) : Fin e → M.W := fun r => f.coeff r • w
def matrixCoeffDef_4 (T : K[X] →ₗ[K] K[X]) (e e' : ℕ) : Matrix (Fin e') (Fin e) K := fun r i => (T (X ^ (i : ℕ))).coeff r

theorem artin_galois_eq_lem_86 (e : ℕ) (c : K) (f : K[X]) (w : M.W) : suppCoeffDef e (c • f) w = c • suppCoeffDef e f w := by
  funext r; simp [suppCoeffDef, mul_smul]
theorem sum_mem_lem_232 {J : Type*} (s : Finset J) (e : ℕ) (f : J → K[X]) (w : M.W) :
    suppCoeffDef e (∑ j ∈ s, f j) w = ∑ j ∈ s, suppCoeffDef e (f j) w := by
  funext r; simp [suppCoeffDef, finsetSum_coeff, Finset.sum_smul]

theorem coeff_deg_sum_lt_lem_2 (u : K[X]) (e e' : ℕ) : matrixCoeffDef_6 u e e' = matrixCoeffDef_4 (LinearMap.mulLeft K u) e e' := rfl

theorem coeff_eq_of_deg_sum_lem_2 (T : K[X] →ₗ[K] K[X]) {e : ℕ} {f : K[X]} (hf : f.degree < e) (r : ℕ) :
    ∑ i : Fin e, (T (X ^ (i : ℕ))).coeff r * f.coeff i = (T f).coeff r := by
  have : f = ∑ i : Fin e, f.coeff i • X ^ (i : ℕ) := by
    rw [sum_fin (fun i a => a • (X : K[X]) ^ i) (by simp) hf]
    simpa only [smul_eq_C_mul] using (sum_C_mul_X_pow_eq f).symm
  conv_rhs => rw [this]
  simp [finsetSum_coeff, mul_comm]

theorem matrix_linear_eq_of_deg_lem_2 (T : K[X] →ₗ[K] K[X]) {e : ℕ} (e' : ℕ) {f : K[X]} (hf : f.degree < e) (w : M.W) :
    arithmeticAction M.W (matrixCoeffDef_4 T e e') (suppCoeffDef e f w) = suppCoeffDef e' (T f) w := by
  funext r
  simp only [matrix_sum_iff_lem_12, matrixCoeffDef_4, suppCoeffDef, ← mul_smul, ← Finset.sum_smul, coeff_eq_of_deg_sum_lem_2 T hf]

theorem matrix_linear_eq_of_deg_lem (S T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (e'' : ℕ) (h : ∀ i < e, (T (X ^ i)).degree < e') :
    matrixCoeffDef_4 S e' e'' * matrixCoeffDef_4 T e e' = matrixCoeffDef_4 (S ∘ₗ T) e e'' := by
  ext r i
  exact coeff_eq_of_deg_sum_lem_2 S (h i i.2) r

theorem matrix_linear_eq_of_deg_lem_8 (S T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (e'' : ℕ) (h : ∀ i < e, (T (X ^ i)).degree < e')
    (A : M.Sub (Fin e)) : (A.map (matrixCoeffDef_4 T e e')).map (matrixCoeffDef_4 S e' e'') = A.map (matrixCoeffDef_4 (S ∘ₗ T) e e'') := by
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, matrix_linear_eq_of_deg_lem S T e'' h]

theorem matrix_linear_eq_of_nat_deg_lem_4 (u v : K[X]) {e e' : ℕ} (e'' : ℕ) (h : e + u.natDegree ≤ e') (A : M.Sub (Fin e)) :
    (A.map (matrixCoeffDef_6 u e e')).map (matrixCoeffDef_6 v e' e'') = A.map (matrixCoeffDef_6 (v * u) e e'') := by
  rw [coeff_deg_sum_lt_lem_2, coeff_deg_sum_lt_lem_2, coeff_deg_sum_lt_lem_2, matrix_linear_eq_of_deg_lem_8 _ _ _ fun i hi => deg_lt_of_nat_deg_lem le_rfl (matrix_deg_nat_deg_le_lem hi) h,
    LinearMap.mulLeft_mul]

theorem matrix_coeff_sum_mem_lem (e : ℕ) : matrixCoeffDef_4 (LinearMap.id : K[X] →ₗ[K] K[X]) e e = 1 := by
  ext r i
  simp [matrixCoeffDef_4, coeff_X_pow, Matrix.one_apply, Fin.val_inj]

theorem sum_mem_lem_1248 {J : Type*} (s : Finset J) (T : J → K[X] →ₗ[K] K[X]) (e e' : ℕ) :
    matrixCoeffDef_4 (∑ j ∈ s, T j) e e' = ∑ j ∈ s, matrixCoeffDef_4 (T j) e e' := by
  ext r i
  simp [matrixCoeffDef_4, finsetSum_coeff, Matrix.sum_apply]

theorem sum_mem_of_matrix_lem_2 {ι κ J : Type} [Fintype ι] (s : Finset J) (t : J → Matrix κ ι K) (x : ι → M.W) :
    arithmeticAction M.W (∑ j ∈ s, t j) x = ∑ j ∈ s, arithmeticAction M.W (t j) x := by
  funext r
  simp only [matrix_sum_iff_lem_12, Matrix.sum_apply, Finset.sum_smul, Finset.sum_apply]
  exact Finset.sum_comm

theorem matrix_linear_prop_of_matrix_sum_lem_4 (g : Matrix (Fin 2) (Fin 2) K) (e : ℕ) (x : Fin e → M.W) :
    arithmeticAction M.W (matrixDef_736 g e) x = ∑ i : Fin e, suppCoeffDef e (matrix_linear_eq_of_mvpoly_poly_lem g e i) (x i) := by
  funext r
  simp only [matrix_sum_iff_lem_12, Finset.sum_apply]
  rfl

def complex_analytic_mem_lem (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) (e : ℕ) : M.Sub (Fin e) :=
  (sum_eq_of_has_deriv_lem fun j : Fin e => A j).map (matrixDef_736 g e)

theorem matrix_lt_lem_100 (A : ℕ → M.Sub Unit) (e : ℕ) : complex_analytic_mem_lem 1 A e = sum_eq_of_has_deriv_lem fun j : Fin e => A j := by
  rw [complex_analytic_mem_lem, matrix_det_coeff_ne_zero_lem, CoreArithmeticNs170.Sub.matrix_eq_lem]

theorem matrix_linear_mem_of_matrix_lem_30 (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) {e j : ℕ} (hj : j < e) {w : M.W}
    (hw : (fun _ => w) ∈ (A j).1) : suppCoeffDef e (matrix_linear_eq_of_mvpoly_poly_lem g e j) w ∈ (complex_analytic_mem_lem g A e).1 := by
  refine ⟨Pi.single ⟨j, hj⟩ w, (matrix_linear_iff_lem_502 _ _).2 fun i => ?_, ?_⟩
  · by_cases h : i = ⟨j, hj⟩
    · simpa [h] using hw
    · rw [Pi.single_eq_of_ne h]; exact (A i).1.zero_mem
  · rw [matrix_linear_prop_of_matrix_sum_lem_4, Finset.sum_eq_single ⟨j, hj⟩ (fun i _ h => ?_) (by simp), Pi.single_eq_same]
    funext r; simp [suppCoeffDef, h]

theorem matrix_linear_mem_of_matrix_det_lem_6 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (A : ℕ → M.Sub Unit) {e i : ℕ} {w : M.W}
    (hw : ∀ r, i ≤ r → (fun _ => w) ∈ (A r).1) {f : K[X]} (hf : f.degree < (e - i : ℕ)) :
    suppCoeffDef e (matrixMatrixDef_274 g 0 ^ i * f) w ∈ (complex_analytic_mem_lem g A e).1 := by
  obtain ⟨c, rfl⟩ := sum_eq_of_matrix_det_lem_8 hg hf
  rw [Finset.mul_sum, sum_mem_lem_232]
  refine Submodule.sum_mem _ fun j _ => ?_
  have hj := j.2
  have : matrixMatrixDef_274 g 0 ^ i * matrix_linear_eq_of_mvpoly_poly_lem g (e - i) j = matrix_linear_eq_of_mvpoly_poly_lem g e (i + j) := by
    rw [matrix_linear_eq_of_mvpoly_poly_lem, matrix_linear_eq_of_mvpoly_poly_lem, pow_add, mul_assoc, show e - i - 1 - j = e - 1 - (i + j) by omega]
  rw [mul_smul_comm, artin_galois_eq_lem_86, this]
  exact Submodule.smul_mem _ _ (matrix_linear_mem_of_matrix_lem_30 g A (by omega) (hw _ (by omega)))

theorem matrix_linear_le_of_matrix_lem_18 (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) (T : K[X] →ₗ[K] K[X]) {e e' : ℕ}
    {B : M.Sub (Fin e')} (h : ∀ i < e, ∀ w, (fun _ => w) ∈ (A i).1 → suppCoeffDef e' (T (matrix_linear_eq_of_mvpoly_poly_lem g e i)) w ∈ B.1) :
    (complex_analytic_mem_lem g A e).map (matrixCoeffDef_4 T e e') ≤ B := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  rw [matrix_linear_prop_of_matrix_sum_lem_4, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [matrix_linear_eq_of_deg_lem_2 T e' (matrix_det_deg_exists_lem g i.2)]
  exact h i i.2 _ ((matrix_linear_iff_lem_502 _ _).1 hx i)

theorem matrix_linear_le_of_matrix_det_lem_34 (g : Matrix (Fin 2) (Fin 2) K) {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0)
    {A A' : ℕ → M.Sub Unit} (T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (σ : ℕ → ℕ) (hA : ∀ i r, σ i ≤ r → A i ≤ A' r)
    (h : ∀ i < e, ∃ f : K[X], f.degree < (e' - σ i : ℕ) ∧ T (matrix_linear_eq_of_mvpoly_poly_lem g e i) = matrixMatrixDef_274 g' 0 ^ σ i * f) :
    (complex_analytic_mem_lem g A e).map (matrixCoeffDef_4 T e e') ≤ complex_analytic_mem_lem g' A' e' := by
  refine matrix_linear_le_of_matrix_lem_18 g A T fun i hi w hw => ?_
  obtain ⟨f, hf, e⟩ := h i hi
  rw [e]
  exact matrix_linear_mem_of_matrix_det_lem_6 hg' A' (fun r hr => hA i r hr hw) hf

theorem abs_le_lem_300 {a : ConvexMeasureNs1988 M} (h : a.ConvexMeasureNs82) {e e' : ℕ} (he : e ≤ e') : (a e).map (matrixCoeffDef_6 1 e e') ≤ a e' := by
  induction e', he using Nat.le_induction with
  | base => rw [coeff_deg_sum_lt_lem_2, LinearMap.mulLeft_one, matrix_coeff_sum_mem_lem, CoreArithmeticNs170.Sub.matrix_eq_lem]
  | succ n hn ih =>
    have := (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ ih).trans (h 0 1 n)
    rw [matrix_coeff_eq_lem_4, matrix_linear_eq_of_nat_deg_lem_4 _ _ _ (by simpa using hn)] at this
    simpa using this

theorem matrix_linear_le_lem_2082 {a : ConvexMeasureNs1988 M} (h : a.ConvexMeasureNs82) (i : ℕ) {e e' : ℕ} (he : e + i ≤ e') :
    (a e).map (matrixCoeffDef_6 (X ^ i) e e') ≤ a e' := by
  induction i generalizing e with
  | zero => simpa using abs_le_lem_300 h he
  | succ i ih =>
    have := (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (h 1 0 e)).trans (ih (e := e + 1) (by omega))
    rw [matrix_coeff_eq_lem_4, matrix_linear_eq_of_nat_deg_lem_4 _ _ _ (by simp)] at this
    simpa [pow_succ] using this

theorem matrix_linear_le_of_nat_deg_lem_4 {a : ConvexMeasureNs1988 M} (h : a.ConvexMeasureNs82) {u : K[X]} {e e' : ℕ} (he : e + u.natDegree ≤ e') :
    (a e).map (matrixCoeffDef_6 u e e') ≤ a e' := by
  have : matrixCoeffDef_6 u e e' = ∑ i ∈ Finset.range (u.natDegree + 1), u.coeff i • matrixCoeffDef_6 (X ^ i) e e' := by
    ext r j
    conv_lhs => rw [matrixCoeffDef_6, u.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    simp [Matrix.sum_apply, matrixCoeffDef_6, mul_assoc]
  rintro _ ⟨x, hx, rfl⟩
  rw [this, sum_mem_of_matrix_lem_2]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [convex_measure_eq_lem_5700]
  exact Submodule.smul_mem _ _ (matrix_linear_le_lem_2082 h i (by have := Finset.mem_range.1 hi; omega) ⟨x, hx, rfl⟩)

end CoreArithmeticNs112
end ConvexMeasureNs2026
end PlacedTensorLiouville
