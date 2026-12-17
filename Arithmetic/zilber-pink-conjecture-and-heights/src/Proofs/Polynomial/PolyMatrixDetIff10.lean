module

public import Proofs.General.NnrealIInf
public import Proofs.Polynomial.PolyMatrixDet58
public import Proofs.Polynomial.PolyMatrixFinset9
public import Proofs.Matrix.MatrixDetFinsetIff
public import Proofs.Measure.MeasurePolyMatrixEq22
public import Proofs.MvPolynomial.MvpolyPolyMatrix161
public import Proofs.Measure.MeasurePolyMatrixLt2

@[expose] public section

noncomputable section
open Polynomial
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10033 AuxNs2650

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem aux_iff_lem_826 {J : Type} [Fintype J] {A : J → M.Sub Unit} {y : J → M.W} :
    y ∈ (aux_sym_3244 A).1 ↔ ∀ j, (fun _ : Unit => y j) ∈ (A j).1 := by
  classical
  unfold aux_sym_3244
  rw [AuxNs777.i_inf_iff_lem]
  refine forall_congr' fun j => ?_
  have h : aux_sym_47 M.W (fun (_ : Unit) (i : J) => if i = j then (1 : K) else 0) y = fun _ : Unit => y j := by
    funext u
    show ∑ i, (if i = j then (1 : K) else 0) • y i = y j
    simp
  show aux_sym_47 M.W _ y ∈ (A j).1 ↔ _
  rw [h]

theorem aux_eq_lem_4041 (U : ℕ → M.Sub Unit) (e : ℕ) :
    (aux_sym_140 U (e + 1)).aux_sym_254 (auxDef_4167 (1 : K) 0 e) = aux_sym_140 (fun j => U (j + 1)) e := by
  have hX : auxDef_4167 (1 : K) 0 e = polyMatrixCoeffDef_3 (X ^ 1 : K[X]) e (e + 1) := by
    rw [aux_sym_1805]; simp
  ext x
  show aux_sym_47 M.W (auxDef_4167 (1 : K) 0 e) x ∈ (aux_sym_140 U (e + 1)).1 ↔ x ∈ (aux_sym_140 (fun j => U (j + 1)) e).1
  rw [hX, poly_eq_lem_30]
  simp only [aux_sym_140]
  rw [aux_iff_lem_826, aux_iff_lem_826, Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    exact (U 0).1.zero_mem

theorem eq_of_matrix_det_lem_9 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (U : ℕ → M.Sub Unit) (e : ℕ) :
    (aux_sym_118 g U (e + 1)).aux_sym_254 (auxDef_4167 (g 0 0) (g 0 1) e) = aux_sym_118 g (fun j => U (j + 1)) e := by
  have hF : ∀ n, IsUnit (matrixDef_277 g n).det := fun n => (det_ne_zero_of_matrix_lem_22 hg n).isUnit
  have key : auxDef_4167 (g 0 0) (g 0 1) e * matrixDef_277 g e = matrixDef_277 g (e + 1) * auxDef_4167 (1 : K) 0 e := by
    rw [det_eq_lem_37 hg]
    have h1 : (g 0 0 * g 1 1 - g 0 1 * g 1 0) / g.det = 1 := by
      rw [← Matrix.det_fin_two]; exact div_self hg
    have h2 : (g 0 0 * g 0 1 - g 0 1 * g 0 0) / g.det = 0 := by
      rw [mul_comm (g 0 0) (g 0 1), sub_self, zero_div]
    rw [h1, h2]
  have aux_sym_4918 : (matrixDef_277 g (e + 1))⁻¹ * auxDef_4167 (g 0 0) (g 0 1) e = auxDef_4167 (1 : K) 0 e * (matrixDef_277 g e)⁻¹ := by
    calc (matrixDef_277 g (e + 1))⁻¹ * auxDef_4167 (g 0 0) (g 0 1) e
        = (matrixDef_277 g (e + 1))⁻¹ * (auxDef_4167 (g 0 0) (g 0 1) e * matrixDef_277 g e) * (matrixDef_277 g e)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hF e), Matrix.mul_one]
      _ = auxDef_4167 (1 : K) 0 e * (matrixDef_277 g e)⁻¹ := by
          rw [key, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hF (e + 1)), Matrix.one_mul]
  simp only [aux_sym_118]
  rw [AuxStruct26.Sub.eq_of_matrix_lem_882 (Matrix.mul_nonsing_inv _ (hF (e + 1))) (Matrix.nonsing_inv_mul _ (hF (e + 1))),
    AuxStruct26.Sub.eq_of_matrix_lem_882 (Matrix.mul_nonsing_inv _ (hF e)) (Matrix.nonsing_inv_mul _ (hF e)),
    AuxStruct26.Sub.aux_eq_lem_255, aux_sym_4918, ← AuxStruct26.Sub.aux_eq_lem_255, aux_eq_lem_4041]

theorem eq_of_matrix_det_lem_59 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) :
    ∀ (m : ℕ) (U : ℕ → M.Sub Unit) (e e'' : ℕ), e'' = e + m →
      (aux_sym_118 g U e'').aux_sym_254 (polyMatrixCoeffDef_3 (polyMatrixDef_9 g 0 ^ m) e e'') = aux_sym_118 g (fun j => U (j + m)) e := by
  intro m
  induction m with
  | zero =>
    intro U e e'' h
    subst h
    rw [pow_zero]
    rw [AuxNs777.aux_sym_7607, AuxStruct26.Sub.aux_lem_27450]
    rfl
  | succ m ih =>
    intro U e e'' h
    subst h
    have hp : (polyMatrixDef_9 g 0 ^ m).natDegree + e ≤ e + m := by
      have := AuxNs1672.poly_le_of_matrix_lem_3 g 0 m; omega
    rw [pow_succ', ← AuxNs777.eq_of_poly_lem_68 (polyMatrixDef_9 g 0) hp (e + (m + 1)), ← AuxStruct26.Sub.aux_eq_lem_255]
    have hl : polyMatrixCoeffDef_3 (polyMatrixDef_9 g 0) (e + m) (e + (m + 1)) = auxDef_4167 (g 0 0) (g 0 1) (e + m) :=
      (aux_sym_1805 _ _ _).symm
    rw [hl]
    erw [eq_of_matrix_det_lem_9 hg U (e + m)]
    rw [ih (fun j => U (j + 1)) e (e + m) rfl]
    congr 1

theorem eq_of_matrix_det_lem_60 {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {U : ℕ → M.Sub Unit}
    (hU : Monotone U) (h : g 0 0 * g' 0 1 - g 0 1 * g' 0 0 ≠ 0) :
    ∀ (m e e'' : ℕ), e'' = e + m → (aux_sym_118 g U e'').aux_sym_254 (polyMatrixCoeffDef_3 (polyMatrixDef_9 g' 0 ^ m) e e'') = aux_sym_118 g U e := by
  intro m
  induction m with
  | zero =>
    intro e e'' h
    subst h
    rw [pow_zero]
    rw [AuxNs777.aux_sym_7607, AuxStruct26.Sub.aux_lem_27450]
  | succ m ih =>
    intro e e'' h
    subst h
    have hp : (polyMatrixDef_9 g' 0 ^ m).natDegree + e ≤ e + m := by
      have := AuxNs1672.poly_le_of_matrix_lem_3 g' 0 m; omega
    rw [pow_succ', ← AuxNs777.eq_of_poly_lem_68 (polyMatrixDef_9 g' 0) hp (e + (m + 1)), ← AuxStruct26.Sub.aux_eq_lem_255]
    have hl : polyMatrixCoeffDef_3 (polyMatrixDef_9 g' 0) (e + m) (e + (m + 1)) = auxDef_4167 (g' 0 0) (g' 0 1) (e + m) :=
      (aux_sym_1805 _ _ _).symm
    rw [hl]
    erw [eq_of_det_lem_4 hg hU h (e + m)]
    exact ih e (e + m) rfl

theorem sum_prod_eq_of_matrix_lem {k : ℕ} {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {U : ℕ → M.Sub Unit}
    (hU : Monotone U) (aux_sym_7356 : Fin k → Matrix (Fin 2) (Fin 2) K) (s : Fin k → ℕ) (S : Finset (Fin k))
    (hS : ∀ w ∈ S, g 0 0 * aux_sym_7356 w 0 1 - g 0 1 * aux_sym_7356 w 0 0 ≠ 0) :
    ∀ (e e'' : ℕ), e'' = e + ∑ w ∈ S, s w →
      (aux_sym_118 g U e'').aux_sym_254 (polyMatrixCoeffDef_3 (∏ w ∈ S, polyMatrixDef_9 (aux_sym_7356 w) 0 ^ s w) e e'') = aux_sym_118 g U e := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro e e'' h
    simp only [Finset.sum_empty, add_zero] at h
    subst h
    rw [Finset.prod_empty, AuxNs777.aux_sym_7607, AuxStruct26.Sub.aux_lem_27450]
  | @insert a S ha ih =>
    intro e e'' h
    rw [Finset.sum_insert ha] at h
    rw [Finset.prod_insert ha]
    have hp : (∏ w ∈ S, polyMatrixDef_9 (aux_sym_7356 w) 0 ^ s w).natDegree + e ≤ e + ∑ w ∈ S, s w := by
      have h1 := Polynomial.natDegree_prod_le S (fun w => polyMatrixDef_9 (aux_sym_7356 w) 0 ^ s w)
      have h2 : ∑ w ∈ S, (polyMatrixDef_9 (aux_sym_7356 w) 0 ^ s w).natDegree ≤ ∑ w ∈ S, s w :=
        Finset.sum_le_sum fun w _ => AuxNs1672.poly_le_of_matrix_lem_3 _ 0 _
      omega
    rw [← AuxNs777.eq_of_poly_lem_68 _ hp e'', ← AuxStruct26.Sub.aux_eq_lem_255,
      eq_of_matrix_det_lem_60 hg hU (hS a (Finset.mem_insert_self a S)) (s a) (e + ∑ w ∈ S, s w) e''
        (by omega)]
    exact ih (fun w hw => hS w (Finset.mem_insert_of_mem hw)) e _ rfl

end aux_sym_9833
