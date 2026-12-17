import Proofs.NumberField.NumberFieldMvpolyMatrixDefs6
import Proofs.Matrix.MatrixComplexContinuous2

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656

open MvPolynomial

namespace AuxNs6372

variable {g M : ℕ}

def mvpolyMatrixComplexDef_4 (τ : Matrix (Fin g) (Fin g) ℂ) (c : aux_sym_10374 g M × aux_sym_10374 g M)
    (P : MvPolynomial (Fin g) ℂ) (n : (Fin g → ℤ) × (Fin g → ℤ)) : ℂ :=
  eval (fun j => ((n.1 j + ((c.1.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) + Complex.I * ((n.2 j + ((c.2.1 j : ℕ) : ℝ) / M : ℝ) : ℂ))
      P *
    aux_sym_8395 τ (fun j => ((c.1.2 j : ℕ) : ℂ) / M) (fun j => n.1 j + ((c.1.1 j : ℕ) : ℝ) / M) *
    aux_sym_8395 τ (fun j => ((c.2.2 j : ℕ) : ℂ) / M) (fun j => n.2 j + ((c.2.1 j : ℕ) : ℝ) / M)

theorem sum_eq_of_mvpoly_matrix_lem_4 (τ : Matrix (Fin g) (Fin g) ℂ) (c : aux_sym_10374 g M × aux_sym_10374 g M)
    (P : MvPolynomial (Fin g) ℂ) : mvpolyMatrixComplexDef τ c P = ∑' n, mvpolyMatrixComplexDef_4 τ c P n := rfl

def matrixComplexMultisetDef_3 (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (e : aux_sym_10374 g M) (n : Fin g → ℤ) : ℂ :=
  auxDef_3497 s (fun j => n j + ((e.1 j : ℕ) : ℝ) / M) *
    aux_sym_8395 τ (fun j => ((e.2 j : ℕ) : ℂ) / M) (fun j => n j + ((e.1 j : ℕ) : ℝ) / M)

theorem sum_eq_of_matrix_complex_lem_29 (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (e : aux_sym_10374 g M) :
    matrixComplexMultisetDef_6 s M τ 0 e = ∑' n, matrixComplexMultisetDef_3 s τ e n := by
  unfold matrixComplexMultisetDef_6 matrixComplexMultisetDef_5 matrixComplexMultisetDef_3
  simp only [Pi.zero_apply, zero_add]

theorem norm_of_matrix_complex_lem_4 (s : Multiset (Fin g)) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ)
    (e : aux_sym_10374 g M) : Summable fun n => ‖matrixComplexMultisetDef_3 s τ e n‖ :=
  norm_of_matrix_complex_lem_3 s hτ _ _

theorem complex_card_eq_of_matrix_lem_2 {ι : Type} [DecidableEq ι] (s : Finset ι) (l : ι → Fin g)
    (τ : Matrix (Fin g) (Fin g) ℂ) (c : aux_sym_10374 g M × aux_sym_10374 g M) (n : (Fin g → ℤ) × (Fin g → ℤ)) :
    mvpolyMatrixComplexDef_4 τ c (∏ i ∈ s, X (l i)) n = ∑ t ∈ s.powerset, Complex.I ^ (s \ t).card *
      (matrixComplexMultisetDef_3 (t.val.map l) τ c.1 n.1 * matrixComplexMultisetDef_3 ((s \ t).val.map l) τ c.2 n.2) := by
  simp only [mvpolyMatrixComplexDef_4, matrixComplexMultisetDef_3, map_prod, eval_X]
  rw [Finset.prod_add, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  simp only [auxDef_3497, Multiset.map_map, Function.comp_def, ← Finset.prod_eq_multiset_prod]
  ring

theorem prod_mem_of_matrix_complex_lem_2 {ι : Type} [DecidableEq ι] (s : Finset ι) (l : ι → Fin g)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) (c : aux_sym_10374 g M × aux_sym_10374 g M) :
    Summable (mvpolyMatrixComplexDef_4 τ c (∏ i ∈ s, X (l i))) := by
  rw [funext (complex_card_eq_of_matrix_lem_2 s l τ c)]
  exact summable_sum fun t _ => (summable_mul_of_summable_norm (norm_of_matrix_complex_lem_4 _ hτ _)
    (norm_of_matrix_complex_lem_4 _ hτ _)).mul_left _

theorem eq_of_mvpoly_matrix_lem_2 (τ : Matrix (Fin g) (Fin g) ℂ) (c : aux_sym_10374 g M × aux_sym_10374 g M)
    (P Q : MvPolynomial (Fin g) ℂ) : mvpolyMatrixComplexDef_4 τ c (P + Q) = mvpolyMatrixComplexDef_4 τ c P + mvpolyMatrixComplexDef_4 τ c Q := by
  funext n
  simp only [mvpolyMatrixComplexDef_4, map_add, Pi.add_apply]
  ring

theorem eq_of_mvpoly_matrix_lem_27 (τ : Matrix (Fin g) (Fin g) ℂ) (c : aux_sym_10374 g M × aux_sym_10374 g M)
    (a : ℂ) (P : MvPolynomial (Fin g) ℂ) : mvpolyMatrixComplexDef_4 τ c (C a * P) = fun n => a * mvpolyMatrixComplexDef_4 τ c P n := by
  funext n
  simp only [mvpolyMatrixComplexDef_4, map_mul, eval_C]
  ring

theorem complex_finset_eq_lem_8 (m : Fin g →₀ ℕ) (a : ℂ) :
    monomial m a = C a * ∏ i ∈ Finset.univ.sigma fun j => Finset.range (m j), X (R := ℂ) i.1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Finset.prod_sigma]
  simp only [Finset.prod_const, Finset.card_range]

theorem of_mvpoly_matrix_lem_11 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ)
    (c : aux_sym_10374 g M × aux_sym_10374 g M) (P : MvPolynomial (Fin g) ℂ) :
    Summable (mvpolyMatrixComplexDef_4 τ c P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [complex_finset_eq_lem_8, eq_of_mvpoly_matrix_lem_27]
    exact (prod_mem_of_matrix_complex_lem_2 _ _ hτ c).mul_left a
  | add P Q hP hQ =>
    rw [eq_of_mvpoly_matrix_lem_2]
    exact hP.add hQ

end AuxNs6372

open AuxNs6372 in
theorem aux_lem_19047 : AuxNs6372 := by
  intro g M τ c hτ
  refine ⟨⟨fun P Q => ?_, fun a P => ?_⟩, fun ι _ s l => ?_⟩
  · rw [sum_eq_of_mvpoly_matrix_lem_4, sum_eq_of_mvpoly_matrix_lem_4, sum_eq_of_mvpoly_matrix_lem_4, eq_of_mvpoly_matrix_lem_2]
    exact (of_mvpoly_matrix_lem_11 hτ c P).tsum_add (of_mvpoly_matrix_lem_11 hτ c Q)
  · rw [sum_eq_of_mvpoly_matrix_lem_4, sum_eq_of_mvpoly_matrix_lem_4, smul_eq_C_mul, eq_of_mvpoly_matrix_lem_27, smul_eq_mul]
    exact tsum_mul_left
  · rw [sum_eq_of_mvpoly_matrix_lem_4, funext (complex_card_eq_of_matrix_lem_2 s l τ c)]
    rw [Summable.tsum_finsetSum fun t _ => (summable_mul_of_summable_norm (norm_of_matrix_complex_lem_4 _ hτ _)
      (norm_of_matrix_complex_lem_4 _ hτ _)).mul_left _]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [tsum_mul_left, sum_eq_of_matrix_complex_lem_29, sum_eq_of_matrix_complex_lem_29,
      tsum_mul_tsum_of_summable_norm (norm_of_matrix_complex_lem_4 _ hτ _) (norm_of_matrix_complex_lem_4 _ hτ _)]

end aux_sym_5167.aux_sym_6953.AuxNs6656
