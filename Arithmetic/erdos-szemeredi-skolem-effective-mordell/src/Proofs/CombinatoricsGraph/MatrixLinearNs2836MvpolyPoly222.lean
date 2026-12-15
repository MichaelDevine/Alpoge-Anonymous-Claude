import Proofs.AbelianHeights.MatrixLinearNs2836VectorMatrixLinearNs2306
import Proofs.CombinatoricsGraph.AbelianHeightsExpNormEq

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836

open MvPolynomial

namespace CombinatoricsGraphNs1002

variable {g M : ℕ}

def mvpolyPolyDef_222 (τ : Matrix (Fin g) (Fin g) ℂ) (c : CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M)
    (P : MvPolynomial (Fin g) ℂ) (n : (Fin g → ℤ) × (Fin g → ℤ)) : ℂ :=
  eval (fun j => ((n.1 j + ((c.1.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) + Complex.I * ((n.2 j + ((c.2.1 j : ℕ) : ℝ) / M : ℝ) : ℂ))
      P *
    matrixDef_738 τ (fun j => ((c.1.2 j : ℕ) : ℂ) / M) (fun j => n.1 j + ((c.1.1 j : ℕ) : ℝ) / M) *
    matrixDef_738 τ (fun j => ((c.2.2 j : ℕ) : ℂ) / M) (fun j => n.2 j + ((c.2.1 j : ℕ) : ℝ) / M)

theorem sum_eq_of_mvpoly_poly_lem_88 (τ : Matrix (Fin g) (Fin g) ℂ) (c : CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M)
    (P : MvPolynomial (Fin g) ℂ) : mvpolyPolyDef_22 τ c P = ∑' n, mvpolyPolyDef_222 τ c P n := rfl

def matrixSumMatrixDef_16 (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (e : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) : ℂ :=
  matrixDef_272 s (fun j => n j + ((e.1 j : ℕ) : ℝ) / M) *
    matrixDef_738 τ (fun j => ((e.2 j : ℕ) : ℂ) / M) (fun j => n j + ((e.1 j : ℕ) : ℝ) / M)

theorem sum_eq_of_matrix_lem_260 (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (e : CoreArithmeticNs3768 g M) :
    matrixDef_900 s M τ 0 e = ∑' n, matrixSumMatrixDef_16 s τ e n := by
  unfold matrixDef_900 matrixSumMatrixDef_30 matrixSumMatrixDef_16
  simp only [Pi.zero_apply, zero_add]

theorem norm_eq_of_matrix_lem_8 (s : Multiset (Fin g)) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (e : CoreArithmeticNs3768 g M) : Summable fun n => ‖matrixSumMatrixDef_16 s τ e n‖ :=
  norm_eq_of_matrix_lem_6 s hτ _ _

theorem card_sum_mem_of_matrix_lem {ι : Type} [DecidableEq ι] (s : Finset ι) (l : ι → Fin g)
    (τ : Matrix (Fin g) (Fin g) ℂ) (c : CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M) (n : (Fin g → ℤ) × (Fin g → ℤ)) :
    mvpolyPolyDef_222 τ c (∏ i ∈ s, X (l i)) n = ∑ t ∈ s.powerset, Complex.I ^ (s \ t).card *
      (matrixSumMatrixDef_16 (t.val.map l) τ c.1 n.1 * matrixSumMatrixDef_16 ((s \ t).val.map l) τ c.2 n.2) := by
  simp only [mvpolyPolyDef_222, matrixSumMatrixDef_16, map_prod, eval_X]
  rw [Finset.prod_add, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  simp only [matrixDef_272, Multiset.map_map, Function.comp_def, ← Finset.prod_eq_multiset_prod]
  ring

theorem prod_mem_of_matrix_lem_2 {ι : Type} [DecidableEq ι] (s : Finset ι) (l : ι → Fin g)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (c : CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M) :
    Summable (mvpolyPolyDef_222 τ c (∏ i ∈ s, X (l i))) := by
  rw [funext (card_sum_mem_of_matrix_lem s l τ c)]
  exact summable_sum fun t _ => (summable_mul_of_summable_norm (norm_eq_of_matrix_lem_8 _ hτ _)
    (norm_eq_of_matrix_lem_8 _ hτ _)).mul_left _

theorem combinatorics_graph_eq_of_mvpoly_poly_lem (τ : Matrix (Fin g) (Fin g) ℂ) (c : CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M)
    (P Q : MvPolynomial (Fin g) ℂ) : mvpolyPolyDef_222 τ c (P + Q) = mvpolyPolyDef_222 τ c P + mvpolyPolyDef_222 τ c Q := by
  funext n
  simp only [mvpolyPolyDef_222, map_add, Pi.add_apply]
  ring

theorem combinatorics_graph_eq_of_mvpoly_poly_lem_68 (τ : Matrix (Fin g) (Fin g) ℂ) (c : CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M)
    (a : ℂ) (P : MvPolynomial (Fin g) ℂ) : mvpolyPolyDef_222 τ c (C a * P) = fun n => a * mvpolyPolyDef_222 τ c P n := by
  funext n
  simp only [mvpolyPolyDef_222, map_mul, eval_C]
  ring

theorem prod_mem_lem_86 (m : Fin g →₀ ℕ) (a : ℂ) :
    monomial m a = C a * ∏ i ∈ Finset.univ.sigma fun j => Finset.range (m j), X (R := ℂ) i.1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Finset.prod_sigma]
  simp only [Finset.prod_const, Finset.card_range]

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_62 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (c : CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M) (P : MvPolynomial (Fin g) ℂ) :
    Summable (mvpolyPolyDef_222 τ c P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [prod_mem_lem_86, combinatorics_graph_eq_of_mvpoly_poly_lem_68]
    exact (prod_mem_of_matrix_lem_2 _ _ hτ c).mul_left a
  | add P Q hP hQ =>
    rw [combinatorics_graph_eq_of_mvpoly_poly_lem]
    exact hP.add hQ

end CombinatoricsGraphNs1002

open CombinatoricsGraphNs1002 in
theorem combinatorics_graph_eq_lem_3502 : CombinatoricsGraphNs1002 := by
  intro g M τ c hτ
  refine ⟨⟨fun P Q => ?_, fun a P => ?_⟩, fun ι _ s l => ?_⟩
  · rw [sum_eq_of_mvpoly_poly_lem_88, sum_eq_of_mvpoly_poly_lem_88, sum_eq_of_mvpoly_poly_lem_88, combinatorics_graph_eq_of_mvpoly_poly_lem]
    exact (combinatorics_graph_prop_of_mvpoly_poly_lem_62 hτ c P).tsum_add (combinatorics_graph_prop_of_mvpoly_poly_lem_62 hτ c Q)
  · rw [sum_eq_of_mvpoly_poly_lem_88, sum_eq_of_mvpoly_poly_lem_88, smul_eq_C_mul, combinatorics_graph_eq_of_mvpoly_poly_lem_68, smul_eq_mul]
    exact tsum_mul_left
  · rw [sum_eq_of_mvpoly_poly_lem_88, funext (card_sum_mem_of_matrix_lem s l τ c)]
    rw [Summable.tsum_finsetSum fun t _ => (summable_mul_of_summable_norm (norm_eq_of_matrix_lem_8 _ hτ _)
      (norm_eq_of_matrix_lem_8 _ hτ _)).mul_left _]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [tsum_mul_left, sum_eq_of_matrix_lem_260, sum_eq_of_matrix_lem_260,
      tsum_mul_tsum_of_summable_norm (norm_eq_of_matrix_lem_8 _ hτ _) (norm_eq_of_matrix_lem_8 _ hτ _)]

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
