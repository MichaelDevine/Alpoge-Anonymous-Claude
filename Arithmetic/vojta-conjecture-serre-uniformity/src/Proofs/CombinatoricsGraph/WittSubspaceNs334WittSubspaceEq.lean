import Proofs.CoreArithmetic.WittSubspaceNs334ConvexMeasureNs1842

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace CombinatoricsGraphNs806
variable {A : ConvexMeasureReductionNs} {k : ℕ} (E : A.B.WittSubspaceNs624 k)

theorem witt_subspace_eq_lem_1248 (e : ℕ) : A.B.ConvexMeasureNs104 (E.polynomialRingsDef_1168 e) :=
  (E.matrix_linear_prop_lem_1748 (fun v => (E.fin v).2) e e).2

theorem witt_subspace_eq_lem_3204 (h₀ : E.MatrixLinearNs2764 (0, 1)) : A.ConvexMeasureReductionNs2 (E.convex_measure_eq_lem_120 (0, 1)) := by
  rw [← E.convex_measure_ne_zero_lem_170 h₀]
  refine ⟨(E.matrix_linear_eq_lem_9752.image (·.convex_measure_eq_lem_120 (0, 1))).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [ConvexMeasureNs2026.Data2.convex_measure_eq_lem_4358, E.matrix_linear_eq_lem_7538 _ h₀.1]
  exact CoreArithmeticNs170.ConvexMeasureNs104.map _ (E.matrix_linear_prop_lem_1748 (fun v => (E.fin v).2) _ _).1

theorem convex_measure_eq_lem_882 (h₀ : E.MatrixLinearNs2764 (0, 1)) : ConvexMeasureNs2026.ConvexMeasureNs836 (E.convex_measure_eq_lem_120 (0, 1)) E.PolynomialRingsNs1248 :=
  E.convex_measure_ne_zero_lem_170 h₀ ▸ E.convex_measure_eq_lem_882 h₀.1

theorem convex_measure_eq_zero_lem_708 (hR : 1 ≤ E.PolynomialRingsNs1248) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  by_contra h
  have zero : E.submoduleZmodDef_2 v = 0 := by
    ext i j
    have : (E.submoduleZmodDef_2 v i j).natAbs ≤ matrixMatrixDef_2 (E.submoduleZmodDef_2 v) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.submoduleZmodDef_2 v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    have := E.bound v
    exact Int.natAbs_eq_zero.1 (by omega)
  simpa [zero] using E.one v

theorem log_abs_le_lem_158 {R H : ℕ} (hR : 1 ≤ R) (hH : 1 ≤ H) :
    2 * R * (4 * coreArithmeticDef_2634 (4 * R)) ≤ 96 * R ^ 2 * Real.log (2 * H * R) := by
  have hR' : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have h_lt_hyp_1960 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have h₁ : (R : ℝ) ≤ H * R := le_mul_of_one_le_left (by linarith) h_lt_hyp_1960
  have h₂ : (H * R : ℝ) ≤ (H * R) ^ 3 := le_self_pow₀ (hR'.trans h₁) three_ne_zero
  have log : Real.log (2 * (4 * R : ℕ)) ≤ 3 * Real.log (2 * H * R) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    rw [mul_assoc 2 (H : ℝ), mul_pow]
    push_cast
    linarith
  have := mul_le_mul_of_nonneg_left log (by positivity : (0 : ℝ) ≤ 32 * R ^ 2)
  rw [coreArithmeticDef_2634]
  push_cast at this ⊢
  linarith

theorem sum_mem_lem_108 (y : A.M.F) (R : ℕ) :
    ∑ e ∈ Finset.range (2 * R), A.deg_ne_lem (y.step ((R : ℝ) - e)) =
      ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.deg_ne_lem (y.step i) := by
  refine Finset.sum_nbij' (fun e => (R : ℤ) - e) (fun i => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_range] at he
    simp only [Finset.mem_Ioc]
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    simp only [Finset.mem_range]
    omega
  · intro e _
    show ((R : ℤ) - ((R : ℤ) - e)).toNat = e
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    show (R : ℤ) - ((((R : ℤ) - i).toNat : ℕ) : ℤ) = i
    omega
  · intro e _
    push_cast
    rfl

end CombinatoricsGraphNs806

open CombinatoricsGraphNs806 in
theorem combinatorics_graph_eq_lem_2332 (h_step_hyp_55878 : CoreArithmeticNs1954) (h_step_hyp_7826 : CoreArithmeticNs3648) (h_step_hyp_6654 : ConvexMeasureNs1842) : CombinatoricsGraphNs806 := by
  intro A k E h₀ s
  have hD := h_step_hyp_6654 A _ E.PolynomialRingsNs1248 (witt_subspace_eq_lem_3204 E h₀) (convex_measure_eq_lem_882 E h₀)
  have lhs : ∑ ℓ ∈ s, sumPrimeDef_2 A E ℓ * Real.log ℓ = ∑ e ∈ Finset.range (2 * E.PolynomialRingsNs1248),
      ∑ ℓ ∈ s, (A.B.matrixMatrixPrimeDef ℓ (WittSubspaceNs806.ev 0 (e + 1)) (E.polynomialRingsDef_1168 (e + 1))).toReal * Real.log ℓ := by
    simp only [sumPrimeDef_2, Finset.sum_mul]
    exact Finset.sum_comm
  have hz : 0 ≤ ∑ v, A.D (E.z v) := Finset.sum_nonneg fun v _ => A.convex_measure_eq_zero_lem_348 (E.fin v)
  rw [lhs]
  rcases Nat.eq_zero_or_pos E.PolynomialRingsNs1248 with hR | hR
  · have h_step_hyp_26934 : A.D (E.convex_measure_eq_lem_120 (0, 1)) = 0 := by
      rw [hD, hR]
      simp
    rw [h_step_hyp_26934, hR]
    simp only [mul_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    nlinarith
  · have one : ∀ e ∈ Finset.range (2 * E.PolynomialRingsNs1248),
        ∑ ℓ ∈ s, (A.B.matrixMatrixPrimeDef ℓ (WittSubspaceNs806.ev 0 (e + 1)) (E.polynomialRingsDef_1168 (e + 1))).toReal * Real.log ℓ ≤
          (A.dg.deg (E.polynomialRingsDef_1168 e) - A.dg.deg (E.polynomialRingsDef_1168 (e + 1))) + A.deg_ne_lem ((E.convex_measure_eq_lem_120 (0, 1)).step ((E.PolynomialRingsNs1248 : ℝ) - e)) +
            4 * coreArithmeticDef_2634 (4 * E.PolynomialRingsNs1248) := fun e he => by
      have step := h_step_hyp_55878 A E h₀ s e
      have matrix_linear_le_lem_536 : coreArithmeticDef_2634 (2 * e + 2) ≤ coreArithmeticDef_2634 (4 * E.PolynomialRingsNs1248) := mono_abs_le_lem_30 (by have := Finset.mem_range.1 he; omega)
      linarith
    have matrix_linear_mem_lem_122 : ∑ e ∈ Finset.range (2 * E.PolynomialRingsNs1248), (A.dg.deg (E.polynomialRingsDef_1168 e) - A.dg.deg (E.polynomialRingsDef_1168 (e + 1))) =
        A.dg.deg (E.polynomialRingsDef_1168 0) - A.dg.deg (E.polynomialRingsDef_1168 (2 * E.PolynomialRingsNs1248)) := Finset.sum_range_sub' _ _
    have steps : ∑ e ∈ Finset.range (2 * E.PolynomialRingsNs1248), A.deg_ne_lem ((E.convex_measure_eq_lem_120 (0, 1)).step ((E.PolynomialRingsNs1248 : ℝ) - e)) =
        -A.D (E.convex_measure_eq_lem_120 (0, 1)) := by
      rw [sum_mem_lem_108, hD, neg_neg]
    have sum := Finset.sum_le_sum one
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, matrix_linear_mem_lem_122, steps, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at sum
    push_cast at sum
    have artinGaloisDef_1432 := h_step_hyp_7826 A E (2 * E.PolynomialRingsNs1248) (by omega) hR
    rw [Finset.sum_neg_distrib] at artinGaloisDef_1432
    have top := A.dg.nonpos _ (witt_subspace_eq_lem_1248 E 0)
    have hH := convex_measure_eq_zero_lem_708 E hR
    have matrix_linear_le_lem_536 := log_abs_le_lem_158 hR hH
    have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (2 * E.H * E.PolynomialRingsNs1248) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ E.H := Nat.one_le_cast.2 hH
      have : (1 : ℝ) ≤ E.PolynomialRingsNs1248 := Nat.one_le_cast.2 hR
      nlinarith)
    have hsq : 0 ≤ (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248) := mul_nonneg (by positivity) diff_on_diff_exists_lem_8
    nlinarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
