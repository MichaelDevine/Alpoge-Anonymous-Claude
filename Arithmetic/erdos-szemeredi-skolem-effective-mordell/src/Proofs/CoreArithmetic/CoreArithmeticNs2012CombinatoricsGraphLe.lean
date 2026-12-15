module
public import Proofs.CoreArithmetic.CoreArithmeticNs2584LogSumLe

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.CoreArithmeticNs2012
open Finset Real
open scoped Classical

private lemma combinatorics_graph_le_lem_478 {Ω : Type} (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.normDef_24 E ≤ μ.normDef_24 F := by
  unfold CoreArithmeticNs1810.normDef_24
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private lemma combinatorics_graph_le_lem_2950 {Ω : Type} (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) (E : Ω → Prop) : 0 ≤ μ.normDef_24 E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

theorem log_sum_le_lem_180 (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsLogEqZeroPred) {Ω δ γ : Type} (μ : CoreArithmeticNs1810 Ω) (Z V : Ω → ℤ) (c : Ω → δ) (W : Ω → γ)
    (hμ : μ.IsSumLePred20) (diff_det_eq_of_matrix_lem_6 : μ.IsPrimeSpectrumMemPred2 W (fun ω => (c ω, Z ω + V ω))) (ρ : ℝ) (t q : δ → ℝ)
    (matrix_linear_exists_lem_1318 : ∀ l, 0 < t l) (core_arithmetic_eq_lem_1284 : ∀ l, t l < 1) (polynomial_rings_eq_lem_1442 : ∀ l, 0 < q l) (polynomial_rings_eq_lem_774 : ∀ l, q l < 1) :
    μ.abelianHeightsDef_846 (fun ω => ρ < (Z ω : ℝ)) W ≤ ∑ l ∈ μ.supp.image c,
      ((μ.normDef_24 fun ω => c ω = l ∧ ρ < (Z ω : ℝ) ∧ ¬ ρ < ((Z ω + V ω : ℤ) : ℝ)) * -Real.log (t l) +
        (μ.normDef_24 fun ω => c ω = l) * -Real.log (1 - t l) +
        (μ.normDef_24 fun ω => c ω = l ∧ ρ < (Z ω : ℝ)) * -Real.log (q l) +
        (μ.normDef_24 fun ω => c ω = l ∧ ¬ ρ < (Z ω : ℝ) ∧ ρ < ((Z ω + V ω : ℤ) : ℝ)) * -Real.log (1 - q l)) := by
  let x : Ω → Prop := fun ω => ρ < (Z ω : ℝ)
  let Y : Ω → Prop × δ := fun ω => (ρ < ((Z ω + V ω : ℤ) : ℝ), c ω)
  let Q : Prop × δ → ℝ := fun y => if y.1 then q y.2 else t y.2
  have hQ : ∀ y, 0 < Q y ∧ Q y < 1 := by
    intro y; by_cases h : y.1 <;> simp [Q, h, matrix_linear_exists_lem_1318, core_arithmetic_eq_lem_1284, polynomial_rings_eq_lem_1442, polynomial_rings_eq_lem_774]
  have hdet' : μ.IsPrimeSpectrumMemPred2 W Y := by
    intro ω hω ω' h_step_hyp_25444 h
    have := diff_det_eq_of_matrix_lem_6 ω hω ω' h_step_hyp_25444 h
    simp only [Prod.mk.injEq] at this
    simp only [Y, this.1, this.2]
  have core_arithmetic_prop_lem_2390 : μ.abelianHeightsDef_846 x W ≤ μ.abelianHeightsDef_846 x Y := (witt_subspace_eq_of_mvpoly_poly_lem_350 μ x Y W hμ).2.2.2.1 hdet'
  have core_arithmetic_prop_lem_2588 := CoreArithmeticNs2584.log_sum_le_lem_98 μ hμ x Y Q hQ
  have hnl : ∀ y, 0 ≤ -Real.log (Q y) ∧ 0 ≤ -Real.log (1 - Q y) := by
    intro y
    have h1 := hQ y
    exact ⟨by linarith [Real.log_nonpos h1.1.le h1.2.le],
      by linarith [Real.log_nonpos (by linarith : 0 ≤ 1 - Q y) (by linarith : 1 - Q y ≤ 1)]⟩
  have step3 : ∑ y ∈ μ.supp.image Y, ((μ.normDef_24 fun ω => x ω ∧ Y ω = y) * -Real.log (Q y) +
      (μ.normDef_24 fun ω => ¬ x ω ∧ Y ω = y) * -Real.log (1 - Q y)) ≤
      ∑ y ∈ (Finset.univ : Finset Prop) ×ˢ μ.supp.image c, ((μ.normDef_24 fun ω => x ω ∧ Y ω = y) * -Real.log (Q y) +
      (μ.normDef_24 fun ω => ¬ x ω ∧ Y ω = y) * -Real.log (1 - Q y)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => ?_
    · intro y hy
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem c hω⟩
    · exact add_nonneg (mul_nonneg (combinatorics_graph_le_lem_2950 μ hμ _) (hnl y).1) (mul_nonneg (combinatorics_graph_le_lem_2950 μ hμ _) (hnl y).2)
  rw [Finset.sum_product_right] at step3
  calc μ.abelianHeightsDef_846 x W ≤ _ := core_arithmetic_prop_lem_2390.trans core_arithmetic_prop_lem_2588
    _ ≤ _ := by convert step3 using 3
    _ ≤ _ := by
      refine Finset.sum_le_sum fun l _ => ?_
      rw [Fintype.sum_Prop]
      have h_step_hyp_55370 : Q (True, l) = q l := by simp [Q]
      have hQF : Q (False, l) = t l := by simp [Q]
      rw [h_step_hyp_55370, hQF]
      have n1 := hnl (True, l)
      have polynomial_rings_not_lem_24 := hnl (False, l)
      rw [h_step_hyp_55370] at n1
      rw [hQF] at polynomial_rings_not_lem_24
      have e1 : (μ.normDef_24 fun ω => x ω ∧ Y ω = (True, l)) ≤ μ.normDef_24 fun ω => c ω = l ∧ ρ < (Z ω : ℝ) :=
        combinatorics_graph_le_lem_478 μ hμ fun ω h => by
          simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_true] at h
          exact ⟨h.2.2, h.1⟩
      have e2 : (μ.normDef_24 fun ω => ¬ x ω ∧ Y ω = (True, l)) ≤
          μ.normDef_24 fun ω => c ω = l ∧ ¬ ρ < (Z ω : ℝ) ∧ ρ < ((Z ω + V ω : ℤ) : ℝ) :=
        combinatorics_graph_le_lem_478 μ hμ fun ω h => by
          simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_true] at h
          exact ⟨h.2.2, h.1, h.2.1⟩
      have matrix_linear_eq_lem_9940 : (μ.normDef_24 fun ω => x ω ∧ Y ω = (False, l)) ≤
          μ.normDef_24 fun ω => c ω = l ∧ ρ < (Z ω : ℝ) ∧ ¬ ρ < ((Z ω + V ω : ℤ) : ℝ) :=
        combinatorics_graph_le_lem_478 μ hμ fun ω h => by
          simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_false] at h
          exact ⟨h.2.2, h.1, h.2.1⟩
      have matrix_linear_eq_lem_662 : (μ.normDef_24 fun ω => ¬ x ω ∧ Y ω = (False, l)) ≤ μ.normDef_24 fun ω => c ω = l :=
        combinatorics_graph_le_lem_478 μ hμ fun ω h => by
          simp only [Y, Prod.mk.injEq] at h
          exact h.2.2
      have f1 := mul_le_mul_of_nonneg_right e1 n1.1
      have f2 := mul_le_mul_of_nonneg_right e2 n1.2
      have linear_recurrence_eq_lem_228 := mul_le_mul_of_nonneg_right matrix_linear_eq_lem_9940 polynomial_rings_not_lem_24.1
      have linear_recurrence_eq_lem_836 := mul_le_mul_of_nonneg_right matrix_linear_eq_lem_662 polynomial_rings_not_lem_24.2
      linarith

end Corollaries.SumProduct.CoreArithmeticNs2012
