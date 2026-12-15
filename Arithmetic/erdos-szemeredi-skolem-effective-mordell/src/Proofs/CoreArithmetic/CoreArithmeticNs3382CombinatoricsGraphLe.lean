module
public import Proofs.CoreArithmetic.CoreArithmeticNs2584LogSumLe

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.CoreArithmeticNs3382
open Finset Real CoreArithmeticNs1374
open scoped Classical

private lemma combinatorics_graph_le_lem_478 {Ω : Type} (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.normDef_24 E ≤ μ.normDef_24 F := by
  unfold CoreArithmeticNs1810.normDef_24
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private lemma combinatorics_graph_le_lem_2950 {Ω : Type} (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) (E : Ω → Prop) : 0 ≤ μ.normDef_24 E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

theorem core_arithmetic_lt_lem_692 (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsLogEqZeroPred) (ε : ℝ) (hε : 0 < ε) (prop_fld_734 : ε ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ ∀ {Ω δ γ : Type} (μ : CoreArithmeticNs1810 Ω) (Z V : Ω → ℤ) (c : Ω → δ) (W : Ω → γ), μ.IsSumLePred20 →
    (∀ (A : δ → ℤ → Prop) (B : ℤ → Prop), μ.normDef_24 (fun ω => A (c ω) (Z ω) ∧ B (V ω)) =
      μ.normDef_24 (fun ω => A (c ω) (Z ω)) * μ.normDef_24 (fun ω => B (V ω))) →
    μ.IsPrimeSpectrumMemPred2 W (fun ω => (c ω, Z ω + V ω)) →
    μ.normDef_24 (fun ω => V ω < 0) ≤ θ → μ.normDef_24 (fun ω => 0 < V ω) ≤ θ → ∀ η : ℝ, 0 < η →
    μ.abelianHeightsDef_846 (fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)) W ≤
      3 * ε / 256 * (∑ l ∈ μ.supp.image c, μ.normDef_24 (fun ω => c ω = l) *
        logDef_64 (μ.normDef_24 (fun ω => c ω = l ∧ 0 < Z ω) / μ.normDef_24 (fun ω => c ω = l)) +
        μ.normDef_24 (fun ω => 0 < V ω)) + η := by
  obtain ⟨θ, hθ, h_le_hyp_564, hW⟩ := CoreArithmeticNs730.abs_exists_lem_238 ε hε prop_fld_734
  refine ⟨θ, hθ, h_le_hyp_564, ?_⟩
  intro Ω δ γ μ Z V c W hμ hind diff_det_eq_of_matrix_lem_6 hneg hpos η hη
  set w := μ.normDef_24 (fun ω => 0 < V ω) with h_step_hyp_2108
  have hw0 : 0 ≤ w := combinatorics_graph_le_lem_2950 μ hμ _
  have hM : ∀ l, 0 ≤ μ.normDef_24 (fun ω => c ω = l ∧ 0 < Z ω) / μ.normDef_24 (fun ω => c ω = l) ∧
      μ.normDef_24 (fun ω => c ω = l ∧ 0 < Z ω) / μ.normDef_24 (fun ω => c ω = l) ≤ 1 := by
    intro l
    refine ⟨div_nonneg (combinatorics_graph_le_lem_2950 μ hμ _) (combinatorics_graph_le_lem_2950 μ hμ _), div_le_one_of_le₀ ?_ (combinatorics_graph_le_lem_2950 μ hμ _)⟩
    exact combinatorics_graph_le_lem_478 μ hμ fun ω h => h.1
  have hex : ∀ l, ∃ t q : ℝ, 0 < t ∧ t < 1 ∧ 0 < q ∧ q < 1 ∧
      2 * θ * (μ.normDef_24 (fun ω => c ω = l ∧ 0 < Z ω) / μ.normDef_24 (fun ω => c ω = l)) * -Real.log t + -Real.log (1 - t) +
        (μ.normDef_24 (fun ω => c ω = l ∧ 0 < Z ω) / μ.normDef_24 (fun ω => c ω = l)) * -Real.log q +
        (2 * θ * (μ.normDef_24 (fun ω => c ω = l ∧ 0 < Z ω) / μ.normDef_24 (fun ω => c ω = l)) + w) * -Real.log (1 - q) ≤
      3 * ε / 256 * (logDef_64 (μ.normDef_24 (fun ω => c ω = l ∧ 0 < Z ω) / μ.normDef_24 (fun ω => c ω = l)) + w) + η :=
    fun l => hW _ w η (hM l).1 (hM l).2 hw0 hpos hη
  choose t q matrix_linear_exists_lem_1318 core_arithmetic_eq_lem_1284 polynomial_rings_eq_lem_1442 polynomial_rings_eq_lem_774 hbound using hex
  let x : Ω → Prop := fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)
  let Y : Ω → Prop × δ := fun ω => ((1 / 2 : ℝ) < ((Z ω + V ω : ℤ) : ℝ), c ω)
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
  have h_le_hyp_1738 : ∀ z : ℤ, (1 / 2 : ℝ) < (z : ℝ) ↔ 0 < z := by
    intro z
    constructor
    · intro h
      have : (0 : ℝ) < z := by linarith
      exact_mod_cast this
    · intro h
      have : (1 : ℝ) ≤ z := by exact_mod_cast h
      linarith
  have h_ideal_norm_ideal_le_hyp_8 : ∑ l ∈ μ.supp.image c, μ.normDef_24 (fun ω => c ω = l) = 1 := by
    have := CoreArithmeticNs2244.sum_mem_lem_1624 μ (fun _ => True) c
    simp only [true_and] at this
    rw [this]
    unfold CoreArithmeticNs1810.normDef_24
    simpa using hμ.2
  have convex_measure_exists_lem_240 : ∀ l ∈ μ.supp.image c, ∑ g : Prop, ((μ.normDef_24 fun ω => x ω ∧ Y ω = (g, l)) * -Real.log (Q (g, l)) +
      (μ.normDef_24 fun ω => ¬ x ω ∧ Y ω = (g, l)) * -Real.log (1 - Q (g, l))) ≤
      μ.normDef_24 (fun ω => c ω = l) * (3 * ε / 256 * (logDef_64
        (μ.normDef_24 (fun ω => c ω = l ∧ 0 < Z ω) / μ.normDef_24 (fun ω => c ω = l)) + w) + η) := by
    intro l _
    rw [Fintype.sum_Prop]
    set m := μ.normDef_24 (fun ω => c ω = l) with hm
    set A := μ.normDef_24 (fun ω => c ω = l ∧ 0 < Z ω) with h_step_hyp_56000
    set P := A / m with h_step_hyp_30688
    have hm0 : 0 ≤ m := combinatorics_graph_le_lem_2950 μ hμ _
    have h_measurable_hyp_14 : A ≤ m := combinatorics_graph_le_lem_478 μ hμ fun ω h => h.1
    have hA : A = m * P := by
      rcases hm0.eq_or_lt with h0 | h0
      · rw [← h0]; simp only [zero_mul]; exact le_antisymm (h0 ▸ h_measurable_hyp_14) (combinatorics_graph_le_lem_2950 μ hμ _)
      · rw [h_step_hyp_30688]; field_simp
    have h_step_hyp_55370 : Q (True, l) = q l := by simp [Q]
    have hQF : Q (False, l) = t l := by simp [Q]
    rw [h_step_hyp_55370, hQF]
    have e1 : (μ.normDef_24 fun ω => x ω ∧ Y ω = (True, l)) ≤ A := combinatorics_graph_le_lem_478 μ hμ fun ω h => by
      simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_true] at h
      exact ⟨h.2.2, (h_le_hyp_1738 _).mp h.1⟩
    have e2 : (μ.normDef_24 fun ω => ¬ x ω ∧ Y ω = (True, l)) ≤ m * w := by
      have := hind (fun l' _ => l' = l) (fun v => 0 < v)
      rw [h_step_hyp_2108, ← this]
      refine combinatorics_graph_le_lem_478 μ hμ fun ω h => ?_
      simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_true] at h
      refine ⟨h.2.2, ?_⟩
      have h1 := (h_le_hyp_1738 _).mp h.2.1
      have h2 : ¬ 0 < Z ω := fun h' => h.1 ((h_le_hyp_1738 _).mpr h')
      omega
    have matrix_linear_eq_lem_9940 : (μ.normDef_24 fun ω => x ω ∧ Y ω = (False, l)) ≤ A * θ := by
      have := hind (fun l' z => l' = l ∧ 0 < z) (fun v => v < 0)
      calc _ ≤ μ.normDef_24 (fun ω => (c ω = l ∧ 0 < Z ω) ∧ V ω < 0) := combinatorics_graph_le_lem_478 μ hμ fun ω h => by
              simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_false] at h
              have h1 := (h_le_hyp_1738 _).mp h.1
              have h2 : ¬ 0 < Z ω + V ω := fun h' => h.2.1 ((h_le_hyp_1738 _).mpr h')
              exact ⟨⟨h.2.2, h1⟩, by omega⟩
        _ = A * μ.normDef_24 (fun ω => V ω < 0) := this
        _ ≤ A * θ := mul_le_mul_of_nonneg_left hneg (combinatorics_graph_le_lem_2950 μ hμ _)
    have matrix_linear_eq_lem_662 : (μ.normDef_24 fun ω => ¬ x ω ∧ Y ω = (False, l)) ≤ m := combinatorics_graph_le_lem_478 μ hμ fun ω h => by
      simp only [Y, Prod.mk.injEq] at h
      exact h.2.2
    have n1 := hnl (True, l)
    have polynomial_rings_not_lem_24 := hnl (False, l)
    rw [h_step_hyp_55370] at n1
    rw [hQF] at polynomial_rings_not_lem_24
    have f1 := mul_le_mul_of_nonneg_right e1 n1.1
    have f2 := mul_le_mul_of_nonneg_right e2 n1.2
    have linear_recurrence_eq_lem_228 := mul_le_mul_of_nonneg_right matrix_linear_eq_lem_9940 polynomial_rings_not_lem_24.1
    have linear_recurrence_eq_lem_836 := mul_le_mul_of_nonneg_right matrix_linear_eq_lem_662 polynomial_rings_not_lem_24.2
    have hb := mul_le_mul_of_nonneg_left (hbound l) hm0
    rw [← h_step_hyp_56000, ← hm, ← h_step_hyp_30688] at hb
    have hP0 : 0 ≤ P := div_nonneg (combinatorics_graph_le_lem_2950 μ hμ _) hm0
    have g1 : 0 ≤ m * (θ * P * -Real.log (t l)) := by have := polynomial_rings_not_lem_24.1; positivity
    have g2 : 0 ≤ m * (2 * θ * P * -Real.log (1 - q l)) := by have := n1.2; positivity
    rw [hA] at f1 linear_recurrence_eq_lem_228
    nlinarith
  calc μ.abelianHeightsDef_846 x W ≤ _ := core_arithmetic_prop_lem_2390.trans core_arithmetic_prop_lem_2588
    _ ≤ _ := by convert step3 using 3
    _ ≤ ∑ l ∈ μ.supp.image c, μ.normDef_24 (fun ω => c ω = l) * (3 * ε / 256 * (logDef_64
        (μ.normDef_24 (fun ω => c ω = l ∧ 0 < Z ω) / μ.normDef_24 (fun ω => c ω = l)) + w) + η) := Finset.sum_le_sum convex_measure_exists_lem_240
    _ = _ := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h_ideal_norm_ideal_le_hyp_8, one_mul, Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl fun l _ => by ring

end Corollaries.SumProduct.CoreArithmeticNs3382
