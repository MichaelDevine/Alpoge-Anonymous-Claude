module
public import Proofs.CoreArithmetic.CoreArithmeticNs2012CombinatoricsGraphLe
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs424CombinatoricsGraphIff
public import Proofs.CoreArithmetic.CoreArithmeticNs954SumLe256
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs94CombinatoricsGraphLe

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.CombinatoricsGraphNs762
open Finset Real CoreArithmeticNs1374
open scoped Classical

private lemma combinatorics_graph_le_lem_478 {Ω : Type} (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.normDef_24 E ≤ μ.normDef_24 F := by
  unfold CoreArithmeticNs1810.normDef_24
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private lemma combinatorics_graph_le_lem_2950 {Ω : Type} (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) (E : Ω → Prop) : 0 ≤ μ.normDef_24 E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

theorem combinatorics_graph_le_lem_1340 (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsLogEqZeroPred) (ε : ℝ) (hε : 0 < ε) (prop_fld_734 : ε ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ ∀ {Ω δ γ : Type} (μ : CoreArithmeticNs1810 Ω) (Z V : Ω → ℤ) (c : Ω → δ) (W : Ω → γ), μ.IsSumLePred20 →
    (∀ (A : δ → ℤ → Prop) (B : ℤ → Prop), μ.normDef_24 (fun ω => A (c ω) (Z ω) ∧ B (V ω)) =
      μ.normDef_24 (fun ω => A (c ω) (Z ω)) * μ.normDef_24 (fun ω => B (V ω))) →
    μ.IsPrimeSpectrumMemPred2 W (fun ω => (c ω, Z ω + V ω)) →
    ∀ r R : ℕ, 1 ≤ R → (r : ℝ) ≤ θ * R → μ.normDef_24 (fun ω => V ω < -(r : ℤ)) ≤ θ → μ.normDef_24 (fun ω => (r : ℤ) < V ω) ≤ θ →
    ∀ η : ℝ, 0 < η →
    ∑ j ∈ range R, μ.abelianHeightsDef_846 (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) W ≤
      R * (3 * ε / 256 * (∑ l ∈ μ.supp.image c, μ.normDef_24 (fun ω => c ω = l) *
        logDef_64 (μ.normDef_24 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.normDef_24 (fun ω => c ω = l)) +
        μ.normDef_24 (fun ω => (R : ℤ) < V ω)) + η) := by
  obtain ⟨θ, hθ, h_le_hyp_564, hW⟩ := CoreArithmeticNs730.abs_exists_lem_238 ε hε prop_fld_734
  refine ⟨θ, hθ, h_le_hyp_564, ?_⟩
  intro Ω δ γ μ Z V c W hμ hind diff_det_eq_of_matrix_lem_6 r R hR hrR hneg h_step_hyp_54148 η hη
  have hw' := hμ.1
  have h_step_hyp_38272 : r ≤ R := by
    have h1 : θ * (R : ℝ) ≤ R := by nlinarith [show (0 : ℝ) ≤ R from by positivity]
    exact_mod_cast hrR.trans h1
  have h_exp_le_hyp_16 : ∀ (n : ℕ) (z : ℤ), ((n : ℝ) + 1 / 2 < (z : ℝ)) ↔ (n : ℤ) < z := by
    intro n z
    have := CombinatoricsGraphNs424.combinatorics_graph_iff_lem_416 (n : ℤ) z
    push_cast at this
    exact this
  set w := μ.normDef_24 (fun ω => (R : ℤ) < V ω) with h_step_hyp_2108
  have hw0 : 0 ≤ w := combinatorics_graph_le_lem_2950 μ hμ _
  have h_step_hyp_10294 : w ≤ θ := (CombinatoricsGraphNs424.combinatorics_graph_le_lem_2374 μ hw' fun ω _ h => by omega).trans h_step_hyp_54148
  have hM : ∀ l, 0 ≤ μ.normDef_24 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.normDef_24 (fun ω => c ω = l) ∧
      μ.normDef_24 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.normDef_24 (fun ω => c ω = l) ≤ 1 := by
    intro l
    refine ⟨div_nonneg (combinatorics_graph_le_lem_2950 μ hμ _) (combinatorics_graph_le_lem_2950 μ hμ _), div_le_one_of_le₀ ?_ (combinatorics_graph_le_lem_2950 μ hμ _)⟩
    exact combinatorics_graph_le_lem_478 μ hμ fun ω h => h.1
  have hex : ∀ l, ∃ t q : ℝ, 0 < t ∧ t < 1 ∧ 0 < q ∧ q < 1 ∧
      2 * θ * (μ.normDef_24 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.normDef_24 (fun ω => c ω = l)) * -Real.log t +
        -Real.log (1 - t) +
        (μ.normDef_24 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.normDef_24 (fun ω => c ω = l)) * -Real.log q +
        (2 * θ * (μ.normDef_24 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.normDef_24 (fun ω => c ω = l)) + w) *
          -Real.log (1 - q) ≤
      3 * ε / 256 * (logDef_64 (μ.normDef_24 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.normDef_24 (fun ω => c ω = l)) + w)
        + η :=
    fun l => hW _ w η (hM l).1 (hM l).2 hw0 h_step_hyp_10294 hη
  choose t q matrix_linear_exists_lem_1318 core_arithmetic_eq_lem_1284 polynomial_rings_eq_lem_1442 polynomial_rings_eq_lem_774 hbound using hex
  have step : ∀ j ∈ range R, μ.abelianHeightsDef_846 (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) W ≤ _ :=
    fun j _ => CoreArithmeticNs2012.log_sum_le_lem_180 witt_subspace_eq_of_mvpoly_poly_lem_350 μ Z V c W hμ diff_det_eq_of_matrix_lem_6 _ t q matrix_linear_exists_lem_1318 core_arithmetic_eq_lem_1284 polynomial_rings_eq_lem_1442 polynomial_rings_eq_lem_774
  refine (Finset.sum_le_sum step).trans ?_
  rw [Finset.sum_comm]
  have h_ideal_norm_ideal_le_hyp_8 : ∑ l ∈ μ.supp.image c, μ.normDef_24 (fun ω => c ω = l) = 1 := by
    have := CoreArithmeticNs2244.sum_mem_lem_1624 μ (fun _ => True) c
    simp only [true_and] at this
    rw [this]
    unfold CoreArithmeticNs1810.normDef_24
    simpa using hμ.2
  have convex_measure_exists_lem_240 : ∀ l ∈ μ.supp.image c, ∑ j ∈ range R,
      ((μ.normDef_24 fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) * -Real.log (t l) +
        (μ.normDef_24 fun ω => c ω = l) * -Real.log (1 - t l) +
        (μ.normDef_24 fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) * -Real.log (q l) +
        (μ.normDef_24 fun ω => c ω = l ∧ ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) * -Real.log (1 - q l)) ≤
      (R : ℝ) * (μ.normDef_24 (fun ω => c ω = l) * (3 * ε / 256 * (logDef_64
        (μ.normDef_24 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.normDef_24 (fun ω => c ω = l)) + w) + η)) := by
    intro l _
    set m := μ.normDef_24 (fun ω => c ω = l) with hm
    set A := μ.normDef_24 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) with h_step_hyp_56000
    set P := A / m with h_step_hyp_30688
    have hm0 : 0 ≤ m := combinatorics_graph_le_lem_2950 μ hμ _
    have h_ne_zero_hyp_1368 : 0 ≤ A := combinatorics_graph_le_lem_2950 μ hμ _
    have h_measurable_hyp_14 : A ≤ m := combinatorics_graph_le_lem_478 μ hμ fun ω h => h.1
    have hA : A = m * P := by
      rcases hm0.eq_or_lt with h0 | h0
      · rw [← h0]; simp only [zero_mul]; exact le_antisymm (h0 ▸ h_measurable_hyp_14) h_ne_zero_hyp_1368
      · rw [h_step_hyp_30688]; field_simp
    have linear_recurrence_eq_lem_486 : 0 ≤ -Real.log (t l) := by linarith [Real.log_nonpos (matrix_linear_exists_lem_1318 l).le (core_arithmetic_eq_lem_1284 l).le]
    have linear_recurrence_eq_lem_500 : 0 ≤ -Real.log (1 - t l) := by
      linarith [Real.log_nonpos (by linarith [core_arithmetic_eq_lem_1284 l] : 0 ≤ 1 - t l) (by linarith [matrix_linear_exists_lem_1318 l])]
    have linear_recurrence_eq_lem_320 : 0 ≤ -Real.log (q l) := by linarith [Real.log_nonpos (polynomial_rings_eq_lem_1442 l).le (polynomial_rings_eq_lem_774 l).le]
    have linear_recurrence_eq_lem_844 : 0 ≤ -Real.log (1 - q l) := by
      linarith [Real.log_nonpos (by linarith [polynomial_rings_eq_lem_774 l] : 0 ≤ 1 - q l) (by linarith [polynomial_rings_eq_lem_1442 l])]
    have Sc : ∑ j ∈ range R, (μ.normDef_24 fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) ≤ R * A := by
      have : ∀ j ∈ range R, (μ.normDef_24 fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) ≤ A :=
        fun j _ => combinatorics_graph_le_lem_478 μ hμ fun ω h => by
          refine ⟨h.1, ?_⟩
          have := (h_exp_le_hyp_16 _ _).mp h.2
          have h2 : (R : ℤ) < Z ω := by omega
          exact_mod_cast h2
      refine (Finset.sum_le_sum this).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have val_fld_1674 : (μ.normDef_24 fun ω => (c ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ V ω < -(r : ℤ)) ≤ A * θ := by
      rw [hind (fun l' z => l' = l ∧ (R : ℝ) < (z : ℝ)) (fun v => v < -(r : ℤ))]
      exact mul_le_mul_of_nonneg_left hneg h_ne_zero_hyp_1368
    have val_fld_2596 : (μ.normDef_24 fun ω => (c ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ (r : ℤ) < V ω) ≤ A * θ := by
      rw [hind (fun l' z => l' = l ∧ (R : ℝ) < (z : ℝ)) (fun v => (r : ℤ) < v)]
      exact mul_le_mul_of_nonneg_left h_step_hyp_54148 h_ne_zero_hyp_1368
    have val_fld_3886 : (μ.normDef_24 fun ω => c ω = l ∧ (R : ℤ) < V ω) = m * w :=
      hind (fun l' _ => l' = l) (fun v => (R : ℤ) < v)
    have h_eq_hyp_9574 := CoreArithmeticNs954.sum_le_lem_256 μ hμ R r
      (fun j ω => c ω = l ∧ ((2 * R : ℤ) + (j : ℤ) < Z ω ∧ Z ω ≤ (2 * R : ℤ) + (j : ℤ) + r))
      (fun ω => c ω = l ∧ (R : ℝ) < Z ω)
      (fun j ω h => ⟨h.1, by have := h.2.1; have h2 : (R : ℤ) < Z ω := by omega
                             exact_mod_cast h2⟩)
      (fun ω => (Finset.card_le_card fun j hj => by
        simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.2⟩).trans
          (CombinatoricsGraphNs94.combinatorics_graph_le_lem_2 R r (2 * R) (Z ω)))
    have h_eq_hyp_2394 := CoreArithmeticNs954.sum_le_lem_256 μ hμ R r
      (fun j ω => c ω = l ∧ ((2 * R : ℤ) + (j : ℤ) < Z ω + r ∧ Z ω + r ≤ (2 * R : ℤ) + (j : ℤ) + r))
      (fun ω => c ω = l ∧ (R : ℝ) < Z ω)
      (fun j ω h => ⟨h.1, by have := h.2.1; have h2 : (R : ℤ) < Z ω := by omega
                             exact_mod_cast h2⟩)
      (fun ω => (Finset.card_le_card fun j hj => by
        simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.2⟩).trans
          (CombinatoricsGraphNs94.combinatorics_graph_le_lem_2 R r (2 * R) (Z ω + r)))
    have MatrixLinearNs2200 : ∑ j ∈ range R, (μ.normDef_24 fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) ≤ 2 * θ * R * A := by
      have : ∀ j ∈ range R, (μ.normDef_24 fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) ≤
          (μ.normDef_24 fun ω => c ω = l ∧ ((2 * R : ℤ) + (j : ℤ) < Z ω ∧ Z ω ≤ (2 * R : ℤ) + (j : ℤ) + r)) +
          μ.normDef_24 (fun ω => (c ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ V ω < -(r : ℤ)) :=
        fun j _ => CombinatoricsGraphNs424.combinatorics_graph_le_lem_874 μ hw' fun ω _ h => by
          have h1 := (h_exp_le_hyp_16 _ _).mp h.2.1
          have h2 : ¬ ((2 * R + j : ℕ) : ℤ) < Z ω + V ω := fun h' => h.2.2 ((h_exp_le_hyp_16 _ _).mpr h')
          by_cases h3 : Z ω ≤ (2 * R : ℤ) + (j : ℤ) + r
          · exact Or.inl ⟨h.1, by omega, h3⟩
          · refine Or.inr ⟨⟨h.1, ?_⟩, by omega⟩
            have h4 : (R : ℤ) < Z ω := by omega
            exact_mod_cast h4
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h5 : (r : ℝ) * A ≤ θ * R * A := mul_le_mul_of_nonneg_right hrR h_ne_zero_hyp_1368
      have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_left val_fld_1674 (show (0 : ℝ) ≤ R by positivity)
      nlinarith
    have MatrixLinearNs1520 : ∑ j ∈ range R, (μ.normDef_24 fun ω => c ω = l ∧ ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) ≤ R * (2 * θ * A + m * w) := by
      have : ∀ j ∈ range R, (μ.normDef_24 fun ω => c ω = l ∧ ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) ≤
          (μ.normDef_24 fun ω => c ω = l ∧ ((2 * R : ℤ) + (j : ℤ) < Z ω + r ∧ Z ω + r ≤ (2 * R : ℤ) + (j : ℤ) + r)) +
          (μ.normDef_24 (fun ω => (c ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ (r : ℤ) < V ω) +
            μ.normDef_24 (fun ω => c ω = l ∧ (R : ℤ) < V ω)) := by
        intro j _
        refine (CombinatoricsGraphNs424.combinatorics_graph_le_lem_874 μ hw' fun ω _ h => ?_).trans
          (add_le_add le_rfl (CombinatoricsGraphNs424.combinatorics_graph_le_lem_874 μ hw' fun ω _ h => h))
        have h1 : ¬ ((2 * R + j : ℕ) : ℤ) < Z ω := fun h' => h.2.1 ((h_exp_le_hyp_16 _ _).mpr h')
        have h2 := (h_exp_le_hyp_16 _ _).mp h.2.2
        by_cases h3 : (2 * R : ℤ) + (j : ℤ) < Z ω + r
        · exact Or.inl ⟨h.1, h3, by omega⟩
        · by_cases h4 : (R : ℤ) < Z ω
          · exact Or.inr (Or.inl ⟨⟨h.1, by exact_mod_cast h4⟩, by omega⟩)
          · exact Or.inr (Or.inr ⟨h.1, by omega⟩)
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, val_fld_3886]
      have h5 : (r : ℝ) * A ≤ θ * R * A := mul_le_mul_of_nonneg_right hrR h_ne_zero_hyp_1368
      have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_left val_fld_2596 (show (0 : ℝ) ≤ R by positivity)
      have h7 : ∀ x y : ℝ, (R : ℝ) * (x + y) = R * x + R * y := fun x y => by ring
      nlinarith
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hb := mul_le_mul_of_nonneg_left (hbound l) (mul_nonneg (show (0 : ℝ) ≤ R by positivity) hm0)
    rw [← h_step_hyp_56000, ← hm, ← h_step_hyp_30688] at hb
    have f1 := mul_le_mul_of_nonneg_right MatrixLinearNs2200 linear_recurrence_eq_lem_486
    have linear_recurrence_eq_lem_228 := mul_le_mul_of_nonneg_right Sc linear_recurrence_eq_lem_320
    have linear_recurrence_eq_lem_836 := mul_le_mul_of_nonneg_right MatrixLinearNs1520 linear_recurrence_eq_lem_844
    rw [hA] at f1 linear_recurrence_eq_lem_228 linear_recurrence_eq_lem_836
    have e : (R : ℝ) * m * (2 * θ * P * -Real.log (t l) + -Real.log (1 - t l) + P * -Real.log (q l) +
        (2 * θ * P + w) * -Real.log (1 - q l)) = 2 * θ * R * (m * P) * -Real.log (t l) + R * m * -Real.log (1 - t l) +
        R * (m * P) * -Real.log (q l) + R * (2 * θ * (m * P) + m * w) * -Real.log (1 - q l) := by ring
    have e2 : (R : ℝ) * (m * (3 * ε / 256 * (logDef_64 P + w) + η)) =
        R * m * (3 * ε / 256 * (logDef_64 P + w) + η) := by ring
    rw [e2]
    linarith
  calc _ ≤ ∑ l ∈ μ.supp.image c, (R : ℝ) * (μ.normDef_24 (fun ω => c ω = l) * (3 * ε / 256 * (logDef_64
        (μ.normDef_24 (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.normDef_24 (fun ω => c ω = l)) + w) + η)) := Finset.sum_le_sum convex_measure_exists_lem_240
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h_ideal_norm_ideal_le_hyp_8, one_mul, Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl fun l _ => by ring

end Corollaries.SumProduct.CombinatoricsGraphNs762
