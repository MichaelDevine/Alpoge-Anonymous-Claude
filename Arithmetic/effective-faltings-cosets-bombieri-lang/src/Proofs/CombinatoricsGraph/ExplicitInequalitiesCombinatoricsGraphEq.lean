module
public import Proofs.LinearRecurrence.ExplicitInequalitiesLinearRecurrence126
public import Proofs.CombinatoricsGraph.LinearRecurrenceNs154CardAbsLe

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities

open Arithmetic2.LinearRecurrenceNs154.CombinatoricsGraphNs94

theorem combinatorics_graph_eq_lem_5698 : IsCardAbsLePred4 := by
  intro P η l₀ M hη h_step_hyp_33804 hP X
  classical
  set K := 2 * (l₀ + 1) with h_step_hyp_26958
  set X₀ := 2 * M + 2 with h_step_hyp_60256
  have h_step_hyp_50554 : (linearRecurrenceDef_32 l₀ M : ℝ) = 20 * (K : ℝ) + 2 * X₀ := by
    simp only [h_step_hyp_26958, h_step_hyp_60256, linearRecurrenceDef_32]; push_cast; ring
  rw [h_step_hyp_50554]
  induction X using Nat.strong_induction_on with
  | _ X ih =>
    have hC : (0 : ℝ) ≤ 20 * (K : ℝ) + 2 * X₀ := by positivity
    rcases Nat.eq_zero_or_pos X with rfl | hpos
    · have h0 : (1 - η) ≠ 0 := by linarith
      simp [Real.zero_rpow h0]
    have matrix_linear_le_lem_796 : (1 : ℝ) ≤ (X : ℝ) ^ (1 - η) :=
      Real.one_le_rpow (by exact_mod_cast hpos) (by linarith)
    by_cases hX : X < X₀
    · have h1 : ({m ∈ Finset.Icc 1 X | P m}.card : ℝ) ≤ X := by
        have : {m ∈ Finset.Icc 1 X | P m}.card ≤ X :=
          (Finset.card_filter_le _ _).trans (by simp)
        exact_mod_cast this
      have h2 : (X : ℝ) ≤ X₀ := by exact_mod_cast hX.le
      have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      have h_step_hyp_61424 : (0 : ℝ) ≤ X₀ := Nat.cast_nonneg _
      nlinarith
    · replace hX := not_lt.1 hX
      have hY : X / 2 < X := Nat.div_lt_self hpos (by norm_num)
      have hsplit : {m ∈ Finset.Icc 1 X | P m} ⊆
          {m ∈ Finset.Icc 1 (X / 2) | P m} ∪ {m ∈ Finset.Icc (X / 2 + 1) X | P m} := by
        intro m hm
        have hm' := Finset.mem_filter.1 hm
        have h_ne_zero_hyp_884 := Finset.mem_Icc.1 hm'.1
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
        by_cases h : m ≤ X / 2
        · exact Or.inl ⟨⟨h_ne_zero_hyp_884.1, h⟩, hm'.2⟩
        · exact Or.inr ⟨⟨by omega, h_ne_zero_hyp_884.2⟩, hm'.2⟩
      have polynomial_rings_le_of_mvpoly_poly_lem_152 := ih (X / 2) hY
      have mvpoly_poly_ideal_exists_lem_42 := card_abs_le_lem_124 P η l₀ M hη h_step_hyp_33804 hP (X := X) hX
      have h_le_hyp_1738 := combinatorics_graph_le_lem_1390 h_step_hyp_33804 X
      have hcard : ({m ∈ Finset.Icc 1 X | P m}.card : ℝ) ≤
          {m ∈ Finset.Icc 1 (X / 2) | P m}.card + {m ∈ Finset.Icc (X / 2 + 1) X | P m}.card := by
        exact_mod_cast (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
      have deriv_coeff_nat_deg_le_lem_6 : (0 : ℝ) ≤ (X : ℝ) ^ (1 - η) := by positivity
      calc ({m ∈ Finset.Icc 1 X | P m}.card : ℝ)
          ≤ (20 * (K : ℝ) + 2 * X₀) * ((X / 2 : ℕ) : ℝ) ^ (1 - η) + 5 * (K : ℝ) * (X : ℝ) ^ (1 - η) := by
            linarith
        _ ≤ (20 * (K : ℝ) + 2 * X₀) * (3 / 4 * (X : ℝ) ^ (1 - η)) + 5 * (K : ℝ) * (X : ℝ) ^ (1 - η) := by
            gcongr
        _ ≤ (20 * (K : ℝ) + 2 * X₀) * (X : ℝ) ^ (1 - η) := by nlinarith

end Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
