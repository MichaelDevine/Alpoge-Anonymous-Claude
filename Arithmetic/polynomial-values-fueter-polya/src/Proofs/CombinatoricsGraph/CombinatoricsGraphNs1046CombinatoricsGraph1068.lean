module
public import Proofs.PolynomialRings.CombinatoricsGraphNs1046MvpolyPolyCard

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.CombinatoricsGraphNs1046

theorem combinatorics_graph_prop_lem_1068 (hR : PolynomialRingsNs2210) (hE : CombinatoricsGraphNs688) (hH : CombinatoricsGraphNs456) :
    IsPolynomialRingsEqPred658 := by
  intro M K₀ K₁ U hM hK₀ hK₁ hU n m hm X hX I T IsPolyCoeffNatDegLePred6 hdim hT
  obtain ⟨P, h_step_hyp_15638, hP⟩ := hM n m hm X hX I T IsPolyCoeffNatDegLePred6 hdim hT
  have h_le_hyp_11368 : 1 ≤ X ^ (1 / (n + 1) : ℝ) := Real.one_le_rpow hX (by positivity)
  have h_mem_hyp_2608 : 0 ≤ X ^ (1 / (n + 1) : ℝ) := zero_le_one.trans h_le_hyp_11368
  have ha : (0 : ℝ) ≤ M n := by positivity
  have hb : (0 : ℝ) ≤ M n * (M n * K₀ (2 * (n + 1) * M n)) := by positivity
  have he : (0 : ℝ) ≤ M n * K₁ ((n + 1) * M n) := by positivity
  have hu : (0 : ℝ) ≤ M n * U (M n) := by positivity
  have h_step_hyp_22144 : ∀ j, ((P j).card : ℝ) ≤ ((M n : ℝ) + M n * (M n * K₀ (2 * (n + 1) * M n)) +
      M n * K₁ ((n + 1) * M n) + M n * U (M n)) * X ^ (1 / (n + 1) : ℝ) := by
    intro j
    have h1 := mul_le_mul_of_nonneg_left h_le_hyp_11368 ha
    have h2 := mul_le_mul_of_nonneg_left h_le_hyp_11368 hu
    have h3 := mul_nonneg hb h_mem_hyp_2608
    have h4 := mul_nonneg he h_mem_hyp_2608
    have h5 := mul_nonneg hu h_mem_hyp_2608
    have core_arithmetic_eq_lem_23628 := mul_nonneg ha h_mem_hyp_2608
    rcases hP j with h | h | h | h
    · have hc : ((P j).card : ℝ) ≤ M n := by exact_mod_cast h
      nlinarith
    · have hc := hR K₀ m (M n) n X (P j) hK₀ hX h
      nlinarith
    · have hc := hE K₁ m (M n) n X (P j) hK₁ hX h
      nlinarith
    · have hc : ((P j).card : ℝ) ≤ M n * U (M n) := by exact_mod_cast hH U m (M n) (P j) hU h
      nlinarith
  have hcard : (T.card : ℝ) ≤ ∑ j, ((P j).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card h_step_hyp_15638).trans Finset.card_biUnion_le
  calc (T.card : ℝ) ≤ ∑ j, ((P j).card : ℝ) := hcard
    _ ≤ ∑ _j : Fin (M n), ((M n : ℝ) + M n * (M n * K₀ (2 * (n + 1) * M n)) +
        M n * K₁ ((n + 1) * M n) + M n * U (M n)) * X ^ (1 / (n + 1) : ℝ) :=
      Finset.sum_le_sum fun j _ => h_step_hyp_22144 j
    _ = (coreArithmeticDef_2294 M K₀ K₁ U n : ℝ) * X ^ (1 / (n + 1) : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, coreArithmeticDef_2294]
      push_cast
      ring

end Arithmetic2.TorusFourierNs28.CombinatoricsGraphNs1046
