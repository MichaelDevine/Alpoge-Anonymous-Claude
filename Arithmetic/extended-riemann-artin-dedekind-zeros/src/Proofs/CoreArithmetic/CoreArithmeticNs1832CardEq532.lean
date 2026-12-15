module
public import Proofs.CombinatoricsGraph.CoreArithmeticNs3244CombinatoricsGraphLe
public import Proofs.CoreArithmetic.CoreArithmeticNs1832LogExpLe

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244.CoreArithmeticNs1832

open ArtinDedekindLSeries.CutOutInWeight

theorem card_eq_lem_532 (Φ : Type) [Fintype Φ] (n : ℕ) :
    (Fintype.card (ArtinGaloisNs1314 Φ (1 / 20) n) : ℝ) = Fintype.card (Φ × Fin (n + 1)) * (1200 * n + 1) := by
  show (Fintype.card ((Φ × Fin (n + 1)) × Fin (convexMeasureDef_68 (1 / 20) n + 1)) : ℝ) = _
  rw [Fintype.card_prod (Φ × Fin (n + 1)), Fintype.card_fin]; push_cast; rw [core_arithmetic_eq_lem_18704]

theorem card_le_lem_1118 (Φ : Type) [Fintype Φ] [Nonempty Φ] (n h₀ : ℕ) (hh : (10 : ℝ) ^ 5 ≤ 2 ^ h₀) :
    (1 : ℝ) ≤ Fintype.card (CoreArithmeticStruct498 Φ (1 / 20) n h₀ × Fin (n + 1)) ∧
    (Fintype.card (CoreArithmeticStruct498 Φ (1 / 20) n h₀ × Fin (n + 1)) : ℝ) ≤
      Fintype.card (Φ × Fin (n + 1)) * (1200 * n + 1) * 2 ^ h₀ ∧
    (Fintype.card (Φ × Fin (n + 1)) : ℝ) * (1200 * n + 1) * 2 ^ h₀ ≤
      640000 * Fintype.card (CoreArithmeticStruct498 Φ (1 / 20) n h₀ × Fin (n + 1)) := by
  haveI := combinatorics_graph_eq_lem_782 (r := n) hh
  haveI : Nonempty (CoreArithmeticStruct498 Φ (1 / 20) n h₀) := inferInstanceAs (Nonempty (Φ × _))
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hΦ : (0 : ℝ) ≤ Fintype.card Φ := Nat.cast_nonneg _
  have e1 : Fintype.card (CoreArithmeticStruct498 Φ (1 / 20) n h₀) = Fintype.card Φ * Fintype.card (CoreArithmeticStruct448 (1 / 20) n h₀) :=
    Fintype.card_prod Φ (CoreArithmeticStruct448 (1 / 20) n h₀)
  have eL : (Fintype.card (CoreArithmeticStruct498 Φ (1 / 20) n h₀ × Fin (n + 1)) : ℝ) =
      Fintype.card Φ * Fintype.card (CoreArithmeticStruct448 (1 / 20) n h₀) * (n + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, e1]; push_cast; ring
  have core_arithmetic_le_lem_5014 : (Fintype.card (Φ × Fin (n + 1)) : ℝ) = Fintype.card Φ * (n + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  refine ⟨by exact_mod_cast Fintype.card_pos, ?_, ?_⟩
  · have h1 := card_le_lem_310 Φ (1 / 20) n h₀
    rw [e1] at h1
    have h2 : (Fintype.card Φ * Fintype.card (CoreArithmeticStruct448 (1 / 20) n h₀) : ℝ) ≤
        Fintype.card Φ * ((convexMeasureDef_68 (1 / 20) n + 1) * 2 ^ h₀) := by exact_mod_cast h1
    rw [core_arithmetic_eq_lem_18704] at h2
    rw [eL, core_arithmetic_le_lem_5014]
    linarith only [mul_le_mul_of_nonneg_right h2 (by linarith only [core_arithmetic_le_lem_1142] : (0 : ℝ) ≤ n + 1)]
  · have h1 := card_le_lem_572 (r := n) hh
    push_cast at h1; rw [core_arithmetic_eq_lem_18704] at h1
    rw [eL, core_arithmetic_le_lem_5014]
    linarith only [mul_le_mul_of_nonneg_left h1 (mul_nonneg hΦ (by linarith only [core_arithmetic_le_lem_1142] : (0 : ℝ) ≤ n + 1))]

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244.CoreArithmeticNs1832
