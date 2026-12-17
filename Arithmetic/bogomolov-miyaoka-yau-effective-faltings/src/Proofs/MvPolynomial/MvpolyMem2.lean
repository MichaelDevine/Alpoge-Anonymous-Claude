module
public import Proofs.LocalRing.LocalRingRingHomAlgHomMem

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890.AuxNs5351
open aux_sym_4157 MvPolynomial

theorem aux_mem_lem_1338 (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O)
    (hx : ∀ i, P.x i / P.x b ∈ O) (q : PrimeSpectrum (P.aux_sym_7565 b))
    (hq : ∀ s : P.aux_sym_7565 b, s ∉ q.asIdeal → O.valuation (s : P.K) = 1) {y : P.K}
    (hy : P.AuxNs2595 b q y) : y ∈ O := by
  obtain ⟨s, hs, hsy⟩ := hy
  have hs1 := hq s hs
  have hs0 : (s : P.K) ≠ 0 := by
    rintro h
    rw [h, map_zero] at hs1
    exact zero_ne_one hs1
  have hinv : (s : P.K)⁻¹ ∈ O := O.mem_of_valuation_le_one _ (by rw [map_inv₀, hs1, inv_one])
  rw [← inv_mul_cancel_left₀ hs0 y]
  exact O.mul_mem _ _ hinv (aux_mem_lem_2145 P O b hQ hx hsy)

theorem aux_eq_lem_10954 (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (hx : ∀ i, P.x i / P.x b ∈ O) (q : PrimeSpectrum (P.aux_sym_7565 b))
    (hq : ∀ s : P.aux_sym_7565 b, s ∉ q.asIdeal → O.valuation (s : P.K) = 1) {j : Fin P.r}
    (hj : P.g j = 1) {u : P.K}
    (hu : P.aevalDef_2 b q u) :
    O.valuation u = 1 ∧ ∃ s ∈ P.aux_sym_7565 b, O.valuation s = 1 ∧ s * u ∈ P.aux_sym_7565 b := by
  obtain ⟨hu0, hreg⟩ := hu
  obtain ⟨N, h1, h2⟩ := hreg j
  simp only [hj, map_one, one_pow, one_mul] at h1 h2
  have hle := (O.valuation_le_one_iff u).2 (aux_mem_lem_1338 P O b hQ hx q hq h1)
  have hle' := (O.valuation_le_one_iff u⁻¹).2 (aux_mem_lem_1338 P O b hQ hx q hq h2)
  have hmul : O.valuation u * O.valuation u⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hu0, map_one]
  refine ⟨le_antisymm hle ?_, ?_⟩
  · calc (1 : _) = O.valuation u * O.valuation u⁻¹ := hmul.symm
      _ ≤ O.valuation u * 1 := by gcongr
      _ = O.valuation u := mul_one _
  · obtain ⟨s, hs, aux_sym_10045⟩ := h1
    exact ⟨s, s.2, hq s hs, aux_sym_10045⟩

end aux_sym_5167.AuxNs890.AuxNs5351
