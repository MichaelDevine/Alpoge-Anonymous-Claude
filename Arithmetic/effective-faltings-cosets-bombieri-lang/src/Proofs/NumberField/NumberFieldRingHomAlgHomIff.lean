module
public import Proofs.NumberField.NumberFieldDerivationMatrix

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs1730
open aux_sym_4157 NumberField Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228

theorem comap_iff_of_ring_hom_lem_13 {K L : Type} [Field K] [Field L] (f : K →+* L) (O : ValuationSubring L) (x : K) :
    1 ≤ (O.comap f).valuation x ↔ 1 ≤ O.valuation (f x) := by
  by_cases hx : x = 0
  · subst hx
    simp
  have h1 : (O.comap f).valuation x ≠ 0 := by simpa using hx
  have h2 : O.valuation (f x) ≠ 0 := by simpa using hx
  rw [← inv_le_one₀ (zero_lt_iff.2 h1), ← inv_le_one₀ (zero_lt_iff.2 h2), ← map_inv₀, ← map_inv₀, ValuationSubring.valuation_le_one_iff,
    ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap, map_inv₀]

theorem alg_hom_le_lem_45 {K α β : Type} [Field K] [CharZero K] (a : α → K) (b : β → K)
    (c : ℚ) (hc : c ≠ 0) (h : ∀ O : ValuationSubring K, AuxNs711 O a → ∃ j, 1 ≤ O.valuation (b j))
    (O : ValuationSubring (AlgebraicClosure K)) (h_step_300 : ∀ q : ℚ, (q : AlgebraicClosure K) ∈ O)
    (ha : ∀ i, algebraMap K (AlgebraicClosure K) (a i * c) ∈ O) :
    ∃ j, 1 ≤ O.valuation (algebraMap K (AlgebraicClosure K) (b j)) := by
  have hO : AuxNs711 (O.comap (algebraMap K (AlgebraicClosure K))) a := by
    refine ⟨fun q => ?_, fun i => ?_⟩
    · rw [ValuationSubring.mem_comap, map_ratCast]
      exact h_step_300 q
    · have hai : algebraMap K (AlgebraicClosure K) (a i) =
          algebraMap K (AlgebraicClosure K) (a i * c) * algebraMap K (AlgebraicClosure K) ((c⁻¹ : ℚ) : K) := by
        rw [← map_mul, mul_assoc, Rat.cast_inv, mul_inv_cancel₀ (Rat.cast_ne_zero.2 hc), mul_one]
      rw [ValuationSubring.mem_comap, hai]
      refine O.mul_mem _ _ (ha i) ?_
      rw [map_ratCast]
      exact h_step_300 _
  obtain ⟨j, hj⟩ := h _ hO
  exact ⟨j, (comap_iff_of_ring_hom_lem_13 _ O (b j)).1 hj⟩

end aux_sym_5167.AuxNs416.AuxNs1730
