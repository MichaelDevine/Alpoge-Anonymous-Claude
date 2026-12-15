module
public import Proofs.PolynomialRings.PolynomialRingsNs1784DerivSumEq

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1784

theorem sum_eq_of_val_lem {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    (O : ValuationSubring K)
    (y : ι → K) (hA : ∀ a ∈ Algebra.adjoin ℚ (Set.range y), a ∈ O) {w s : K}
    (hs : s ∈ Algebra.adjoin ℚ (Set.range y)) (hs₁ : O.valuation s = 1)
    (h_step_hyp_14074 : s * w ∈ Algebra.adjoin ℚ (Set.range y)) (hw : O.valuation w = 1) :
    ∃ c : ι → K, (∀ l, c l ∈ O) ∧ ∀ D : Derivation ℚ K K, D w / w = ∑ l, c l * D (y l) := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs₁
  obtain ⟨a, h_le_hyp_12114, ha⟩ := sum_eq_lem_992 y h_step_hyp_14074
  obtain ⟨b, h_mvpoly_poly_mem_hyp_4, hb⟩ := sum_eq_lem_992 y hs
  have h_ideal_mem_hyp_32 : w ∈ O := (O.valuation_le_one_iff w).mp hw.le
  have hinv : (s * w)⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, map_mul, hs₁, hw]
    simp
  refine ⟨fun l => (a l - w * b l) * (s * w)⁻¹,
    fun l => mul_mem (sub_mem (hA _ (h_le_hyp_12114 l)) (mul_mem h_ideal_mem_hyp_32 (hA _ (h_mvpoly_poly_mem_hyp_4 l)))) hinv, fun D => ?_⟩
  have hD : D (s * w) = s * D w + w * D s := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hsum : ∑ l, (a l - w * b l) * (s * w)⁻¹ * D (y l) =
      (∑ l, a l * D (y l) - w * ∑ l, b l * D (y l)) * (s * w)⁻¹ := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [hsum, ← ha D, ← hb D, hD]
  field_simp
  ring

end Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1784
