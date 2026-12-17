import Proofs.NumberField.NumberFieldPlaceMvpoly43

noncomputable section
namespace aux_sym_5167.AuxNs108
open NumberField

namespace AuxNs1937

variable {F : Type} [Field F] [NumberField F]

theorem eq_of_place_lem_11 (P : FinitePlace F) {z : F} (hz : z ≠ 0) :
    P z = (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P z) := by
  have h0 : P.maximalIdeal.valuation F z ≠ 0 := (Valuation.ne_zero_iff _).mpr hz
  conv_lhs => rw [← FinitePlace.mk_maximalIdeal P]
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ h0, WithZero.toAdd_unzero_eq_log, order, neg_neg]
  push_cast
  rfl

theorem ideal_lt_lem (P : FinitePlace F) : (1 : ℝ) < Ideal.absNorm P.maximalIdeal.asIdeal := by
  have h1 : Ideal.absNorm P.maximalIdeal.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact P.maximalIdeal.isPrime.ne_top
  have h0 : Ideal.absNorm P.maximalIdeal.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact P.maximalIdeal.ne_bot
  exact_mod_cast (by omega : 1 < Ideal.absNorm P.maximalIdeal.asIdeal)

theorem ideal_le_of_place_lem_2 (P : FinitePlace F) {y z : F} (hz : z ≠ 0) (h : P y < P z) :
    P y * Ideal.absNorm P.maximalIdeal.asIdeal ≤ P z := by
  by_cases hy : y = 0
  · rw [hy, map_zero, zero_mul]
    exact apply_nonneg P z
  have hN := ideal_lt_lem P
  rw [eq_of_place_lem_11 P hz, eq_of_place_lem_11 P hy] at h ⊢
  have hlt := (zpow_lt_zpow_iff_right₀ hN).mp h
  calc (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P y) * Ideal.absNorm P.maximalIdeal.asIdeal
      = (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P y + 1) := by
        rw [zpow_add_one₀ (by positivity)]
    _ ≤ (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P z) :=
        zpow_le_zpow_right₀ hN.le (by omega)

end AuxNs1937

theorem aux_lem_7271 : AuxNs1937 :=
  fun _ _ _ P => ⟨fun _ hz => AuxNs1937.eq_of_place_lem_11 P hz, fun _ _ hz h => AuxNs1937.ideal_le_of_place_lem_2 P hz h⟩

end aux_sym_5167.AuxNs108
