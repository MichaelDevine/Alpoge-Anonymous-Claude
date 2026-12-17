module
public import Proofs.Measure.MeasurePolyPrime4

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833.Field.AuxNs6869
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033

variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem aux_le_lem_9159 (s w : OnePoint K) (z : M.F) {ξ : aux_sym_3096 p M} (hξ : ξ.AuxNs1207) :
    AuxNs4528.aux_sym_281 s z ξ - ξ.aux_sym_92 ≤ aux_sym_6129 (ξ.aux_sym_347 w) z := by
  obtain ⟨b, hb⟩ : ∃ b : OnePoint K, b ≠ s := exists_ne s
  have h := aux_sym_1955 p hb.symm z 0 hξ
  rw [AuxNs4528.aux_eq_zero_lem_1836, aux_sym_10020.aux_sym_4274] at h
  have h2 := AuxNs4528.aux_le_lem_412 ξ (AuxNs4528.aux_sym_2745 _ z) w
  rw [AuxNs4528.aux_eq_lem_12057] at h2
  linarith

end aux_sym_9833.Field.AuxNs6869
