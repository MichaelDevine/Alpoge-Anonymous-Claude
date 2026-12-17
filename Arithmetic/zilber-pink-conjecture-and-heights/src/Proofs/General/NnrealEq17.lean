module
public import Proofs.Metric.DistNnrealFinsetEq14

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 aux_sym_10033

variable {𝔽 : Type} [Field 𝔽] [Infinite 𝔽] {M : aux_sym_3844.{0} 𝔽}

theorem aux_eq_lem_8242 {k : ℕ} (D : AuxStruct29 M k) {a : ℝ} (ha : a ≤ -(D.aux_sym_5734 : ℝ)) : D.aux_sym_228.step a = AuxNs4727.const ⊤ := by
  show D.aux_sym_7152 (D.aux_sym_204 a) = AuxNs4727.const ⊤
  have hc : ⌈a⌉ ≤ -(D.aux_sym_5734 : ℤ) := Int.ceil_le.2 (by exact_mod_cast ha)
  have hi : 2 * D.aux_sym_5734 < D.aux_sym_204 a := by unfold AuxStruct29.aux_sym_204; omega
  apply AuxNs4727.ext
  funext e'
  rw [AuxNs4727.aux_eq_lem_15885]
  exact D.aux_eq_lem_7189 hi e'

theorem aux_eq_lem_16571 {k : ℕ} (D : AuxStruct29 M k) {a : ℝ} (ha : (D.aux_sym_5734 : ℝ) < a) : D.aux_sym_228.step a = AuxNs4727.const ⊥ := by
  show D.aux_sym_7152 (D.aux_sym_204 a) = AuxNs4727.const ⊥
  have hc : (D.aux_sym_5734 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  have hi : D.aux_sym_204 a = 0 := by unfold AuxStruct29.aux_sym_204; omega
  rw [hi]
  apply AuxNs4727.ext
  funext e'
  rw [AuxNs4727.aux_eq_lem_1469]
  exact D.aux_eq_lem_9561 e'

theorem aux_le_lem_4423 (hM : M.aux_sym_127 = 1) (𝔟 : AuxNs4727 M) : 𝔟.aux_sym_332 ≤ 1 := by
  rw [← 𝔟.aux_sym_5305 (p := ((1 : ℚ), (0 : ℚ))) (by simp)]
  calc _ ≤ aux_sym_3844.aux_sym_6360 (⊤ : M.Sub Unit) := aux_sym_3844.aux_sym_4351.monotone le_top
    _ = 1 := by rw [aux_sym_3844.aux_eq_lem_930, hM]; simp

end aux_sym_9833.Field
