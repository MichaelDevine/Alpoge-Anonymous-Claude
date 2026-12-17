module
public import Proofs.Measure.MeasureIntegralComplex16

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxNs3261
open MeasureTheory aux_sym_5167.V.aux_sym_7037

namespace AuxNs6142

theorem log_lem_62 (G : ℕ → ℕ) (n : ℕ) :
    (28 / ((1 / ((n : ℝ) + 1)) * Real.log 2) + 3) ^ 7 *
        max ((G ⌈1 / ((1 / ((n : ℝ) + 1)) / 2)⌉₊ : ℕ) : ℝ) 0 =
      (28 * (n + 1) / Real.log 2 + 3) ^ 7 * (G (2 * n + 2) : ℝ) := by
  have h1 : 1 / ((1 / ((n : ℝ) + 1)) / 2) = ((2 * n + 2 : ℕ) : ℝ) := by
    push_cast; field_simp
  have h2 : 28 / ((1 / ((n : ℝ) + 1)) * Real.log 2) = 28 * (n + 1) / Real.log 2 := by
    field_simp
  rw [h1, Nat.ceil_natCast, h2, max_eq_left (Nat.cast_nonneg _)]

end AuxNs6142

theorem aux_lem_14487 (hK : AuxNs3806) (hR : AuxNs3330) (hT : AuxNs6471)
    (hC : AuxNs6359) : AuxNs6142 := by
  intro G G' hG h_step_40890 n N hN a
  have hbound := hK _ (hR G h_step_40890)
  have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have h := hbound _ hε N hN a
  simp only at h
  rw [AuxNs6142.log_lem_62] at h
  rw [hT]
  refine h.trans ?_
  unfold complexNormFinsetDef_12
  gcongr
  exact hC G G' hG n

end aux_sym_5167.AuxNs6785.AuxNs3261
