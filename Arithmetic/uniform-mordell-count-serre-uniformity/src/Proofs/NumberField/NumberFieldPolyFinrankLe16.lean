module
public import Proofs.NumberField.NumberFieldPlaceDerivation6

@[expose] public section

noncomputable section
namespace AuxNs3019.Integral
open NumberField Height Module Polynomial aux_sym_5167.V aux_sym_4157 AuxNs3019.AuxNs6255

variable {F : Type} [Field F] [NumberField F]

theorem aux_le_lem_9733 (a b x : F) : 0 ≤ auxDef_8140 a b x := by
  unfold auxDef_8140
  have : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  exact div_nonneg (logHeight_nonneg _) (by positivity)

theorem aux_eq_lem_900 {u : F} (hu : u ≠ 0) (a b x : F) :
    auxDef_8140 (u ^ 4 * a) (u ^ 6 * b) (u ^ 2 * x) = auxDef_8140 a b x := by
  have h : ![(u ^ 2 * x) ^ 6, (u ^ 4 * a) ^ 3, (u ^ 6 * b) ^ 2] =
      u ^ 12 • ![x ^ 6, a ^ 3, b ^ 2] := by
    ext i; fin_cases i <;> simp <;> ring
  simp only [auxDef_8140, h, logHeight_smul_eq_logHeight _ (pow_ne_zero 12 hu)]

end AuxNs3019.Integral
