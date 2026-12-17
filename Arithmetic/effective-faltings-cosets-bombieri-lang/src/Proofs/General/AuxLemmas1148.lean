module
public import Proofs.Computability.Computable111
public import Proofs.General.AuxLemmas1171

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

open aux_sym_4157 AuxNs3019 aux_sym_5167.AuxNs3164

theorem aux_lem_8418 {K : ℕ → ℕ} (hK : auxDef_4824 K) (h₁ : AuxNs5353)
    (h₂ : logDef_28) (h₃ : AuxNs5453) (h : AuxNs5812) :
    auxDef_9726 (auxDef_12560 K) := by
  intro j x hx
  have hK' : NaturalInequalityAtInternal (1 / (5 * ((j : ℝ) + 1))) (K (5 * j + 4)) := by
    have h' := hK (5 * j + 4)
    have he : (1 : ℝ) / (((5 * j + 4 : ℕ) : ℝ) + 1) = 1 / (5 * ((j : ℝ) + 1)) := by
      push_cast
      ring
    rwa [he] at h'
  exact h h₁ h₂ h₃ j (K (5 * j + 4)) x hK' hx

theorem aux_lem_18819 {K : ℕ → ℕ} (hK : auxDef_4824 K)
    (h : AuxNs692) : auxDef_3774 (auxDef_13259 K) := by
  have h' := hK 9
  have he : (1 : ℝ) / (((9 : ℕ) : ℝ) + 1) = 1 / 10 := by norm_num
  rw [he] at h'
  exact h (K 9) (aux_lem_31392 (by norm_num) h')

end aux_sym_5167.AuxNs3164.AuxNs3439
