module
public import Proofs.Norm.ZmodPrimeComplex3
public import Proofs.NumberField.NumberFieldFinrankLog40

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open Real UpperHalfPlane AuxNs3019

private theorem aux_le_lem_9488 {p : ℕ} (hp : auxDef_5059 ≤ p) : 100 ≤ p := by
  have h := AuxNs6203.aux_le_lem_5736 hp
  have h2 : (100 : ℝ) ≤ p := le_trans (by norm_num) h
  exact_mod_cast h2

theorem aux_lem_15251 : auxDef_7894 := by
  intro hN hW p _ c τ hp hτ
  exact ⟨hN p c τ (aux_le_lem_9488 hp) hτ,
    fun h => hW p c τ (AuxNs6203.aux_le_lem_5736 hp) hτ h⟩

end aux_sym_5167.AuxNs105.aux_sym_66
