import Proofs.WittVector.WittMvpolyMatrix57
import Proofs.WittVector.WittMvpolySubmodule90
import Proofs.WittVector.WittMvpolyMatrixMem15
import Proofs.WittVector.WittMvpolyRingHomEq21
import Proofs.MvPolynomial.MvpolyFinsetCoeff28
import Proofs.General.AuxLemmas1324

namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
theorem aux_decl_936 : mvpolyPrimeDef_21 := by
  intro m N p _ hp K _ _ Q γ h₀ h₁ h₂
  have e : aux_sym_4781.AuxNs6450.auxDef_13050 (2 * (m + 1 - 1)) N = (N + 2 * m + 4) ^ (4 * m + 2) := by
    rw [show 4 * m + 2 = 2 * (2 * m) + 2 by ring]
    rfl
  obtain ⟨h, δ, a, b, c, f⟩ :=
    aux_sym_4781.AuxNs6450.aux_lem_26634 (m + 1) N p m.succ_pos (e ▸ hp) K Q γ h₀ h₁ h₂
  refine ⟨h, δ, a, b, e ▸ c, ?_⟩
  convert f using 2
  push_cast
  ring

theorem aux_lem_4455 : wittMvpolySubmoduleDef_27 := aux_lem_28455 aux_decl_936 aux_lem_26396
    aux_lem_30768 aux_lem_8457 aux_lem_29388

end aux_sym_4781.AuxNs4098

