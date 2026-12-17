import Proofs.General.AuxLemmas1363

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs1575

private theorem log_le_lem_752 (A : AuxStruct6) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) :
    0 ≤ Real.log ℓ * A.B.auxDef_9267 ℓ U U' :=
  mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

private theorem aux_le_lem_4095 (A : AuxStruct6) (U U' : A.M.Sub Unit) : 0 ≤ A.B.aux_decl_345 U U' :=
  tsum_nonneg fun ℓ => log_le_lem_752 A ℓ U U'

end AuxNs1575

open AuxNs1575 in
theorem aux_lem_19557 (parts : Box.auxDef_4022) : AuxNs1575 := by
  obtain ⟨aux_sym_8921, hsum, h_step_23599⟩ := parts
  intro A U U' hU hU'
  have hsup := aux_sym_8921 A U U' hU hU'
  have hs := A.aux_le_lem_1636 (A.aux_lem_28282 hU hU')
  have hi := A.aux_le_lem_1636 (A.aux_lem_2807 hU hU')
  have h_step_8510 := aux_le_lem_4095 A U U'
  refine ⟨⟨fun ℓ => ENNReal.toReal_nonneg, fun s => ?_⟩, by linarith, by linarith, h_step_23599 A U U' hU hU'⟩
  have hle : ∑ ℓ ∈ s, Real.log ℓ * A.B.auxDef_9267 ℓ U U' ≤ A.B.aux_decl_345 U U' :=
    (hsum A U U' hU hU').sum_le_tsum s fun ℓ _ => log_le_lem_752 A ℓ U U'
  have heq : ∑ ℓ ∈ s, A.B.auxDef_9267 ℓ U U' * Real.log (ℓ : ℕ) = ∑ ℓ ∈ s, Real.log ℓ * A.B.auxDef_9267 ℓ U U' :=
    Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
  rw [heq]
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs263
