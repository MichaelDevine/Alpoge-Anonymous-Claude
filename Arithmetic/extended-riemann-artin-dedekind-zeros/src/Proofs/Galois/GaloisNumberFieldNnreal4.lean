module

public import Proofs.Galois.GaloisNumberFieldDistLe16

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824

open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_10207.AuxNs1824.aux_sym_223
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_2453 : galoisNumberFieldExpDef L := by
  obtain ⟨c₀, hc₀, hS⟩ := aux_lem_21050 (L := L)
  refine ⟨c₀, hc₀, fun h aux_sym_9065 m0 hL => ⟨auxDef_8594 h.toExt, ?_⟩⟩
  intro p ι _ ℓ A R B ρ o E hA hρ ho ho' aux_sym_8683 hpr hn hE hι hR hB h_step_6701 h_step_28124 h_step_29386 aux_sym_10160
  obtain ⟨U, hlen, hb⟩ := hS h aux_sym_9065 m0 hL p ι ℓ A R B ρ o E hA hρ ho ho' aux_sym_8683 hpr hn hE hι hR hB h_step_6701 h_step_28124
    h_step_29386 aux_sym_10160
  have h_step_22640 : 0 < ρ := by linarith
  have hinv : ρ⁻¹ ≤ ρ / 2 := by
    rw [inv_le_iff_one_le_mul₀ h_step_22640]
    nlinarith
  exact ⟨U.s.auxDef_274, hlen, U.aux_lem_150 (by linarith) hn (ho'.trans hinv) hb⟩

end aux_sym_10207.AuxNs1824
