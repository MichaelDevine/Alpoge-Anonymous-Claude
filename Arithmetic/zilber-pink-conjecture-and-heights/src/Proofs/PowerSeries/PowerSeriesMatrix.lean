import Proofs.Derivation.DerivationPowerSeriesMatrixEq2
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.PowerSeries.PowerSeriesMatrixIdeal3
import Proofs.Matrix.MatrixDetIdealLe6
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162
open Matrix aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.aux_sym_6424 PowerSeries
namespace aux_sym_8100
variable {n l : ℕ} {H : aux_sym_7836.AuxNs4060 n l} {μ : Fin l → ℤ} {Λ : aux_sym_5566.AuxStruct24 l} {A : Type} [CommRing A] {Z : aux_sym_3583 n A}
end aux_sym_8100
theorem aux_lem_7083 (aux_sym_7314 : auxDef_6781) : powerSeriesIdealRingHomDef_2 := fun s => by
  obtain ⟨c, c0, g⟩ := aux_lem_2426 s.hH.1
  refine ⟨c, c0, ?_⟩
  rintro p e rfl l R _
  obtain ⟨aux_sym_838, g⟩ := g p e.μ e.v.hp.1 l fun i => by
    have := e.hH.2.2 i
    have := (e.s.w i).2
    rw [abs_le]; omega
  exact aux_sym_8100.power_series_ideal_eq_zero_of_prime_lem e.toAuxStruct242 e.v.hp.1 aux_sym_838 (aux_sym_7314.2 p e).2.2.1 g
end aux_sym_6671.aux_sym_5162
