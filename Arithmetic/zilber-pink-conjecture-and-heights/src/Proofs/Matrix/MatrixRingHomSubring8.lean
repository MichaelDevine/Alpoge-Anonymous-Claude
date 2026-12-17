import Proofs.Matrix.MatrixLinearMapRingHomDefs2
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixRingHomLe
import Proofs.Matrix.MatrixLocalRingRingHom
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566.AuxNs3190
open Matrix aux_sym_6671.L aux_sym_10
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {Λ Λ' : AuxStruct24 l} {ν μ ρ q q' : Fin l → ℤ}
section
variable {R : Type} [CommRing R] {A : Subring R} {g g' : aux_sym_5046 n R} {ϖ : Rˣ}
variable {R' : Type} [CommRing R'] (φ : R →+* R')
end
variable {K : Type} [Field K] {O : ValuationSubring K} {ϖ : Kˣ} {g g' b : aux_sym_5046 n K} (φ : aux_sym_10328 O ϖ)
include φ
variable (γ' : aux_sym_2617 H O.toSubring)
include γ'
omit φ γ'
theorem aux_lem_15568 : aux_sym_4504.ringHomSubringDef_6 := fun _ _ _ σ => σ.aux_le_lem_2507.aux_lem_508 fun c h => ⟨h.1, fun _ K _ _ _ ι ok _ =>
  aux_lem_18527 ⟨(h.2 c le_rfl K ok.unit').1, (h.2 c le_rfl K ok.unit').2⟩ ι⟩
end aux_sym_6671.aux_sym_5566.AuxNs3190
