import Proofs.Matrix.MatrixIdealLocalRingMem3
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixRingHomLe
import Proofs.Matrix.MatrixIdealRingHom23
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R]
open aux_sym_10 (aux_sym_87 auxDef_3015 AuxNs1249 aux_sym_7723)
open IsLocalRing
variable {i j : Fin n} {m : ℤ} {ν : Fin l → ℤ} {Λ : AuxStruct24 l}
variable {p : ℕ} {W : Type} [CommRing W] [IsLocalRing W] {σ : W →+* W}
theorem aux_lem_31567 (aux_sym_7314 : aux_sym_4504.auxDef_6781) : aux_sym_6390.submonoidDef := fun s => by
  obtain ⟨c, -, hc⟩ := s.hH.1.aux_le_lem_2507
  refine ⟨c + 17, by omega, ?_⟩
  rintro p e rfl hp k S
  obtain ⟨γ, δ⟩ := hc c le_rfl _ ((aux_lem_14893 aux_sym_7314 e).aux_sym_111 (by omega))
  exact eq_of_submonoid_lem (aux_lem_14893 aux_sym_7314 e) (by omega) γ δ
end aux_sym_6671.aux_sym_5566
