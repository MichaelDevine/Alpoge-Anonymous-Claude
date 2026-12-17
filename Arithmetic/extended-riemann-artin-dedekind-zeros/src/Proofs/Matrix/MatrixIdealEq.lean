module
public import Proofs.Matrix.MatrixDetIdealDefs

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field
open aux_sym_4249

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem AuxNs521.aux_sym_10596 {T : aux_sym_223} {ω : Module.Basis D ℤ O} {P : Nat.Primes} {𝔓 : Ideal O}
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} {f : ℕ} (aux_sym_10660 : AuxNs521 T ω P 𝔓 u f) {Γ : Type} [Group Γ]
    (a : T.AuxStruct247 Γ) (a' : aux_sym_10660.T'.AuxStruct247 Γ)
    (ha : ∀ (g : Γ) {κ : Type} [Fintype κ], ∀ S ∈ aux_sym_10660.T'.C κ, aux_sym_10660.J κ (a'.app g S) = a.app g (aux_sym_10660.J κ S))
    (g : Γ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : aux_sym_10660.T'.Sub κ) (hS : S ∈ aux_sym_10660.T'.C κ) :
    a'.app g (aux_sym_10660.iso κ' (((aux_sym_10660.iso κ).symm S).map t)) = aux_sym_10660.iso κ' (((aux_sym_10660.iso κ).symm (a'.app g S)).map t) := by
  apply (aux_sym_10660.J κ').injective
  rw [ha g _ (aux_sym_10660.matrix_fld_21 t S hS), aux_sym_10660.matrix_fld_10, aux_sym_10660.matrix_fld_10, ha g S hS, matrixDef_296, matrixDef_296,
    a.map g _ _ ((aux_sym_10660.aux_sym_10279 S).1 hS).1]

end aux_sym_9833.Field
