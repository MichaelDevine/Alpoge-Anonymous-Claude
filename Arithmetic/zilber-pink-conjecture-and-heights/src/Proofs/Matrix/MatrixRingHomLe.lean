import Proofs.Matrix.MatrixLinearMapLocalRing
import Proofs.IntermediateField.IntermediateFieldDetComplex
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
variable {i j : Fin n} {m : ℤ} {ν μ ρ : Fin l → ℤ} {Λ Λ' : AuxStruct24 l} {Ψ : Set (Fin l → ℤ)} {g g' u : aux_sym_5046 n R}
section
variable {R' : Type} [CommRing R'] (φ : R →+* R') (h2 : IsUnit (2 : R))
include h2
variable (s : Function.Surjective φ)
include s
end
section
variable (γ : AuxStruct77 H R) (z : ∀ v ∈ Λ', v ∈ Λ ∧ v ⬝ᵥ μ = 0)
include γ z
end
variable (γ : aux_sym_8465 H R) (δ : AuxNs1249 H R)
include γ δ
omit γ δ
theorem Std.aux_le_lem_2507 (σ : Std H) : aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.Y.aux_sym_10453 n).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 l).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 H))) (aux_sym_4729.Y.aux_sym_326 1) aux_sym_4729.Y.aux_sym_10453 fun c => 0 < c ∧ ∀ c', c ≤ c' → ∀ (R : Type) [CommRing R], IsUnit (c'.factorial : R) → aux_sym_8465 H R ∧ AuxNs1249 H R :=
  aux_sym_4729.AuxNs5718.aux_sym_68 1 σ.aux_sym_9587 fun _ => aux_sym_4729.AuxNs5718.aux_exists_lem_457 σ.aux_sym_9587 (aux_sym_4729.aux_sym_5566.aux_le_lem_8572 σ)
end aux_sym_6671.aux_sym_5566
