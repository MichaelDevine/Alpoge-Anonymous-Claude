import Proofs.Matrix.MatrixDetTrace13

namespace AuxNs4304

open AuxNs2092.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

structure AuxNs393 (ν : Type) [Fintype ν] where
  map : V ν ≃ₗ[ℝ] V ν
  aux_sym_8482 : (ν → ℤ) × (ν → ℤ)
  fld_401 : ∀ l, ∃ l', map (aux_sym_5846 l) = aux_sym_5846 l'
  fld_43 : ∀ l, ∃ l', map.symm (aux_sym_5846 l) = aux_sym_5846 l'
  sym_map : ∀ a b, sym (map a) (map b) = sym a b

def AuxNs393.AuxNs4634 (T : AuxNs393 ν) (Ω W : Matrix ν ν ℂ) (κ : ℂ) : Prop :=
  κ ≠ 0 ∧ (∃ A : Matrix ν ν ℂ, A.det ^ 4 = κ ^ 8 ∧ ∀ a, aux_sym_5201 W (T.map a) = A *ᵥ aux_sym_5201 Ω a) ∧
    ∀ a, aux_sym_4578 Ω a = κ * aux_sym_79 1 (aux_decl_185 2 T.aux_sym_8482) (aux_sym_4578 W) (T.map a)

end AuxNs4304
