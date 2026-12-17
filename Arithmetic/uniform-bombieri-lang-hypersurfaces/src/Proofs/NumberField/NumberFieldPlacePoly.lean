import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs604

open Polynomial NumberField

variable {L : Type} [Field L] [NumberField L]

def aux_sym_245 (u u' : Fin 2 → L) : L := u 0 * u' 1 - u 1 * u' 0

noncomputable def placeDef_35 (w : FinitePlace L) (u : Fin 2 → L) : ℝ := max (w (u 0)) (w (u 1))

noncomputable def aux_sym_78 (w : FinitePlace L) (u u' : Fin 2 → L) : ℝ :=
  w (aux_sym_245 u u') / (placeDef_35 w u * placeDef_35 w u')

noncomputable def aux_sym_2567 (D : ℕ) (w : FinitePlace L) (p : ℕ) (u u' : Fin 2 → L) : ℝ :=
  Real.log (max 1 (aux_sym_78 w u u' ^ D / w (p : L)))

end AuxNs604
