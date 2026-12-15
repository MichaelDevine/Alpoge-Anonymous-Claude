import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs184

open Polynomial NumberField

variable {L : Type} [Field L] [NumberField L]

def finrankSubmoduleMatrixDef (u u' : Fin 2 → L) : L := u 0 * u' 1 - u 1 * u' 0

noncomputable def finPlaceFinPlaceDef (w : FinitePlace L) (u : Fin 2 → L) : ℝ := max (w (u 0)) (w (u 1))

noncomputable def complex_analytic_eq_lem_4 (w : FinitePlace L) (u u' : Fin 2 → L) : ℝ :=
  w (finrankSubmoduleMatrixDef u u') / (finPlaceFinPlaceDef w u * finPlaceFinPlaceDef w u')

noncomputable def logFinPlaceDef (D : ℕ) (w : FinitePlace L) (p : ℕ) (u u' : Fin 2 → L) : ℝ :=
  Real.log (max 1 (complex_analytic_eq_lem_4 w u u' ^ D / w (p : L)))

end MatrixLinearNs184
