import Mathlib
import Proofs.Scheme.SchemeMvpolyPoly
import Proofs.MvPolynomial.MvpolyMatrixSubmodule31
set_option autoImplicit false

theorem aux_sym_9078.AuxNs2023.aux_decl_675 : aux_sym_9078.aux_sym_10 → aux_sym_9078.auxDef_229 := by
  intro hA2 g M 𝒯 hL
  obtain ⟨-, -, -, aux_sym_8036, -⟩ := hA2 g M 𝒯 hL
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hL
  exact ⟨aux_sym_8036, hB.aux_sym_4076, fun x _ hT hP => hB.image x hT hP⟩
