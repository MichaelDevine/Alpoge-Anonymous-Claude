module
public import Proofs.MvPolynomial.MvpolyPrimeSqrt

@[expose] public section

namespace aux_sym_5167.AuxNs191
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

theorem aux_lem_30477 : mvpolyPrimeDef_20 := by
  intro p _ n r F x y A
  rw [algHomPrimeDef_12, ev, ev]
  refine (MvPolynomial.aeval_rename _ _ _).trans ?_
  congr 2
  funext v
  simp only [Function.comp_apply, wittDef_21]
  have h : mvpolyDef_198 r F x y (auxDef_2752 (r ^ 2 + 1) v.1.1) = ![x, y] v.1.1 := by
    obtain ⟨⟨i, j⟩, aux_sym_6589⟩ := v
    fin_cases i <;> rfl
  exact congrArg (fun t : ℤ => (t : WittVector p (aux_sym_1256.aux_sym_7932 p)).coeff v.1.2) h

end aux_sym_5167.AuxNs191
