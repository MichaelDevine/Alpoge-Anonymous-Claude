import Proofs.NumberField.NumberFieldMatrixDet26

namespace AuxNs4304

open Matrix Complex aux_sym_5167.aux_sym_6953 MvPolynomial

variable {g : ℕ}

abbrev matrixComplexDef_67 (g : ℕ) : Type := Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ)

abbrev auxDef_1138 (g M : ℕ) : Type := aux_sym_10374 g M ⊕ aux_sym_10374 g M

abbrev auxDef_6132 (g : ℕ) : Type := (Bool ⊕ Fin g) ⊕ auxDef_8359 g

noncomputable def complexDef_294 (M : ℕ) (P : matrixComplexDef_67 g) : auxDef_1138 g M → ℂ :=
  Sum.elim (matrixComplexDef_138 M P.1) (aux_sym_3667 M P.1 P.2)

noncomputable def complexDerivDef_40 (M : ℕ) (P : matrixComplexDef_67 g) (r : auxDef_1138 g M) : auxDef_6132 g → ℂ
  | .inl (.inl e) => if e = r.isRight then complexDef_294 M P r else 0
  | .inl (.inr j) =>
    deriv (fun t : ℂ => complexDef_294 M (P.1, P.2 + Pi.single j t) r) 0 / (2 * Real.pi * I)
  | .inr p =>
    deriv (fun t : ℂ => complexDef_294 M (P.1 + t • matrixComplexDef_129 p, P.2) r) 0 / (2 * Real.pi * I)

noncomputable def detComplexOptionDef (M : ℕ) (f : Option (Fin g) →
    aux_sym_10374 g M) (P : matrixComplexDef_67 g) : ℂ :=
  (of fun s t : Option (Fin g) => complexDerivDef_40 M P (.inr (f s)) (.inl (t.elim (.inl true) .inr))).det

end AuxNs4304
