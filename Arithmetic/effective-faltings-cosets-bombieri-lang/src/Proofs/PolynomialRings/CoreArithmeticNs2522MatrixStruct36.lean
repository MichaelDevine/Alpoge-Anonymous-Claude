import Proofs.MatrixLinear.AbelianHeightsSiegel

namespace CoreArithmeticNs2522

open Matrix Complex Arithmetic2.AbelianHeights MvPolynomial

variable {g : ℕ}

abbrev MatrixStruct36 (g : ℕ) : Type := Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ)

abbrev PolynomialRingsStruct48 (g M : ℕ) : Type := CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M

abbrev PolynomialRingsStruct196 (g : ℕ) : Type := (Bool ⊕ Fin g) ⊕ matrixDef_580 g

noncomputable def derivAbsDef_14 (M : ℕ) (P : MatrixStruct36 g) : PolynomialRingsStruct48 g M → ℂ :=
  Sum.elim (matrixDef_668 M P.1) (matrixDef_362 M P.1 P.2)

noncomputable def derivAbsDef_20 (M : ℕ) (P : MatrixStruct36 g) (r : PolynomialRingsStruct48 g M) : PolynomialRingsStruct196 g → ℂ
  | .inl (.inl e) => if e = r.isRight then derivAbsDef_14 M P r else 0
  | .inl (.inr j) =>
    deriv (fun t : ℂ => derivAbsDef_14 M (P.1, P.2 + Pi.single j t) r) 0 / (2 * Real.pi * I)
  | .inr p =>
    deriv (fun t : ℂ => derivAbsDef_14 M (P.1 + t • matrixDef_632 p, P.2) r) 0 / (2 * Real.pi * I)

noncomputable def detDef_32 (M : ℕ) (f : Option (Fin g) →
    CoreArithmeticNs3768 g M) (P : MatrixStruct36 g) : ℂ :=
  (of fun s t : Option (Fin g) => derivAbsDef_20 M P (.inr (f s)) (.inl (t.elim (.inl true) .inr))).det

end CoreArithmeticNs2522
