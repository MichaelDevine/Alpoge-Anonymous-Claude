import Proofs.CoreArithmetic.CoreArithmeticUnitPart40

namespace CoreArithmeticNs2522

open Matrix Complex Arithmetic2.AbelianHeights MvPolynomial

def PolynomialRingsNs454 {D ι : Type} (H : Set D) (x : D → ι → ℂ) (f : D → ℂ) : Prop :=
  ∃ q : Polynomial (MvPolynomial ι ℚ), q.Monic ∧ ∀ d ∈ H, q.eval₂ (aeval (x d)).toRingHom (f d) = 0

variable {g : ℕ}

abbrev MatrixStruct36 (g : ℕ) : Type := Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ)

abbrev PolynomialRingsStruct48 (g M : ℕ) : Type := CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M

abbrev PolynomialRingsStruct196 (g : ℕ) : Type := (Bool ⊕ Fin g) ⊕ matrixDef_580 g

noncomputable def derivAbsDef_14 (M : ℕ) (P : MatrixStruct36 g) : PolynomialRingsStruct48 g M → ℂ :=
  Sum.elim (matrixDef_668 M P.1) (matrixDef_362 M P.1 P.2)

noncomputable def derivAbsDef_20 (M : ℕ) (P : MatrixStruct36 g) (r : PolynomialRingsStruct48 g M) : PolynomialRingsStruct196 g → ℂ
  | .inl (.inl e) => if e = r.isRight then derivAbsDef_14 M P r else 0
  | .inl (.inr j) => deriv (fun t : ℂ => derivAbsDef_14 M (P.1, P.2 + Pi.single j t) r) 0 / (2 * Real.pi * I)
  | .inr p => deriv (fun t : ℂ => derivAbsDef_14 M (P.1 + t • matrixDef_632 p, P.2) r) 0 / (2 * Real.pi * I)

noncomputable def detDef_20 (M : ℕ) (f : PolynomialRingsStruct196 g → PolynomialRingsStruct48 g M) (P : MatrixStruct36 g) : ℂ :=
  (of fun s => derivAbsDef_20 M P (f s)).det

noncomputable def detDef_32 (M : ℕ) (f : Option (Fin g) → CoreArithmeticNs3768 g M) (P : MatrixStruct36 g) : ℂ :=
  (of fun s t : Option (Fin g) => derivAbsDef_20 M P (.inr (f s)) (.inl (t.elim (.inl true) .inr))).det

def IsAbsEqPred28 (M k m : ℕ) (F : MatrixStruct36 g → ℂ) : Prop :=
  PolynomialRingsNs454 {d : MatrixStruct36 g × ℂˣ × ℂˣ | Siegel d.1.1}
    (fun d r => (if r.isRight then d.2.2 else d.2.1 : ℂˣ) * derivAbsDef_14 M d.1 r) fun d => d.2.1 ^ k * d.2.2 ^ m * F d.1

def IsCardEqPred8 (g M : ℕ) : Prop :=
  (∀ f : PolynomialRingsStruct196 g → PolynomialRingsStruct48 g M, IsAbsEqPred28 M
    ((Finset.univ.filter fun i => ¬ (f i).isRight).card + 2 * (g + 2)) (Finset.univ.filter fun i => (f i).isRight).card
      (detDef_20 M f)) ∧
    (∀ f, IsAbsEqPred28 M 2 (g + 1) (detDef_32 (g := g) M f)) ∧
    ∀ f : Frame g M, PolynomialRingsNs454 {d : Matrix (Fin g) (Fin g) ℂ × ℂˣ | Siegel d.1}
      (fun d b => d.2 * matrixDef_668 M d.1 b) fun d => d.2 ^ abelianHeightsDef_282 g * matrixDetMatrixDef_8 M d.1 f

def IsPolynomialRingsExistsPred230 : Prop := ∀ g : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ M : ℕ, 0 < M → N ∣ M → IsCardEqPred8 g M

end CoreArithmeticNs2522
