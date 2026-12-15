import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRingsNs454
import Proofs.CoreArithmetic.CoreArithmeticNs2522Matrix804
import Proofs.MatrixLinear.CoreArithmeticNs2522IdealCardAbs

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex Arithmetic2.AbelianHeights

variable {g M : ℕ}

def matrixAbsDef_4 (e : Bool) (x : Fin g → ℂ) : PolynomialRingsStruct196 g → ℂ
  | .inl (.inl e') => if e' = e then 1 else 0
  | .inl (.inr j) => if e then x j else 0
  | .inr p => x p.1.1 * x p.1.2

noncomputable def matrixDef_430 (e : Bool) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (b : V (Fin g))
    (t : PolynomialRingsStruct196 g) : ℂ :=
  ∑' l, matrixAbsDef_4 e (IsIdealCardAbsExistsPred b l) t * (ex (2 * (IsIdealCardAbsExistsPred b l ⬝ᵥ z)) * term Ω b l)

def CoreArithmeticNs3920 (c : ℂ) (B : Matrix (PolynomialRingsStruct196 g) (PolynomialRingsStruct196 g) ℂ) : Prop :=
  ∃ X A Y Z, B = fromBlocks (fromBlocks 1 X 0 A) Y 0 Z ∧ A.det ^ 4 = c ^ 8 ∧ Z.det ^ 4 = c ^ (8 * (g + 1))

@[ext] structure CoreArithmeticNs1942 (g M : ℕ) where
  left : MatrixLinearNs1568 (Fin g) M → MatrixLinearNs1568 (Fin g) M
  right : MatrixLinearNs1568 (Fin g) M → MatrixLinearNs1568 (Fin g) M
  phase : PolynomialRingsStruct48 g M → ℂ
  surj_fld : Function.Surjective left
  surj_fld_2 : Function.Surjective right
  combinatorics_graph_eq_lem_258 : ∀ r, phase r ^ (4 * M ^ 2) = 1
  IsAbsExistsPred210 : ∀ χ, PolynomialRingsNs452 χ → PolynomialRingsNs452 (left ∘ χ)

namespace CoreArithmeticNs1942

variable (s : CoreArithmeticNs1942 g M)

noncomputable def polynomial_rings_eq_lem_4394 (P : MatrixStruct36 g) (r : PolynomialRingsStruct48 g M) : PolynomialRingsStruct196 g → ℂ :=
  s.phase r • derivAbsDef_20 M P (r.map s.left s.right)

def CoreArithmeticNs3430 (c d : ℂ) (P Q : MatrixStruct36 g) : Prop := ∃ B, CoreArithmeticNs3920 c B ∧
  ∀ r, derivAbsDef_20 M P r = (if r.isRight then d else c) • s.polynomial_rings_eq_lem_4394 Q r ᵥ* B

def CoreArithmeticNs3616 (P Q : MatrixStruct36 g) : Prop := ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧ s.CoreArithmeticNs3430 c d P Q

def CoreArithmeticNs44 : Prop :=
  (∀ P, MatrixLinearNs1282 P.1 → ∃ Q, MatrixLinearNs1282 Q.1 ∧ s.CoreArithmeticNs3616 P Q) ∧ ∀ Q, MatrixLinearNs1282 Q.1 → ∃ P, MatrixLinearNs1282 P.1 ∧ s.CoreArithmeticNs3616 P Q

end CoreArithmeticNs1942

noncomputable def sumDef_88 (P : MatrixStruct36 g) (x : Fin g → ℝ) : ℝ := matrixMatrixDef_162 P.1 x + 2 * ∑ i, x i * (P.2 i).im

structure CoreArithmeticNs3140 (M : ℕ) (P : MatrixStruct36 g) : Prop where
  reduced : CombinatoricsGraphNs10 P.1
  abs_le_fld_4 : ∀ i, |(P.2 i).re| ≤ 1
  nonneg : ∀ l : Fin g → ℤ, 0 ≤ sumDef_88 P fun i => l i / M

structure MatrixLinearNs1794 (M R : ℕ) (P : MatrixStruct36 g) : Prop where
  val_fld_1818 : MatrixLinearNs242 (1 / R) P.1
  le : ∀ l : Fin g → ℤ, (∑ i, ((l i : ℝ) / M) ^ 2) / R - R ≤ sumDef_88 P fun i => l i / M

noncomputable def coreArithmeticDef_1602 (M : ℕ) (ξ : Sym2 (Fin g) ⊕ Fin g → ℂ) : MatrixStruct36 g :=
  (matrixSumDef M (ξ ∘ .inl) + diagonal fun i => M ^ 2 * ξ (.inr i), fun i => M ^ 2 * ξ (.inr i))

noncomputable def coreArithmeticDef_618 (g M : ℕ) : Sym2 (Fin g) ⊕ Fin g →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim 0 fun _ => M ^ 2)

end CoreArithmeticNs2522
