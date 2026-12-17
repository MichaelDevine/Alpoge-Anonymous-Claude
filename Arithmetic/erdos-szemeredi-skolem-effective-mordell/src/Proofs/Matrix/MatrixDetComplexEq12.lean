import Proofs.MvPolynomial.MvpolyPolyMatrix16
import Proofs.Matrix.MatrixDetComplex2
import Proofs.Matrix.MatrixComplexNorm5

namespace AuxNs4304

open AuxNs2092.K Matrix Complex aux_sym_5167.aux_sym_6953

variable {g M : ℕ}

def aux_sym_5662 (e : Bool) (x : Fin g → ℂ) : auxDef_6132 g → ℂ
  | .inl (.inl e') => if e' = e then 1 else 0
  | .inl (.inr j) => if e then x j else 0
  | .inr p => x p.1.1 * x p.1.2

noncomputable def matrixComplexSumDef_10 (e : Bool) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (b : V (Fin g))
    (t : auxDef_6132 g) : ℂ :=
  ∑' l, aux_sym_5662 e (aux_sym_4232 b l) t * (ex (2 * (aux_sym_4232 b l ⬝ᵥ z)) * term Ω b l)

def AuxNs6727 (c : ℂ) (B : Matrix (auxDef_6132 g) (auxDef_6132 g) ℂ) : Prop :=
  ∃ X A Y Z, B = fromBlocks (fromBlocks 1 X 0 A) Y 0 Z ∧ A.det ^ 4 = c ^ 8 ∧ Z.det ^ 4 = c ^ (8 * (g + 1))

@[ext] structure AuxNs3304 (g M : ℕ) where
  left : aux_sym_6119 (Fin g) M → aux_sym_6119 (Fin g) M
  right : aux_sym_6119 (Fin g) M → aux_sym_6119 (Fin g) M
  phase : auxDef_1138 g M → ℂ
  fld_289 : Function.Surjective left
  fld_493 : Function.Surjective right
  aux_sym_757 : ∀ r, phase r ^ (4 * M ^ 2) = 1
  aux_sym_6206 : ∀ χ, AuxNs1392 χ → AuxNs1392 (left ∘ χ)

namespace AuxNs3304

variable (s : AuxNs3304 g M)

noncomputable def aux_sym_6674 (P : matrixComplexDef_67 g) (r : auxDef_1138 g M) : auxDef_6132 g → ℂ :=
  s.phase r • complexDerivDef_40 M P (r.map s.left s.right)

def AuxNs5854 (c d : ℂ) (P Q : matrixComplexDef_67 g) : Prop := ∃ B, AuxNs6727 c B ∧
  ∀ r, complexDerivDef_40 M P r = (if r.isRight then d else c) • s.aux_sym_6674 Q r ᵥ* B

def aux_sym_9908 (P Q : matrixComplexDef_67 g) : Prop := ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧ s.AuxNs5854 c d P Q

def AuxNs90 : Prop :=
  (∀ P, aux_sym_4990 P.1 → ∃ Q, aux_sym_4990 Q.1 ∧ s.aux_sym_9908 P Q) ∧ ∀ Q, aux_sym_4990 Q.1 → ∃ P, aux_sym_4990 P.1 ∧ s.aux_sym_9908 P Q

end AuxNs3304

noncomputable def sumDef_36 (P : matrixComplexDef_67 g) (x : Fin g → ℝ) : ℝ := matrixComplexDef_105 P.1 x + 2 * ∑ i, x i * (P.2 i).im

structure AuxNs5380 (M : ℕ) (P : matrixComplexDef_67 g) : Prop where
  reduced : AuxNs143 P.1
  fld_385 : ∀ i, |(P.2 i).re| ≤ 1
  nonneg : ∀ l : Fin g → ℤ, 0 ≤ sumDef_36 P fun i => l i / M

structure AuxNs4463 (M R : ℕ) (P : matrixComplexDef_67 g) : Prop where
  fld_801 : AuxNs734 (1 / R) P.1
  le : ∀ l : Fin g → ℤ, (∑ i, ((l i : ℝ) / M) ^ 2) / R - R ≤ sumDef_36 P fun i => l i / M

noncomputable def complexDef_338 (M : ℕ) (ξ : Sym2 (Fin g) ⊕ Fin g → ℂ) : matrixComplexDef_67 g :=
  (aux_decl_145 M (ξ ∘ .inl) + diagonal fun i => M ^ 2 * ξ (.inr i), fun i => M ^ 2 * ξ (.inr i))

noncomputable def finsuppDef_9 (g M : ℕ) : Sym2 (Fin g) ⊕ Fin g →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim 0 fun _ => M ^ 2)

end AuxNs4304
