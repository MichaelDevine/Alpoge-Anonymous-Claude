import Proofs.NumberField.NumberFieldPlaceMvpoly69
import Proofs.MvPolynomial.MvpolyPolyMatrix48

namespace aux_sym_5167.aux_sym_7962

def nestedBound_2 (n : ℕ) : ℕ → ℕ := V.aux_sym_7037.aux_sym_1727^[n] fun b => ack (4 * b + 21) (b + 5)

def PointHeightDiagonal2 : Prop := Computable (nestedBound_2 22) ∧
  ∀ s g : ℕ, 0 < g → g ≤ s → PointHeightAt2 g s (1 / (s + 1)) (nestedBound_2 22 s)

def computableDef_87 : Prop := Computable (nestedBound_2 23) ∧
  ∀ s δ : ℕ, 3 ≤ δ → δ ≤ s → numberFieldMvpolyFinrankDef_46 δ s (1 / (s + 1)) (nestedBound_2 23 s)

end aux_sym_5167.aux_sym_7962
