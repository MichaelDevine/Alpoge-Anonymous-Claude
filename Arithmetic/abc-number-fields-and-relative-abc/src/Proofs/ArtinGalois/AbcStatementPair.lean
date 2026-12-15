import Proofs.AbelianHeights.AbcStatementNaturalRadicalPart3

section

namespace AbcStatement

open NumberField Height IsDedekindDomain Real Module MvPolynomial

structure Pair : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  M : ℕ
  x : Fin (M + 1) → K
  x_zero : x 0 = 1
  x_ne : ∀ b, x b ≠ 0
  adjoin_x : IntermediateField.adjoin ℚ (Set.range x) = ⊤
  n : ℕ
  deriv_sum_eq_of_coeff_lem : Basis (Fin n) K (Derivation ℚ K K)
  r : ℕ
  g : Fin r → MvPolynomial (Fin (M + 1)) ℤ
  deg : Fin r → ℕ
  homogeneous : ∀ j, (g j).IsHomogeneous (deg j)
  proper : ∃ j, aeval x (g j) ≠ 0

attribute [instance] Pair.field Pair.charZero

namespace Pair
variable (P : Pair)

def artin_galois_eq_lem_7100 (b : Fin (P.M + 1)) : Subalgebra ℚ P.K :=
  Algebra.adjoin ℚ (Set.range fun i => P.x i / P.x b)

noncomputable def matrixDetDef_90 (u : Fin P.n → P.K) : P.K :=
  (Matrix.of fun i j => P.deriv_sum_eq_of_coeff_lem j (u i) / u i).det

end Pair

end AbcStatement
