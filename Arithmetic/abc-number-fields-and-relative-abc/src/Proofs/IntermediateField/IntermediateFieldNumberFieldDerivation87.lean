import Proofs.NumberField.NumberFieldFinrankIdeal24

section

namespace aux_sym_4157

open NumberField Height IsDedekindDomain Real Module MvPolynomial

structure Pair : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  M : ℕ
  x : Fin (M + 1) → K
  x_zero : x 0 = 1
  x_ne : ∀ b, x b ≠ 0
  intermediate_field_fld_3 : IntermediateField.adjoin ℚ (Set.range x) = ⊤
  n : ℕ
  aux_sym_1508 : Basis (Fin n) K (Derivation ℚ K K)
  r : ℕ
  g : Fin r → MvPolynomial (Fin (M + 1)) ℤ
  deg : Fin r → ℕ
  homogeneous : ∀ j, (g j).IsHomogeneous (deg j)
  proper : ∃ j, aeval x (g j) ≠ 0

attribute [instance] Pair.field Pair.charZero

namespace Pair
variable (P : Pair)

def aux_sym_7565 (b : Fin (P.M + 1)) : Subalgebra ℚ P.K :=
  Algebra.adjoin ℚ (Set.range fun i => P.x i / P.x b)

noncomputable def aux_sym_10671 (u : Fin P.n → P.K) : P.K :=
  (Matrix.of fun i j => P.aux_sym_1508 j (u i) / u i).det

end Pair

end aux_sym_4157
