import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.ArtinGalois.ArtinGaloisNs1524ComputableEq
import Proofs.MatrixLinear.HCoreArithmeticNs158

namespace PolynomialRingsNs922.H

open NumberField ArtinGaloisNs790 SchemesCurvesNs36 Matrix Complex

def CoreArithmeticNs782 (Φ : ℕ → ℕ) : Prop := Computable Φ ∧ Monotone Φ

variable {f g : ℕ → ℕ}

theorem CoreArithmeticNs158.sum_iff_lem (h : CoreArithmeticNs158 f) : CoreArithmeticNs782 f := ⟨h.1, h.2.1⟩

theorem core_arithmetic_eq_lem_5074 (k : ℕ) : CoreArithmeticNs782 fun _ => k := ⟨.const _, monotone_const⟩

theorem core_arithmetic_eq_lem_20134 : CoreArithmeticNs782 fun n => n := ⟨.id, monotone_id⟩

theorem CoreArithmeticNs782.add (h : CoreArithmeticNs782 f) (k : CoreArithmeticNs782 g) : CoreArithmeticNs782 fun n => f n + g n := ⟨ArtinGaloisNs1524.mvpoly_poly_deriv_exists_lem_52 h.1 k.1, h.2.add k.2⟩

theorem CoreArithmeticNs782.mul (h : CoreArithmeticNs782 f) (k : CoreArithmeticNs782 g) : CoreArithmeticNs782 fun n => f n * g n :=
  ⟨ArtinGaloisNs1524.matrix_det_eq_zero_lem_2 h.1 k.1, fun _ _ e => Nat.mul_le_mul (h.2 e) (k.2 e)⟩

theorem CoreArithmeticNs782.pow (h : CoreArithmeticNs782 f) (k : CoreArithmeticNs782 g) : CoreArithmeticNs782 fun n => (f n + 1) ^ g n :=
  ⟨ArtinGaloisNs1524.computable_eq_lem (ArtinGaloisNs1524.mvpoly_poly_deriv_exists_lem_52 h.1 (.const 1)) k.1, fun _ _ e =>
    (Nat.pow_le_pow_left (Nat.succ_le_succ (h.2 e)) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (k.2 e))⟩

theorem CoreArithmeticNs782.comp (h : CoreArithmeticNs782 f) (k : CoreArithmeticNs782 g) : CoreArithmeticNs782 fun n => f (g n) := ⟨h.1.comp k.1, h.2.comp k.2⟩

theorem CoreArithmeticNs158.at (h : CoreArithmeticNs158 f) (k : CoreArithmeticNs782 g) : CoreArithmeticNs782 fun n => f (g n) := h.sum_iff_lem.comp k

theorem CoreArithmeticNs782.IsCoreArithmeticLtPred24 (h : CoreArithmeticNs782 f) (k : ∀ n, n < f n) : CoreArithmeticNs158 f := ⟨h.1, h.2, k⟩

theorem CoreArithmeticNs782.core_arithmetic_eq_lem_4388 (h : CoreArithmeticNs782 f) : CoreArithmeticNs158 fun n => f n + n + 1 :=
  ((h.add core_arithmetic_eq_lem_20134).add (core_arithmetic_eq_lem_5074 1)).IsCoreArithmeticLtPred24 fun n => by omega

variable {L : AlgClosureLoc10} [NumberField L] {m n : ℕ}
end PolynomialRingsNs922.H
