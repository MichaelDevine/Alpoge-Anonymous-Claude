import Proofs.General.AuxModule57
import Proofs.MvPolynomial.MvpolyMatrix
import Proofs.Matrix.MatrixRingHomPrimeDefs
import Proofs.Matrix.MatrixRingHomAlgHom6
import Proofs.Norm.RingHomPrimeNorm2
import Proofs.NumberField.NumberFieldValuationPadicEq
import Proofs.MvPolynomial.MvpolyRingHomComplexMem
import Proofs.Polynomial.PolyMatrixRingHom4
import Proofs.MvPolynomial.MvpolyMatrixRingHom7
import Proofs.NumberField.NumberFieldMod12
import Proofs.MvPolynomial.MvpolyMatrixSubmodule2
import Proofs.Matrix.MatrixLinearMapRingHom
import Proofs.Matrix.MatrixComplexFinset7
import Proofs.Scheme.SchemeMvpolyPolyLe

namespace aux_sym_9917.aux_sym_4312

open AuxNs1944 aux_sym_2950 aux_sym_1701 AuxNs2092.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n]
variable {M : AuxStruct297} [NumberField M] {E : ℚ → aux_sym_4014} {θ : aux_sym_9092 n → aux_sym_4014} {Φ : AuxNs181 M →* AddMonoid.End (aux_sym_9092 n ⧸ AuxStruct291 n)}
  {e₀ : aux_sym_4014 →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}

theorem aux_ne_zero_lem_1131 (m : aux_sym_6412 e₀ Ω c E θ) : c ≠ 0 := by
  obtain ⟨j, hj⟩ := aux_ne_zero_lem_862 m.sg le_rfl
  obtain ⟨b, -, hb⟩ := hj 0
  rw [zero_add, m.aux_sym_5344] at hb
  exact left_ne_zero_of_mul hb

theorem card_sum_lem_20 (m : aux_sym_6412 e₀ Ω c E θ) (a : Fin 4 → aux_sym_9092 n) :
    2 ^ Fintype.card n * ∏ i, θ (a i - (2 : ℚ)⁻¹ • ∑ j, a j) =
      ∑ b : aux_sym_6119 n 2, E (aux_sym_4960 (aux_sym_9366 b) (∑ j, a j)) * ∏ i, θ (a i + aux_sym_9366 b) := by
  have : _ * ∏ i : Fin 4, _ = ∑ b, _ * ∏ i : Fin 4, _ := card_sum_of_matrix_lem_4 m.sg two_ne_zero a
  simp only [m.aux_sym_5344, ← m.ex, Pi.zero_apply, zero_add, Finset.prod_mul_distrib, Finset.prod_const,
    mul_left_comm _ (c ^ _), ← Finset.mul_sum] at this
  refine e₀.injective ?_
  simpa only [map_mul, map_pow, map_ofNat, map_prod, map_sum, Nat.cast_ofNat] using
    mul_left_cancel₀ (pow_ne_zero _ (aux_ne_zero_lem_1131 m)) this

end aux_sym_9917.aux_sym_4312
