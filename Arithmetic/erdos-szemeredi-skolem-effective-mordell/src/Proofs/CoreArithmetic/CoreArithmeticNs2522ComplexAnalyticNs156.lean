import Proofs.PolynomialRings.CoreArithmeticNs2522MatrixMatrix12
import Proofs.TorusFourier.CoreArithmeticNs2522TorusFourierNs6

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix

variable {g c : ℕ}

structure ComplexAnalyticNs156 (Ω : Matrix (Fin g) (Fin g) ℂ) (e : V (Fin g) →ₗ[ℝ] V (Fin g)) : Prop where
  linear : ∃ N : Matrix (Fin g) (Fin g) ℂ, ∀ a, convex_measure_exists_lem_240 Ω (e a) = N *ᵥ convex_measure_exists_lem_240 Ω a
  adjoint : ∀ a b, sym (e a) b = sym a (e b)
  idempotent : ∀ a, e (e a) = e a

structure MatrixLinearNs2426 (Ω : Matrix (Fin g) (Fin g) ℂ) (Ω' : Matrix (Fin c) (Fin c) ℂ) (T : V (Fin c) →ₗ[ℝ] V (Fin g)) :
    Prop where
  absDef_314 : MatrixLinearNs1282 Ω'
  linear : ∃ A : Matrix (Fin g) (Fin c) ℂ, ∀ a, convex_measure_exists_lem_240 Ω (T a) = A *ᵥ convex_measure_exists_lem_240 Ω' a
  form : ∀ a b, sym (T a) (T b) = sym a b
  integral : ∀ a l, T a = polynomial_rings_ne_zero_of_matrix_abs_lem l → ∃ l', a = polynomial_rings_ne_zero_of_matrix_abs_lem l'

def coreArithmeticDef_724 (g : ℕ) : AddSubgroup (V (Fin g)) := (AddMonoidHom.mk' polynomial_rings_ne_zero_of_matrix_abs_lem PolynomialRingsNs1402.matrix_linear_lt_lem_124).range

def coreArithmeticDef_1518 (Λ : AddSubgroup (V (Fin g))) : AddSubgroup (V (Fin g)) where
  carrier := {b | TorusFourierNs6 Λ b}
  add_mem' := TorusFourierNs6.add
  zero_mem' _ _ := ⟨0, by simp [sym]⟩
  neg_mem' h l hl := (h l hl).elim fun n e => ⟨-n, by rw [PolynomialRingsNs1402.matrix_linear_eq_lem_13944, e, Int.cast_neg]⟩

def IsMatrixIffPred18 : Prop := ∀ (g N : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (H : AddSubgroup (V (Fin g)))
  (S : Set (V (Fin g) → ℂ)), MatrixLinearNs1282 Ω → Even N → N ≠ 0 → (∀ F ∈ S, AbelianHeightsNs520 N Ω 1 F) → (∀ x, x ∈ H ↔ ∀ F ∈ S, F x = 0) →
  ∃ e, ComplexAnalyticNs156 Ω e ∧ (∀ x, e x ∈ H) ∧
    ∀ x ∈ H, ∃ l, (wittSubspaceDef_174 g N ^ 2).factorial • (x - e x) = (N : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l

end CoreArithmeticNs2522
