import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinearNs1490
import Proofs.MatrixLinear.LMvpolyPolyCoeff

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MatrixLinearNs806
open Matrix Module PureShimura.L

theorem linear_recurrence_eq_lem_228 : PolynomialRingsNs2176 := fun A _ B ρ s p i h => by
  have nn : ∀ x, 0 ≤ B x x := fun x => by
    by_cases e : x = 0
    · simp [e]
    · exact (p x e).le
  have k : ∀ (n : ℕ) x, B x x < n → ρ x = x := fun n => by
    induction n with
    | zero => exact fun x a => absurd (nn x) (by simpa using a)
    | succ n ih =>
      intro x a
      obtain ⟨y, e⟩ := h x
      by_cases z : y = 0
      · rwa [z, smul_zero, sub_eq_zero] at e
      have e1 := congrArg (fun t => B t t) e
      have e2 := nn (ρ x + x)
      have matrix_linear_eq_lem_9940 := congrArg (fun t => B t y) e
      have matrix_linear_eq_lem_662 := i x x
      have matrix_linear_eq_lem_8308 := p y z
      have core_arithmetic_eq_lem_18972 := s x (ρ x)
      simp only [map_sub, map_add, map_nsmul, AddMonoidHom.sub_apply, AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply,
        nsmul_eq_mul, Nat.cast_ofNat, Nat.cast_succ] at e1 e2 matrix_linear_eq_lem_9940 a
      have h_eq_hyp_5750 := i x y
      rw [ih y (by omega)] at h_eq_hyp_5750
      omega
  exact fun x => k ((B x x).toNat + 1) x (by have := nn x; omega)

end PureShimura.MatrixLinearNs806
