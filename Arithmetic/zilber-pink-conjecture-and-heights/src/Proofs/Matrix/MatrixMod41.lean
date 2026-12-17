import Proofs.MvPolynomial.MvpolyPolyMatrixDefs2
import Proofs.Matrix.MatrixDetTraceEq3

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_2902
open Matrix Module aux_sym_6671.L

theorem aux_sym_2616 : aux_sym_10335 := fun A _ B ρ s p i h => by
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
      have aux_sym_7858 := congrArg (fun t => B t y) e
      have aux_sym_755 := i x x
      have aux_sym_6595 := p y z
      have aux_sym_8197 := s x (ρ x)
      simp only [map_sub, map_add, map_nsmul, AddMonoidHom.sub_apply, AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply,
        nsmul_eq_mul, Nat.cast_ofNat, Nat.cast_succ] at e1 e2 aux_sym_7858 a
      have h_step_33036 := i x y
      rw [ih y (by omega)] at h_step_33036
      omega
  exact fun x => k ((B x x).toNat + 1) x (by have := nn x; omega)

end aux_sym_6671.aux_sym_2902
