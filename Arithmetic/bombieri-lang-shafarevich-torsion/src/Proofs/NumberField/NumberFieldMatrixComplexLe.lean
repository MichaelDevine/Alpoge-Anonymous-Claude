import Proofs.General.AuxModule57
import Proofs.MvPolynomial.MvpolyMatrix
import Proofs.Matrix.MatrixRingHomPrimeDefs
import Proofs.NumberField.NumberFieldMvpolyMatrix41

namespace aux_sym_4191.H

open NumberField AuxNs1944 AuxNs372 Matrix Complex
open AuxNs2092.K (V aux_sym_6119 aux_sym_4990 aux_sym_4578 aux_sym_79 aux_sym_283 aux_sym_5846 sym aux_sym_5201 aux_sym_317 ex aux_sym_8435)

theorem le_of_computable_lem {Φ : ℕ → ℕ} (h : Computable Φ) : ∃ Ψ, AuxNs307 Ψ ∧ ∀ m n, m ≤ n → Φ m ≤ Ψ n := by
  let Ψ (n : ℕ) : ℕ := Nat.rec (Φ 0 + 1) (fun n x => x + Φ (n + 1) + 1) n
  have s (n) : Ψ (n + 1) = Ψ n + Φ (n + 1) + 1 := rfl
  have m : Monotone Ψ := monotone_nat_of_le_succ fun n => by rw [s]; omega
  refine ⟨Ψ, ⟨Computable.nat_rec .id (.const _) (h := fun _ x => x.2 + Φ (x.1 + 1) + 1)
    (show Computable fun y : ℕ × ℕ × ℕ => y.2.2 + Φ (y.2.1 + 1) + 1 by fun_prop), m, fun n => ?_⟩,
    fun a n e => le_trans ?_ (m e)⟩
  · induction n with
    | zero => exact Nat.succ_pos _
    | succ n ih => rw [s]; omega
  · cases a
    · exact Nat.le_succ _
    · rw [s]; omega

end aux_sym_4191.H
