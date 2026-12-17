import Proofs.Matrix.MatrixDetIdeal13
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixDetIdealLe6
import Proofs.Matrix.MatrixPrime2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_6424
open Matrix
open aux_sym_7836 (AuxNs4060)
variable {n l p N M : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ : aux_sym_5566.AuxStruct24 l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k c G G' Γ Γ' : aux_sym_5046 n A} {Z : aux_sym_3583 n A} {φ : A →+* A}
theorem of_ideal_prime_lem_7 {Q : ∀ (_ : ℕ) {n l : ℕ}, AuxNs4060 n l → (Fin l → ℤ) → aux_sym_5566.AuxStruct24 l → ℕ → Prop}
    (h : ∀ p n l (H : AuxNs4060 n l) μ Λ c, p.Prime → 3 < p →
      (∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → AuxStruct77 H μ A) → Q p H μ Λ c) : AuxNs3454 (h_step_10426 := (Nat.mul 30 (aux_sym_4729.Y.aux_sym_326 2))) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) Q :=
  fun n l H s => (aux_lem_2426 s).aux_lem_508 fun c a => ⟨a.1, fun Λ p μ hp b w => h p n l H μ Λ c hp (a.2 p μ hp b w).1 (a.2 p μ hp b w).2⟩
end aux_sym_6671.aux_sym_4504.aux_sym_6424
