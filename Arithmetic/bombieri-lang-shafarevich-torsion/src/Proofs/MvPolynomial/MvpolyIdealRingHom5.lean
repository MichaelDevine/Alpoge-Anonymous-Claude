import Mathlib
import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHom5

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10583
open MvPolynomial AuxNs

noncomputable section

def auxDef_9392 (a b : ℕ) : Set ℕ := {n | ∃ j : ℕ, n = a + b * j}

def mvpolyIdealRingHomDef_26 {ι : Type} (p : ℕ → ι → aux_sym_7787) (s : Set ℕ) : Ideal (MvPolynomial ι aux_sym_7787) :=
  ⨅ n ∈ s, ⨅ c : aux_sym_7787, RingHom.ker (eval (c • p n))

def auxDef_2595 {ι : Type} (p : ℕ → ι → aux_sym_7787) (a b : ℕ) : Prop :=
  0 < b ∧ ∀ a' b' : ℕ, 0 < b' → mvpolyIdealRingHomDef_26 p (auxDef_9392 (a + b * a') (b * b')) = mvpolyIdealRingHomDef_26 p (auxDef_9392 a b)

def evalDef_2 {N d : ℕ} (f : AuxNs1847 N d) (v : Fin (N + 1) → aux_sym_7787) : Fin (N + 1) → aux_sym_7787 := fun i => eval v (f.F i)

structure MvpolyIdealEvalStruct {N : ℕ} (𝔭 : Ideal (MvPolynomial (Fin (N + 1)) aux_sym_7787))
    (g : (Fin (N + 1) → aux_sym_7787) → Fin (N + 1) → aux_sym_7787) where
  S : aux_sym_10109 aux_sym_7787
  pr : (S.ι → aux_sym_7787) → Fin (N + 1) → aux_sym_7787
  lift : ∀ v : Fin (N + 1) → aux_sym_7787, (∀ A ∈ 𝔭, eval v A = 0) → ∃ z, S.aux_sym_7508 z ∧ ∃ c : aux_sym_7787, c ≠ 0 ∧ pr z = c • v
  comm : ∀ z, S.aux_sym_7508 z → ∃ c : aux_sym_7787, c ≠ 0 ∧ pr (S.aux_sym_387 z) = c • g (pr z)
  pull : ∀ (m : ℕ) (A : MvPolynomial (Fin (N + 1)) aux_sym_7787), A.IsHomogeneous m → A ∉ 𝔭 → ∃ (m' : ℕ) (P : S.R),
    P.IsHomogeneous m' ∧ P ∉ S.I ∧ ∀ z, S.aux_sym_7508 z → eval (pr z) A = 0 → eval z P = 0
  push : ∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → P ∉ S.I → ∃ (m' : ℕ) (A : MvPolynomial (Fin (N + 1)) aux_sym_7787),
    A.IsHomogeneous m' ∧ A ∉ 𝔭 ∧ ∀ z, S.aux_sym_7508 z → eval z P = 0 → eval (pr z) A = 0

end
end aux_sym_10583
