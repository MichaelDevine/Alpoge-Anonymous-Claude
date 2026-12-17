import Proofs.NumberField.NumberFieldMvpolyMatrix7
import Proofs.Matrix.MatrixComplexComap

namespace AuxNs4304

open AuxNs2092.K Matrix

variable {g c : ℕ}

structure AuxNs5517 (Ω : Matrix (Fin g) (Fin g) ℂ) (e : V (Fin g) →ₗ[ℝ] V (Fin g)) : Prop where
  linear : ∃ N : Matrix (Fin g) (Fin g) ℂ, ∀ a, aux_sym_5201 Ω (e a) = N *ᵥ aux_sym_5201 Ω a
  adjoint : ∀ a b, sym (e a) b = sym a (e b)
  idempotent : ∀ a, e (e a) = e a

structure AuxNs5788 (Ω : Matrix (Fin g) (Fin g) ℂ) (Ω' : Matrix (Fin c) (Fin c) ℂ) (T : V (Fin c) →ₗ[ℝ] V (Fin g)) :
    Prop where
  aux_sym_5808 : aux_sym_4990 Ω'
  linear : ∃ A : Matrix (Fin g) (Fin c) ℂ, ∀ a, aux_sym_5201 Ω (T a) = A *ᵥ aux_sym_5201 Ω' a
  form : ∀ a b, sym (T a) (T b) = sym a b
  integral : ∀ a l, T a = aux_sym_5846 l → ∃ l', a = aux_sym_5846 l'

def auxDef_3356 (g : ℕ) : AddSubgroup (V (Fin g)) := (AddMonoidHom.mk' aux_sym_5846 aux_sym_6445.aux_lem_8507).range

def auxDef_7210 (Λ : AddSubgroup (V (Fin g))) : AddSubgroup (V (Fin g)) where
  carrier := {b | AuxNs1177 Λ b}
  add_mem' := AuxNs1177.add
  zero_mem' _ _ := ⟨0, by simp [sym]⟩
  neg_mem' h l hl := (h l hl).elim fun n e => ⟨-n, by rw [aux_sym_6445.aux_eq_lem_16444, e, Int.cast_neg]⟩

def matrixComplexDef_189 : Prop := ∀ (g N : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (H : AddSubgroup (V (Fin g)))
  (S : Set (V (Fin g) → ℂ)), aux_sym_4990 Ω → Even N → N ≠ 0 → (∀ F ∈ S, AuxNs6166 N Ω 1 F) → (∀ x, x ∈ H ↔ ∀ F ∈ S, F x = 0) →
  ∃ e, AuxNs5517 Ω e ∧ (∀ x, e x ∈ H) ∧
    ∀ x ∈ H, ∃ l, (auxDef_1742 g N ^ 2).factorial • (x - e x) = (N : ℝ) • aux_sym_5846 l

end AuxNs4304
