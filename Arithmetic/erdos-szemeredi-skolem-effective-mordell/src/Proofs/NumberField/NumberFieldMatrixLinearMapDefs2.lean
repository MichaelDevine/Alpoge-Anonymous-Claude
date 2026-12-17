import Proofs.Matrix.MatrixLinearMap
import Proofs.NumberField.NumberFieldMatrixComplex2

namespace aux_sym_9917

open AuxNs1944 aux_sym_2950 aux_sym_1701 AuxNs2092.K Matrix
open AuxNs372 NumberField Height

structure Lw {n : Type} [Fintype n] [DecidableEq n] {M : AuxStruct297} (E : ℚ → aux_sym_4014) (θ : aux_sym_9092 n → aux_sym_4014)
    (Φ : AuxNs181 M →* AddMonoid.End (aux_sym_9092 n ⧸ aux_sym_1701.AuxStruct291 n)) : Prop where
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, aux_decl_536 E θ g.1 N U ∧ ∀ a : aux_sym_9092 n, N • a ∈ aux_sym_1701.AuxStruct291 n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset aux_sym_4014, ∀ g : AuxNs181 M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y

structure AuxNs199 {n n' ι : Type} [Fintype n] [Fintype n'] [Fintype ι] (Ω : Matrix n n ℂ)
    (Ω' : Matrix n' n' ℂ) (φ : ι → aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 n') (N : ℕ) : Prop where
  lin : ∀ i, matrixComplexDef_58 Ω Ω' (φ i)
  sum : ∀ a b, ∑ i, aux_sym_4960 (φ i a) (φ i b) = aux_sym_4960 a b
  ne : N ≠ 0
  den : ∀ i, ∀ a ∈ aux_sym_1701.AuxStruct291 n, N • φ i a ∈ aux_sym_1701.AuxStruct291 n'

variable {k M : AuxStruct297} {e : aux_sym_4014 →+* ℂ} {E : ℚ → aux_sym_4014}
end aux_sym_9917
