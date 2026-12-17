import Proofs.Matrix.MatrixLinearMap

namespace aux_sym_9917

open AuxNs1944 aux_sym_2950 aux_sym_1701 AuxNs2092.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

def aux_sym_4509 (Ω : Matrix n n ℂ) (L : AddSubgroup (aux_sym_9092 n)) (F : V n → ℂ) : Prop :=
  aux_sym_8435 Ω 1 F ∧ ∀ b ∈ L, ∃ ε : ℂ, ε ^ 2 = 1 ∧ aux_sym_79 1 (aux_sym_152 b) F = ε • F

structure aux_sym_3574 {M : AuxStruct297} (E : ℚ → aux_sym_4014) (θ : aux_sym_9092 n → aux_sym_4014) (Φ : AuxNs181 M →* AddMonoid.End (aux_sym_9092 n ⧸ AuxStruct291 n)) :
    Prop where
  aux_sym_2332 : ∀ r, 2 ≤ r → AuxNs5024 r E θ
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, aux_decl_536 E θ g.1 N U ∧ ∀ a : aux_sym_9092 n, N • a ∈ AuxStruct291 n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset aux_sym_4014, ∀ g : AuxNs181 M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y
  aux_sym_4978 : ∃ m, ∀ g : AuxNs181 M, ringHomPrimeDef_5 m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y
  aux_sym_822 : ∀ e : aux_sym_4014 →+* ℂ, ∃ Ω F, aux_sym_4990 Ω ∧ aux_sym_4509 Ω (AuxStruct291 n) F ∧ ∀ N : ℕ, N ≠ 0 → ∃ U : aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 n,
    (∀ l ∈ AuxStruct291 n, U l ∈ AuxStruct291 n) ∧ ∀ a, N • a ∈ AuxStruct291 n → e (θ a) = F (aux_sym_152 (U a)) ∧
      ∀ b, N • b ∈ AuxStruct291 n → e (E (aux_sym_4960 a b)) = ex (aux_sym_4960 (U a) (U b))

structure aux_sym_6412 (e : aux_sym_4014 →+* ℂ) (Ω : Matrix n n ℂ) (c : ℂ) (E : ℚ → aux_sym_4014) (θ : aux_sym_9092 n → aux_sym_4014) : Prop where
  sg : aux_sym_4990 Ω
  ex : ∀ t, e (E t) = ex t
  aux_sym_5344 : ∀ a, aux_sym_4578 Ω (aux_sym_152 a) = c * e (θ a)

end aux_sym_9917
