import Proofs.Matrix.MatrixComplexDeriv14

namespace aux_sym_1701

open Matrix MvPolynomial AuxNs2092.K
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k]

abbrev aux_sym_9092 (n : Type) : Type := (n → ℚ) × (n → ℚ)

def aux_sym_4960 (a b : aux_sym_9092 n) : ℚ := a.1 ⬝ᵥ b.2 - a.2 ⬝ᵥ b.1

def AuxStruct291 (n : Type) : AddSubgroup (aux_sym_9092 n) :=
  (AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples 1).prod
    (AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples 1)

def aux_sym_9366 {m : ℕ} (b : aux_sym_6119 n m) : aux_sym_9092 n := (fun i => (b.1 i : ℚ) / m, fun i => (b.2 i : ℚ) / m)

def aux_sym_152 (a : aux_sym_9092 n) : V n := (fun i => a.1 i, fun i => a.2 i)

structure AuxNs5024 (r : ℕ) (e : ℚ → k) (θ : aux_sym_9092 n → k) : Prop where
  add : ∀ s t, e (s + t) = e s * e t
  one : e 1 = -1
  even : ∀ a, θ (-a) = θ a
  aux_sym_5201 : ∀ a, ∀ l ∈ AuxStruct291 n, θ (a + l) = e (l.1 ⬝ᵥ l.2 + aux_sym_4960 a l) * θ a
  aux_sym_9317 : ∃ c : aux_sym_6119 n r → ℚ, ∀ a : Fin (2 * r) → aux_sym_9092 n,
    r ^ Fintype.card n * ∏ i, θ (a i - (r : ℚ)⁻¹ • ∑ j, a j) =
      ∑ b, e (c b + aux_sym_4960 (aux_sym_9366 b) (∑ j, a j)) * ∏ i, θ (a i + aux_sym_9366 b)

def AuxNs2836 (r : ℕ) (θ : aux_sym_9092 n → k) : Prop := ∀ a, ∃ b, r • b ∈ AuxStruct291 n ∧ θ (a + b) ≠ 0

def aux_sym_10744 (m : ℕ) (e : ℚ → k) (θ : aux_sym_9092 n → k) (a : aux_sym_9092 n) (b : aux_sym_6119 n m) : k :=
  e (aux_sym_4960 (aux_sym_9366 b) (m • a)) * θ (m • a + aux_sym_9366 b)

end aux_sym_1701
