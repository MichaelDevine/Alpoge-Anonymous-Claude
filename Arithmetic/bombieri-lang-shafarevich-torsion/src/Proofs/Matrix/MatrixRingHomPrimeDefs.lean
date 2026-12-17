import Proofs.General.AuxModule57
import Proofs.MvPolynomial.MvpolyMatrix
import Proofs.Matrix.MatrixMod15
import Proofs.MvPolynomial.MvpolyMatrixCard
import Proofs.Computability.PrimeComputableFinset
import Proofs.Scheme.SchemeNumberFieldRingHom2

set_option linter.unusedSectionVars false
open Module Matrix AuxNs2092.K aux_sym_1701 AuxNs1944
noncomputable section
namespace aux_sym_4240.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ}

structure aux_sym_4644 (E : ℚ → k) (θ : aux_sym_9092 n → k) : Prop where
  aux_sym_2332 : AuxNs5024 2 E θ
  aux_sym_9317 : ∀ a : Fin 4 → aux_sym_9092 n, 2 ^ Fintype.card n * ∏ i, θ (a i - (2 : ℚ)⁻¹ • ∑ j, a j) =
    ∑ b : aux_sym_6119 n 2, E (aux_sym_4960 (aux_sym_9366 b) (∑ j, a j)) * ∏ i, θ (a i + aux_sym_9366 b)

def aux_sym_2073 (a : aux_sym_9092 n) : Prop := ∃ j : ℕ, 2 ^ j • a ∈ AuxStruct291 n

def aux_sym_5458 (θ : aux_sym_9092 n → k) : Prop := ∀ a, aux_sym_2073 a → ∃ b, 2 • b ∈ AuxStruct291 n ∧ θ (a + b) ≠ 0

def aux_sym_7730 (E : ℚ → k) (θ θ' : aux_sym_9092 n → k) (a a' : aux_sym_9092 n) : Prop :=
  ∃ c : k, c ≠ 0 ∧ aux_sym_10744 4 E θ a = c • aux_sym_10744 4 E θ' a'

def aux_sym_3755 (P : aux_sym_6119 n r → Prop) : Prop := ∀ b : aux_sym_6119 n r, ∃ b', 4 • (aux_sym_9366 b' - aux_sym_9366 b) ∈ AuxStruct291 n ∧ P b'

def AuxNs796 {R : Type} [CommRing R] (e : R →+* ℂ) (y : aux_sym_6119 n r → R) : Prop :=
  ∃ (c : ℂ) (Ω : Matrix n n ℂ), c ≠ 0 ∧ aux_sym_4990 Ω ∧ ∀ b, aux_sym_4578 Ω (aux_sym_152 (aux_sym_9366 b)) = c * e (y b)

def AuxStruct77 {p : ℕ} [Fact p.Prime] (ε : aux_sym_4014 →+* PadicAlgCl p) (y : aux_sym_6119 n r → aux_sym_4014) : Prop :=
  aux_sym_3755 fun b => y b ≠ 0 ∧ ∀ b', ‖ε (y b')‖ ≤ ‖ε (y b)‖

def aux_sym_3042 (A : Matrix (n ⊕ n) (n ⊕ n) ℤ) (a : aux_sym_9092 n) : aux_sym_9092 n :=
  (fun i => (A.map Int.cast *ᵥ Sum.elim a.1 a.2) (.inl i),
    fun i => (A.map Int.cast *ᵥ Sum.elim a.1 a.2) (.inr i))

section
variable {l : ℕ} (m : Fin l → aux_sym_6119 (Fin g) r) (f : Fin l → Fin g → ℤ)

def aux_decl_156 (i i' : Fin g) : ℤ := ∑ j, (r * f j i + (m j).1 i) * (r * f j i' + (m j).1 i')

def row (ζ : k) (M : Fin g → Fin g → ℤ) : k :=
  ∑ f ∈ Fintype.piFinset fun _ : Fin l => Fintype.piFinset fun _ : Fin g =>
    Finset.Icc (-∑ i, M i i) (∑ i, M i i) with aux_decl_156 m f = M,
      ζ ^ ∑ j, ∑ i, ((m j).1 i + 2 * r * f j i) * (m j).2 i

end

def AuxNs2290 (ζ : k) (D : ℕ) (N : ℕ∞) (y : aux_sym_6119 (Fin g) r → k) : Prop :=
  ∀ l ≤ D, ∀ x : (Fin l → aux_sym_6119 (Fin g) r) → k,
    (∀ M, ((∑ i, M i i).toNat : ℕ∞) ≤ N → ∑ m, x m * row m ζ M = 0) → ∑ m, x m * ∏ j, y (m j) = 0

def aux_sym_9982 (g r : ℕ) : aux_sym_6119 (Fin g) r ≃ Fin (r ^ g * r ^ g) :=
  (finFunctionFinEquiv.prodCongr finFunctionFinEquiv).trans finProdFinEquiv

end aux_sym_4240.K

end
