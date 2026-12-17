import Proofs.General.AuxModule57
import Proofs.MvPolynomial.MvpolyMatrix
import Proofs.Matrix.MatrixRingHomPrimeDefs
import Proofs.MvPolynomial.MvpolyMatrixCard
import Proofs.Computability.PrimeComputableFinset
import Proofs.Scheme.SchemeNumberFieldRingHom2

set_option linter.unusedSectionVars false
open Module Matrix AuxNs2092.K aux_sym_1701 AuxNs1944
noncomputable section
namespace aux_sym_4240.K.aux_sym_2504

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def aux_sym_8261 (r : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (b : aux_sym_6119 (Fin g) r) : ℂ := aux_sym_4578 Ω (aux_sym_152 (aux_sym_9366 b))

def complexDef_413 (g r : ℕ) : Set (aux_sym_6119 (Fin g) r → ℂ) := {y | ∃ (Ω : _) (c : ℂ), aux_sym_4990 Ω ∧ c ≠ 0 ∧ y = c • aux_sym_8261 r Ω}

structure aux_sym_5412 (M : End ℂ (aux_sym_6119 (Fin g) r → ℂ)) : Prop where
  mon : ∃ (π : Equiv.Perm (aux_sym_6119 (Fin g) r)) (ε : aux_sym_6119 (Fin g) r → ℂ), (∀ b, ε b ^ (2 * r ^ 2) = 1) ∧
    (∀ b b', 4 • (aux_sym_9366 b' - aux_sym_9366 b) ∈ AuxStruct291 _ → 4 • (aux_sym_9366 (π b') - aux_sym_9366 (π b)) ∈ AuxStruct291 _) ∧
    ∀ y b, M y b = ε b * y (π b)
  map : ∀ y ∈ complexDef_413 g r, M y ∈ complexDef_413 g r

def aux_sym_1288 (K : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  aux_sym_4990 Ω ∧ ∀ x : Fin g → ℝ, x ⬝ᵥ x ≤ K * x ⬝ᵥ Ω.map Complex.im *ᵥ x

def aux_sym_6687 (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop := aux_sym_1288 (2 * (g + 1) ^ g) Ω ∧ ∀ i j, |(Ω i j).re| ≤ 1

def aux_sym_4312 (r N : ℕ) (h : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop :=
  ∀ Ω, aux_sym_4990 Ω → ∃ φ : ℂ → ℂ, DiffContOnCl ℂ φ (Metric.ball 0 1) ∧ ∀ t : ℂ, 0 ≤ t.im →
    h (Ω + t • 1) = ex (t / r ^ 2) ^ N * φ (ex (t / r ^ 2))

abbrev AuxNs30 (g : ℕ) : Type := ℂ × (Sym2 (Fin g) → ℂ)

def aux_sym_10448 (u : AuxNs30 g) : Matrix (Fin g) (Fin g) ℂ := .of fun i j => u.2 s(i, j)

def aux_decl_458 (r : ℕ) (u : AuxNs30 g) : aux_sym_6119 (Fin g) r → ℂ := Complex.exp u.1 • aux_sym_8261 r (aux_sym_10448 u)

end aux_sym_4240.K.aux_sym_2504

end
