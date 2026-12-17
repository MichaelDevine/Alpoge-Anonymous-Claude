import Proofs.Galois.GaloisMatrixRingHomEq2
import Proofs.MvPolynomial.MvpolyMatrixSubmodule26
import Proofs.NumberField.NumberFieldMatrixRingHomEq6

open AuxNs1944 AuxNs372 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix CategoryTheory AlgebraicGeometry
noncomputable section
namespace aux_sym_4240.aux_sym_7528

variable {K M : AuxStruct297} {e : aux_sym_4014 →+* ℂ} {ε : ℚ → aux_sym_4014} {g : ℕ}

abbrev AuxStruct232 (A : AuxNs4256 K) (e : aux_sym_4014 →+* ℂ) := aux_sym_3628 A (e.comp (algebraMap K aux_sym_4014))

abbrev aux_sym_4629 (A : AuxNs4256 K) {σ : RingAut ℂ} (h : ∀ z ∈ K, σ (e z) = e z) : AuxStruct232 A e →+ AuxStruct232 A e :=
  aux_sym_3628.map A (σ : ℂ →+* ℂ) (ring_hom_alg_hom_eq_lem_28 h)

structure aux_sym_1065 (A : AuxNs4256 K) (Ω : Matrix (Fin g) (Fin g) ℂ) (j : V (Fin g) →+ AuxStruct232 A e) : Prop where
  dim : AuxNs372.dim A = g
  sg : aux_sym_4990 Ω
  ker : j.ker ≤ aux_sym_5109 g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ aux_sym_5109 g, j (m • l) = 0
  exp : ∃ (U : A.X.left.Opens) (t : Fin g → Γ(A.X.left, U)) (u : _) (N : Matrix (Fin g) (Fin g) ℂ),
    RingHomComplexDerivStruct t u ∧ N.det ≠ 0 ∧ ∀ a, j a = u (N *ᵥ aux_sym_5201 Ω a)

structure aux_sym_3305 (A : AuxNs4256 K) (X : Ab M e ε (Fin g)) (π : aux_sym_9092 (Fin g) →+ AuxNs372.AuxStruct92 A) : Prop where
  le : K ≤ M
  ker : π.ker ≤ AuxStruct291 _ ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ AuxStruct291 _, π (m • l) = 0
  aux_sym_1139 : ∀ P, IsOfFinAddOrder P → P ∈ π.range
  aux_sym_7594 : ∀ (γ : AuxNs181 M) (σ : AuxNs181 K), σ.1 = γ.1 → ∀ a a' : aux_sym_9092 (Fin g), σ • π a = π a' → X.Φ γ a = a'
  aux_sym_5420 : ∃ j, aux_sym_1065 A X.Ω j ∧ ∀ a, aux_sym_3628.map A e rfl (π a) = j (aux_sym_152 a)

end aux_sym_4240.aux_sym_7528

end
