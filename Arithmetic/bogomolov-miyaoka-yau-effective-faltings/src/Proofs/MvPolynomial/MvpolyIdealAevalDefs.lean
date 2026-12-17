module
public import Proofs.Derivation.DerivationMvpolyIdealDefs

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type}

structure AuxNs3541 (ρ : ι → MvPolynomial (Fin (r + 1)) k) where
  r₁ : ℕ
  D : ℕ
  Φ : Fin (r₁ + 1) → MvPolynomial (Fin (r + 1)) k
  aux_sym_7565 : Fin (r₁ + 1) → Fin (r + 1)
  aux_sym_9082 : Fin (r₁ + 1) → MvPolynomial (Fin (r + 1)) k
  n₀ : ℕ
  eqn : Fin n₀ → ι
  pos : 0 < D
  fld_129 : ∀ d, (aux_sym_9082 d).IsHomogeneous (D - 1)
  eq_mul : ∀ d, Φ d = X (aux_sym_7565 d) * aux_sym_9082 d
  aux_sym_2770 : ∀ ν : Fin (r + 1) →₀ ℕ, ν.degree = D → ∃ p : MvPolynomial (Fin (r₁ + 1)) k, p.IsHomogeneous 1 ∧
    aeval Φ p - monomial ν 1 ∈ Ideal.span (Set.range ρ)
  mem_span : ∀ j, ρ j ∈ Ideal.span (Set.range fun i => ρ (eqn i))
  cover : ∀ (L : Type) [Field L] [Algebra k L] (b : Fin (r + 1)) (x : Fin (r + 1) → L), x b = 1 →
    (∀ j, aeval x (ρ j) = 0) → ∃ d, aux_sym_7565 d = b ∧ aeval x (Φ d) ≠ 0

end AuxNs3019.AuxNs3294
