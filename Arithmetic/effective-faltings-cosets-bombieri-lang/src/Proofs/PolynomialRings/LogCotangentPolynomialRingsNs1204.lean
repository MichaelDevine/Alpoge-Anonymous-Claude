module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs1094

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type}

structure PolynomialRingsNs1204 (ρ : ι → MvPolynomial (Fin (r + 1)) k) where
  r₁ : ℕ
  D : ℕ
  Φ : Fin (r₁ + 1) → MvPolynomial (Fin (r + 1)) k
  artin_galois_eq_lem_7100 : Fin (r₁ + 1) → Fin (r + 1)
  mvpolyPolyMvpolyDef_354 : Fin (r₁ + 1) → MvPolynomial (Fin (r + 1)) k
  n₀ : ℕ
  eqn : Fin n₀ → ι
  pos : 0 < D
  prop_fld_116 : ∀ d, (mvpolyPolyMvpolyDef_354 d).IsHomogeneous (D - 1)
  eq_mul : ∀ d, Φ d = X (artin_galois_eq_lem_7100 d) * mvpolyPolyMvpolyDef_354 d
  matrix_linear_eq_zero_of_matrix_sum_lem : ∀ ν : Fin (r + 1) →₀ ℕ, ν.degree = D → ∃ p : MvPolynomial (Fin (r₁ + 1)) k, p.IsHomogeneous 1 ∧
    aeval Φ p - monomial ν 1 ∈ Ideal.span (Set.range ρ)
  mem_span : ∀ j, ρ j ∈ Ideal.span (Set.range fun i => ρ (eqn i))
  cover : ∀ (L : Type) [Field L] [Algebra k L] (b : Fin (r + 1)) (x : Fin (r + 1) → L), x b = 1 →
    (∀ j, aeval x (ρ j) = 0) → ∃ d, artin_galois_eq_lem_7100 d = b ∧ aeval x (Φ d) ≠ 0

end Corollaries.LogCotangent
