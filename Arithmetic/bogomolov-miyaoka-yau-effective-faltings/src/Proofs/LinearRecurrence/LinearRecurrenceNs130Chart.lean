import Proofs.ArtinGalois.LinearRecurrenceNs130CoeffTotDeg

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ}

structure IsChart (φ f : B) (b : Fin k → B) (u : Plane k d) (x : ℂ × ℂ → B →ₐ[ℂ] ℂ) : Prop where
  pos : 0 < k
  basis : LinearRecurrenceNs4 φ b
  finite : ∀ T, (matrix_linear_nonempty_lem_12 φ T).Finite
  cofinite : ∀ᶠ T in cofinite, (u.F T).Separable
  monic : ∀ T, (u.F T).Monic
  natDegree : ∀ T, (u.F T).natDegree = k
  bijOn : ∀ T, (u.F T).Separable → BijOn (fun w => w f) (matrix_linear_nonempty_lem_12 φ T) ((u.F T).rootSet ℂ)
  point : ∀ z ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem univ, x z φ = z.1 ∧ x z f = z.2

def TensorLiouvilleNs50 (u : Plane k d) (Δ : MvPolynomial (Fin 1) ℂ) : Prop :=
  ∀ ξ, MvPolynomial.eval ξ Δ ≠ 0 ↔ (u.F (ξ 0)).Separable

def LinearRecurrenceNs (u : Plane k d) (Δ : MvPolynomial (Fin 1) ℂ) (h : ℂ × ℂ → ℂ) : Prop :=
  (tensorLiouvilleDef_92 u Δ).MatrixLinearNs1264 h ∧ ∀ β : ℂ, ∃ r > 0, ∃ M, ∀ z ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem (ball β r), ‖h z‖ ≤ M

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
