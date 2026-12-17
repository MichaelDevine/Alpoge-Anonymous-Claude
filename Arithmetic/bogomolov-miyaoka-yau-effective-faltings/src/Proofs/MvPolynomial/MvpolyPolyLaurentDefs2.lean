import Proofs.IntermediateField.IntermediateFieldMvpolyPoly92

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ}

structure AuxStruct170 (φ f : B) (b : Fin k → B) (u : AuxNs1909 k d) (x : ℂ × ℂ → B →ₐ[ℂ] ℂ) : Prop where
  pos : 0 < k
  basis : AuxNs146 φ b
  finite : ∀ T, (aux_sym_8060 φ T).Finite
  cofinite : ∀ᶠ T in cofinite, (u.F T).Separable
  monic : ∀ T, (u.F T).Monic
  natDegree : ∀ T, (u.F T).natDegree = k
  bijOn : ∀ T, (u.F T).Separable → BijOn (fun w => w f) (aux_sym_8060 φ T) ((u.F T).rootSet ℂ)
  point : ∀ z ∈ u.aux_sym_5632 univ, x z φ = z.1 ∧ x z f = z.2

def AuxNs1573 (u : AuxNs1909 k d) (Δ : MvPolynomial (Fin 1) ℂ) : Prop :=
  ∀ ξ, MvPolynomial.eval ξ Δ ≠ 0 ↔ (u.F (ξ 0)).Separable

def AuxNs19 (u : AuxNs1909 k d) (Δ : MvPolynomial (Fin 1) ℂ) (h : ℂ × ℂ → ℂ) : Prop :=
  (aux_decl_649 u Δ).AuxNs3221 h ∧ ∀ β : ℂ, ∃ r > 0, ∃ M, ∀ z ∈ u.aux_sym_5632 (ball β r), ‖h z‖ ≤ M

end aux_sym_5167.aux_sym_7962.AuxNs5282
