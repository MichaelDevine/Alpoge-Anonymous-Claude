import Proofs.LinearRecurrence.LinearRecurrenceNs130Chart

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ}

structure LinearRecurrenceNs38 (φ f : B) (b : Fin k → B) (u : Plane k d) (Δ : MvPolynomial (Fin 1) ℂ)
    (x : ℂ × ℂ → B →ₐ[ℂ] ℂ) : Prop extends IsChart φ f b u x where
  MatrixLinearNs2798 : (tensorLiouvilleDef_92 u Δ).IsMvpolyPolyAbsNeZeroPred2
  abelianHeightsDef_224 : TensorLiouvilleNs50 u Δ
  regular : ∀ h : ℂ × ℂ → ℂ, (∃ y, ∀ z ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem univ, h z = x z y) ↔ LinearRecurrenceNs u Δ h

structure ComplexAnalyticNs56 (u : Plane k d) (Δ : MvPolynomial (Fin 1) ℂ) (β : ℂ) {ι : Type} [Fintype ι] (e : ι → ℕ)
    (σ : ι → ℂ → ℂ × ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  index_pos : ∀ i, 0 < e i
  sum : ∑ i, e i = k
  mem : ∀ i, ∀ s ∈ IsNormAbsNeZeroPred2 (e i) r, σ i s ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem univ ∧ (σ i s).1 = β + s ^ e i
  unique : ∀ z ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem (ball β r), ∃! p : ι × ℂ, p.2 ∈ IsNormAbsNeZeroPred2 (e p.1) r ∧ σ p.1 p.2 = z
  artin_galois_prop_lem_1672 : ∀ h, (tensorLiouvilleDef_92 u Δ).ComplexAnalyticNs154 h → ∀ i, DifferentiableOn ℂ (h ∘ σ i) (IsNormAbsNeZeroPred2 (e i) r)

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
