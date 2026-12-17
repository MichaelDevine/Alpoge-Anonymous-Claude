import Proofs.MvPolynomial.MvpolyPolyLaurentDefs2

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ}

structure AuxNs1480 (φ f : B) (b : Fin k → B) (u : AuxNs1909 k d) (Δ : MvPolynomial (Fin 1) ℂ)
    (x : ℂ × ℂ → B →ₐ[ℂ] ℂ) : Prop extends AuxStruct170 φ f b u x where
  aux_sym_10485 : (aux_decl_649 u Δ).mvpolyEvalDef_9
  aux_sym_2671 : AuxNs1573 u Δ
  regular : ∀ h : ℂ × ℂ → ℂ, (∃ y, ∀ z ∈ u.aux_sym_5632 univ, h z = x z y) ↔ AuxNs19 u Δ h

structure AuxNs2252 (u : AuxNs1909 k d) (Δ : MvPolynomial (Fin 1) ℂ) (β : ℂ) {ι : Type} [Fintype ι] (e : ι → ℕ)
    (σ : ι → ℂ → ℂ × ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  index_pos : ∀ i, 0 < e i
  sum : ∑ i, e i = k
  mem : ∀ i, ∀ s ∈ complexNormDef_42 (e i) r, σ i s ∈ u.aux_sym_5632 univ ∧ (σ i s).1 = β + s ^ e i
  unique : ∀ z ∈ u.aux_sym_5632 (ball β r), ∃! p : ι × ℂ, p.2 ∈ complexNormDef_42 (e p.1) r ∧ σ p.1 p.2 = z
  aux_sym_5811 : ∀ h, (aux_decl_649 u Δ).aux_sym_8435 h → ∀ i, DifferentiableOn ℂ (h ∘ σ i) (complexNormDef_42 (e i) r)

end aux_sym_5167.aux_sym_7962.AuxNs5282
