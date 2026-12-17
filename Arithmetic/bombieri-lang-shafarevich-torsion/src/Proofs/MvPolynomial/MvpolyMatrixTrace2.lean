import Mathlib
import Proofs.Convex.ConvexMvpolyMatrix6
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure Lift {G : ℕ} {d e : Type} [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 G d e))
    (β : ℂ → aux_sym_953 G d e) : Prop where
  aux_sym_5420 : AnalyticOnNhd ℂ β AuxNs14
  mem : ∀ u ∈ AuxNs14, β u ∈ S
  aux_sym_939 : ∃ C : ℝ, ∀ u ∈ AuxNs14, ‖(β u).1‖ ≤ C * Real.exp (C * u.im) ∧
    ‖MvPolynomial.eval (β u).1 h‖⁻¹ ≤ C * Real.exp (C * u.im)
def complexDef_487 (φ : ℂ → ℝ) : Prop := ∀ ε > 0, ∃ Y : ℝ, ∀ u : ℂ, |u.re| ≤ 1 → Y ≤ u.im → φ u ≤ ε * u.im
def AuxNs4489 (F : ℂ → ℂ) : Prop := ∃ C : ℝ, ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im → ‖F u‖ ≤ C * Real.exp (C * u.im)

def mvpolySubgroupComplexDef_21 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 G d e))
  (Γ : Subgroup (aux_sym_5458 G)), MvpolySubgroupComplexStruct6 h S Γ → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f AuxNs14 →
    (∀ u ∈ AuxNs14, MvPolynomial.eval (f u) h ≠ 0) → ∃ 𝓑 : Set (ℂ → AuxNs473 G e), 𝓑.Finite ∧
      (∀ β ∈ 𝓑, AnalyticOnNhd ℂ β AuxNs14 ∧ ∀ u ∈ AuxNs14, (f u, β u) ∈ S) ∧
      ∀ u ∈ AuxNs14, ∀ q, (f u, q) ∈ S → ∃ γ ∈ Γ, ∃ β ∈ 𝓑, q = aux_sym_5466 γ (β u)
def auxDef_633 : Prop := complexAnalyticDef_5 → mvpolySubgroupComplexDef_14 → mvpolySubgroupComplexDef_21
def mvpolySubgroupComplexDef_22 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 G d e))
  (Γ : Subgroup (aux_sym_5458 G)), MvpolySubgroupComplexStruct6 h S Γ → IsPreconnected S → ∀ φ : aux_sym_953 G d e → ℝ, (∀ p ∈ S, AnalyticAt ℝ φ p) →
    (∀ γ ∈ Γ, ∀ p ∈ S, φ (p.1, aux_sym_5466 γ p.2) = φ p) →
    (∀ (β : ℂ → aux_sym_953 G d e) (u : ℂ), AnalyticAt ℂ β u → (∀ᶠ t in 𝓝 u, β t ∈ S) → 0 ≤ aux_sym_2369 (fun t => φ (β t)) u) →
    (∀ β, Lift h S β → complexDef_487 fun u => φ (β u)) → ∀ p ∈ S, ∀ q ∈ S, φ p = φ q
def auxDef_2598 : Prop := auxDef_1825 → auxDef_14008 → AuxNs452 → mvpolySubgroupComplexDef_21 → mvpolySubgroupComplexDef_22
def auxDef_4220 : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℂ) (f : (d → ℂ) → ℂ), h ≠ 0 →
  AnalyticOnNhd ℂ f {w | MvPolynomial.eval w h ≠ 0} →
    (∀ a : ℂ → d → ℂ, AnalyticOnNhd ℂ a AuxNs14 → (∀ u ∈ AuxNs14, MvPolynomial.eval (a u) h ≠ 0) →
      (∃ C : ℝ, ∀ u ∈ AuxNs14, ‖a u‖ ≤ C * Real.exp (C * u.im) ∧
        ‖MvPolynomial.eval (a u) h‖⁻¹ ≤ C * Real.exp (C * u.im)) → AuxNs4489 fun u => f (a u)) →
    ∃ (N : ℕ) (P : MvPolynomial d ℂ), ∀ w, MvPolynomial.eval w h ≠ 0 →
      MvPolynomial.eval w h ^ N * f w = MvPolynomial.eval w P
def auxDef_3149 : Prop := mvpolyComplexEvalDef_10 → auxDef_4220
def mvpolySubgroupComplexDef_11 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 G d e))
  (Γ : Subgroup (aux_sym_5458 G)), MvpolySubgroupComplexStruct6 h S Γ → ∀ F : aux_sym_953 G d e → ℂ, (∀ p ∈ S, AnalyticAt ℂ F p) →
    (∀ γ ∈ Γ, ∀ p ∈ S, F (p.1, aux_sym_5466 γ p.2) = F p) → (∀ β, Lift h S β → AuxNs4489 fun u => F (β u)) →
    AuxNs1017 S Prod.fst F
def auxDef_9436 : Prop := complexAnalyticDef_5 → mvpolyComplexEvalDef_10 → mvpolySubgroupComplexDef_21 → auxDef_4220 → mvpolySubgroupComplexDef_11
def complexDerivDef_32 : Prop := ∀ k : ℂ → ℂ, DifferentiableOn ℂ k AuxNs14 → (∃ C : ℝ, ∀ u ∈ AuxNs14, |(k u).im| ≤ C * (1 + u.im)) →
  complexDef_487 fun u => |(k u).re|
def auxDef_2519 : Prop := complexDerivNormDef_19 → complexDerivDef_32
def complexNormDef_22 : Prop := ∀ (g : ℕ) (β : ℂ → complexDef_360 g), AnalyticOnNhd ℂ β AuxNs14 → Set.MapsTo β AuxNs14 (aux_sym_7103 g) →
  ∃ C : ℝ, ∀ u ∈ AuxNs14, (∀ p, ‖β u p‖ ≤ C * aux_sym_10288 u) ∧ ∀ i j, |aux_sym_10930 (β u) i j| ≤ C * aux_sym_10288 u
def auxDef_12771 : Prop := aux_sym_6704 → aux_sym_2033 → aux_sym_8014 → complexDerivNormDef_19 → complexNormDef_22
def aux_sym_6415 : Prop := ∀ (p r : Type) [Fintype p] [DecidableEq p] [Fintype r] (H K : ℂ → Matrix p p ℝ)
  (y q : ℂ → Matrix p r ℝ) (u0 : ℂ), matrixDef_329 ℝ H {u0} → matrixDef_329 ℝ K {u0} → matrixDef_329 ℝ y {u0} → matrixDef_329 ℝ q {u0} →
    (∀ᶠ u in 𝓝 u0, (H u).PosDef ∧ ∀ w : ℂ, aux_sym_1133 ℝ H u w = H u * aux_sym_1133 ℝ K u (I * w) ∧
      H u * aux_sym_1133 ℝ y u w = aux_sym_1133 ℝ q u (I * w)) →
    0 ≤ aux_sym_2369 (fun u => Real.sqrt (1 + ((y u)ᵀ * H u * y u).trace)) u0 ∧
    (aux_sym_2369 (fun u => Real.sqrt (1 + ((y u)ᵀ * H u * y u).trace)) u0 = 0 → aux_sym_1133 ℝ y u0 1 = 0)
def auxDef_7925 : Prop := aux_sym_4540 → aux_sym_6415

end aux_sym_2832.aux_sym_5475
