module
public import Proofs.AbelianHeights.SumProductLogEqZero

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.CoreArithmeticNs1374
open Finset Real
open scoped Classical

variable {Ω₁ Ω₂ α β γ : Type}

def logDef_64 (p : ℝ) : ℝ := p - p * Real.log p

def IsAbsLtPred (μ₁ : CoreArithmeticNs1810 Ω₁) (μ₂ : CoreArithmeticNs1810 Ω₂) (X : Ω₁ → ℤ) (Y : Ω₂ → ℤ) (R : ℝ) : ℝ :=
  μ₁.normDef_24 (fun ω => R < |(X ω : ℝ)|) + μ₂.normDef_24 (fun ω => R < |(Y ω : ℝ)|)

def IsSumLtPred30 (μ : CoreArithmeticNs1810 Ω₁) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (R : ℝ) : ℝ :=
  ∑ s ∈ ({1, -1} : Finset ℤ), ∑ l ∈ μ.supp.image lam, μ.normDef_24 (fun ω => lam ω = l) *
    logDef_64 (μ.normDef_24 (fun ω => lam ω = l ∧ R < ((s * X ω : ℤ) : ℝ)) / μ.normDef_24 (fun ω => lam ω = l))

def IsCoreArithmeticPropPred14 (ε : ℝ) (μ₁ : CoreArithmeticNs1810 Ω₁) (μ₂ : CoreArithmeticNs1810 Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β)
    (W : Ω₁ × Ω₂ → γ) : Prop :=
  μ₁.IsSumLePred20 ∧ μ₂.IsSumLePred20 ∧
  (∀ (l : α) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₁.normDef_24 (fun ω => lam ω = l ∧ 0 < s * X ω) ≤ μ₁.normDef_24 fun ω => lam ω = l) ∧
  (∀ (l : β) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₂.normDef_24 (fun ω => mu ω = l ∧ 0 < s * Y ω) ≤ μ₂.normDef_24 fun ω => mu ω = l) ∧
  (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).IsPrimeSpectrumMemPred2 W (fun ω => (lam ω.1, mu ω.2, X ω.1 + Y ω.2)) ∧
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₁.abelianHeightsDef_846 (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam = 0 ∨
    ε * μ₁.abelianHeightsDef_846 (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam <
      (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).abelianHeightsDef_846 (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) W) ∧
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₂.abelianHeightsDef_846 (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu = 0 ∨
    ε * μ₂.abelianHeightsDef_846 (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu <
      (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).abelianHeightsDef_846 (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) W)

end Corollaries.SumProduct.CoreArithmeticNs1374
