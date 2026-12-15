module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmetic2130
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Analytic.Order

@[expose] public section

namespace ArtinDedekindLSeries

open Complex

variable {G : Type*} [Group G] [Fintype G]

open scoped Classical in
noncomputable def IsLogPrimeSumLePred (sh : G → ℕ → ℝ) (σ : G) (s : ℂ) (pj : ℕ × ℕ) : ℂ :=
  if pj.1.Prime ∧ 1 ≤ pj.2 then
    (Real.log pj.1 * ∑ c with c ^ pj.2 = σ, sh c pj.1 : ℝ) * (pj.1 : ℂ) ^ (-((pj.2 : ℂ) * s))
  else 0

structure ConvexMeasureNs50 (sh : G → ℕ → ℝ) where
  idx : Type
  [fin : Fintype idx]
  fn : idx → ℂ → ℂ
  coef : G → idx → ℂ
  C : ℝ
  B : ℝ
  poly_nat_deg_le_of_diff_norm_lem : ∀ k, Differentiable ℂ (fn k)
  prop_fld_1352 : ∀ k s, 1 / 2 < s.re → fn k s ≠ 0
  abelian_heights_le_lem_190 : ∀ k s, 0 ≤ s.re → ‖fn k s‖ ≤ C * (1 + ‖s‖) ^ B
  lower : ∀ k (t : ℝ), 1 / C ≤ ‖fn k (2 + t * I)‖
  prop_fld_1464 : ∀ σ k, coef σ⁻¹ k = starRingEnd ℂ (coef σ k)
  core_arithmetic_eq_lem_24118 : ∀ σ s, 1 < s.re → HasSum (IsLogPrimeSumLePred sh σ s)
    (1 / ((Fintype.card G : ℂ) * (s - 1)) - ∑ k, coef σ k * (deriv (fn k) s / fn k s))

attribute [instance] ConvexMeasureNs50.fin

noncomputable def ConvexMeasureNs50.matrixLinearDef_20 {sh : G → ℕ → ℝ} (D : ConvexMeasureNs50 sh) (γ : ℝ) (σ : G) : ℂ :=
  ∑ k, D.coef σ k * (analyticOrderNatAt (D.fn k) (1 / 2 + γ * I) : ℂ)

end ArtinDedekindLSeries
