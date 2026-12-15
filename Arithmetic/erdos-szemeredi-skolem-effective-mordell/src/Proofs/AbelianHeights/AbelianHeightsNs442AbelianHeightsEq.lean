module
public import Proofs.AbelianHeights.SumProductFieldCoreArithmeticNs1810
public import Proofs.AbelianHeights.AbelianHeightsNs440AbelianHeightsEq

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.AbelianHeightsNs442
open Finset NumberField IsDedekindDomain
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K)

theorem abelian_heights_eq_lem_2622 (σ τ₁ τ₂ : MatrixLinearStateNs K) (f : MatrixLinearStateNs K → ℝ) (h₁ : τ₁.A' = σ.A') (coeff_ne_zero_of_val_lem : σ.A'.Nonempty)
    (h₂ : τ₂.A' = ∅) : MatrixLinearStateNs.integrable_integral_eq_of_tendsto_lem σ τ₁ τ₂ f = f τ₁ := by
  have hc : (#σ.A' : ℝ) ≠ 0 := by exact_mod_cast coeff_ne_zero_of_val_lem.card_pos.ne'
  simp [MatrixLinearStateNs.integrable_integral_eq_of_tendsto_lem, h₁, h₂, hc]

theorem abelian_heights_le_lem_652 (σ τ₁ τ₂ : MatrixLinearStateNs K) (ε : ℝ) (hε : 0 ≤ ε) (hs : MatrixLinearStateNs.CoreArithmeticNs24 P A C σ τ₁ τ₂)
    (hnc : ¬ MatrixLinearStateNs.IsSubmoduleSumFinPlaceIffPred P A B C σ τ₁ τ₂ ε)
    (h_tendsto_hyp_12 : 0 ≤ σ.IsLogPrimeEqPred P B C - MatrixLinearStateNs.integrable_integral_eq_of_tendsto_lem σ τ₁ τ₂ (MatrixLinearStateNs.IsLogPrimeEqPred P B C)) :
    ε * (σ.tensorLiouvilleDef_76 P B C - MatrixLinearStateNs.integrable_integral_eq_of_tendsto_lem σ τ₁ τ₂ (MatrixLinearStateNs.tensorLiouvilleDef_76 P B C)) ≤
      σ.IsLogPrimeEqPred P B C - MatrixLinearStateNs.integrable_integral_eq_of_tendsto_lem σ τ₁ τ₂ (MatrixLinearStateNs.IsLogPrimeEqPred P B C) := by
  by_contra hlt
  push Not at hlt
  by_cases hg : MatrixLinearStateNs.integrable_integral_eq_of_tendsto_lem σ τ₁ τ₂ (MatrixLinearStateNs.tensorLiouvilleDef_76 P B C) < σ.tensorLiouvilleDef_76 P B C
  · exact hnc ⟨hs, hlt.le, Or.inl hg⟩
  · push Not at hg
    have : ε * (σ.tensorLiouvilleDef_76 P B C - MatrixLinearStateNs.integrable_integral_eq_of_tendsto_lem σ τ₁ τ₂ (MatrixLinearStateNs.tensorLiouvilleDef_76 P B C)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hε (by linarith)
    linarith

theorem abelian_heights_lt_of_prime_spectrum_lem (σ : MatrixLinearStateNs K) (ε κ : ℝ) (R₀ : ℕ) (hσ : σ.IsAbelianHeightsExistsPred174 P A B C ε κ R₀)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) :
    ε * (σ.tensorLiouvilleDef_76 P B C - (⟨σ.A', Function.update σ.n q (σ.n q + 1), σ.lam, σ.mu, σ.F⟩ : MatrixLinearStateNs K).tensorLiouvilleDef_76 P B C) <
      σ.IsLogPrimeEqPred P B C - (⟨σ.A', Function.update σ.n q (σ.n q + 1), σ.lam, σ.mu, σ.F⟩ : MatrixLinearStateNs K).IsLogPrimeEqPred P B C := by
  set τ₁ : MatrixLinearStateNs K := ⟨σ.A', Function.update σ.n q (σ.n q + 1), σ.lam, σ.mu, σ.F⟩ with hτ₁
  set τ₂ : MatrixLinearStateNs K := ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩ with hτ₂
  have core_arithmetic_eq_lem_15176 := hσ.1
  have hs : MatrixLinearStateNs.CoreArithmeticNs24 P A C σ τ₁ τ₂ :=
    AbelianHeightsNs440.abelian_heights_prop_of_prime_spectrum_lem_2 P A C σ core_arithmetic_eq_lem_15176 q τ₂ rfl le_rfl le_rfl le_rfl le_rfl
  have hnc := hσ.2.2.2 τ₁ τ₂
  have hm : ∀ f : MatrixLinearStateNs K → ℝ, MatrixLinearStateNs.integrable_integral_eq_of_tendsto_lem σ τ₁ τ₂ f = f τ₁ := fun f =>
    abelian_heights_eq_lem_2622 σ τ₁ τ₂ f rfl core_arithmetic_eq_lem_15176.2.1 rfl
  by_contra hle
  push Not at hle
  refine hnc ⟨hs, by rw [hm, hm]; exact hle, Or.inr ⟨rfl, rfl, rfl, rfl, rfl, q, hq, rfl⟩⟩

end Corollaries.SumProduct.AbelianHeightsNs442
