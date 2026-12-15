module
public import Proofs.AbelianHeights.SumProductLogEqZero
public import Proofs.CoreArithmetic.CoreArithmeticNs1750CoreArithmeticMem

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.CoreArithmeticNs3966
open Finset Real

variable {Ω α α' β γ : Type}

theorem core_arithmetic_eq_lem_17112 (hL : IsLogEqZeroPred) {μ : CoreArithmeticNs1810 Ω} (hμ : μ.IsSumLePred20) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) (h_step_hyp_5020 : μ.IsPrimeSpectrumMemPred2 Y Z) (h_le_hyp_10358 : μ.IsPrimeSpectrumMemPred2 Z Y) : μ.abelianHeightsDef_846 X Y = μ.abelianHeightsDef_846 X Z :=
  le_antisymm ((hL μ X Z Y hμ).2.2.2.1 h_step_hyp_5020) ((hL μ X Y Z hμ).2.2.2.1 h_le_hyp_10358)

theorem abelian_heights_eq_lem_202 (μ : CoreArithmeticNs1810 Ω) (X : Ω → α) (X' : Ω → α') (Y : Ω → β) :
    μ.abelianHeightsDef_846 (fun ω => (X ω, X' ω)) Y = μ.abelianHeightsDef_846 (fun ω => (X' ω, X ω)) Y := by
  unfold CoreArithmeticNs1810.abelianHeightsDef_846
  congr 1
  exact (CoreArithmeticNs1750.abelian_heights_eq_of_inj_lem_4 μ (fun ω => ((X' ω, X ω), Y ω))
    (f := fun p : (α' × α) × β => ((p.1.2, p.1.1), p.2)) fun p q h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext h.1.2 h.1.1) h.2)

theorem core_arithmetic_eq_lem_11996 (hL : IsLogEqZeroPred) {μ : CoreArithmeticNs1810 Ω} (hμ : μ.IsSumLePred20) (X : Ω → α) (X' : Ω → α')
    (Y : Ω → β) (h₁ : μ.IsPrimeSpectrumMemPred2 (fun ω => (Y ω, X ω)) X') (h₂ : μ.IsPrimeSpectrumMemPred2 (fun ω => (Y ω, X' ω)) X) :
    μ.abelianHeightsDef_846 X Y = μ.abelianHeightsDef_846 X' Y := by
  have e₁ := (hL μ X Y X' hμ).2.2.2.2.2
  have e₂ := (hL μ X' Y X hμ).2.2.2.2.2
  have z₂ : μ.abelianHeightsDef_846 X (fun ω => (Y ω, X' ω)) = 0 := (hL μ X (fun ω => (Y ω, X' ω)) X hμ).2.2.2.2.1 h₂
  have z₁ : μ.abelianHeightsDef_846 X' (fun ω => (Y ω, X ω)) = 0 := (hL μ X' (fun ω => (Y ω, X ω)) X' hμ).2.2.2.2.1 h₁
  have hs := abelian_heights_eq_lem_202 μ X X' Y
  linarith

end Corollaries.SumProduct.CoreArithmeticNs3966
