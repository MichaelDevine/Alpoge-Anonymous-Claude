module
public import Proofs.CoreArithmetic.SumProduct
public import Proofs.PolynomialRings.EffectiveFormCoreArithmeticNs3170

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct
open Finset Real NumberField IsDedekindDomain Module
open scoped Pointwise Classical

structure CoreArithmeticNs1810 (Ω : Type) where
  supp : Finset Ω
  w : Ω → ℝ

namespace CoreArithmeticNs1810
variable {Ω Ω' α β γ : Type}

def IsSumLePred20 (μ : CoreArithmeticNs1810 Ω) : Prop := (∀ ω, 0 ≤ μ.w ω) ∧ ∑ ω ∈ μ.supp, μ.w ω = 1

def normDef_24 (μ : CoreArithmeticNs1810 Ω) (E : Ω → Prop) : ℝ := ∑ ω ∈ μ.supp with E ω, μ.w ω

def sumDef_6 (μ : CoreArithmeticNs1810 Ω) (f : Ω → ℝ) : ℝ := ∑ ω ∈ μ.supp, μ.w ω * f ω

def artinGaloisDef_934 (μ : CoreArithmeticNs1810 Ω) (X : Ω → α) : ℝ := ∑ x ∈ μ.supp.image X, negMulLog (μ.normDef_24 fun ω => X ω = x)

def abelianHeightsDef_846 (μ : CoreArithmeticNs1810 Ω) (X : Ω → α) (Y : Ω → β) : ℝ := μ.artinGaloisDef_934 (fun ω => (X ω, Y ω)) - μ.artinGaloisDef_934 Y

def ncard_eq_lem (s : Finset Ω) : CoreArithmeticNs1810 Ω := ⟨s, fun _ => 1 / #s⟩

def sum_prod_mem_of_mvpoly_poly_lem (μ : CoreArithmeticNs1810 Ω) (ν : CoreArithmeticNs1810 Ω') : CoreArithmeticNs1810 (Ω × Ω') := ⟨μ.supp ×ˢ ν.supp, fun p => μ.w p.1 * ν.w p.2⟩

def IsSumEqPred (μ : CoreArithmeticNs1810 Ω) (W : Ω → γ) : CoreArithmeticNs1810 (Ω × Ω) :=
  ⟨(μ.supp ×ˢ μ.supp).filter fun p => W p.1 = W p.2,
    fun p => μ.w p.1 * μ.w p.2 / μ.normDef_24 fun ω => W ω = W p.1⟩

def IsPrimeSpectrumMemPred2 (μ : CoreArithmeticNs1810 Ω) (Y : Ω → β) (X : Ω → α) : Prop :=
  ∀ ω ∈ μ.supp, ∀ ω' ∈ μ.supp, Y ω = Y ω' → X ω = X ω'

end CoreArithmeticNs1810

section Field
variable {K : Type} [Field K] [NumberField K]

def nat_deg_exists_lem (q : HeightOneSpectrum (𝓞 K)) (x : K) : ℤ := -WithZero.log (q.valuation K x)

def logNorm (q : HeightOneSpectrum (𝓞 K)) : ℝ := Real.log (Ideal.absNorm q.asIdeal)

def affineHeight (x : K) : ℝ := Height.logHeight₁ x / finrank ℚ K

def combinatoricsGraphDef_30 (P : Finset (HeightOneSpectrum (𝓞 K))) (n : HeightOneSpectrum (𝓞 K) → ℤ) (x : K) :
    HeightOneSpectrum (𝓞 K) → Set K :=
  fun q => if q ∈ P then {y | y = x ∨ n q ≤ nat_deg_exists_lem q (y - x)} else ∅

variable (K) in
def artin_galois_le_lem_16 : Setoid K := Setoid.ker fun c : K => fun w : InfinitePlace K => ⌊Real.logb 2 (w c)⌋

end Field

structure MatrixLinearStateNs (K : Type) [Field K] [NumberField K] where
  A' : Finset K
  n : HeightOneSpectrum (𝓞 K) → ℤ
  lam : Setoid K
  mu : Setoid K
  F : Setoid (K × K)

namespace MatrixLinearStateNs
variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K)
  (σ τ₁ τ₂ : MatrixLinearStateNs K)

def schemes_curves_eq_lem_2 : CoreArithmeticNs1810 (K × K × K) := CoreArithmeticNs1810.ncard_eq_lem (σ.A' ×ˢ B ×ˢ C)

def IsLogPrimeEqPred : ℝ :=
  (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, combinatoricsGraphDef_30 P σ.n ω.1)) +
    (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.2.2)
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2))

def tensorLiouvilleDef_76 : ℝ :=
  (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.1) (fun ω => combinatoricsGraphDef_30 P σ.n ω.1) +
    (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.2.1) (fun ω => combinatoricsGraphDef_30 P σ.n ω.2.1) +
    (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
    (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
    (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))

def CoreArithmeticModelNs : Prop := σ.A' ⊆ A ∧ σ.A'.Nonempty ∧
  (∀ a ∈ σ.A', ∀ a' ∈ σ.A', ∀ c ∈ C, ∀ c' ∈ C, σ.F.r (a, c) (a', c') → σ.mu.r c c') ∧
  (∀ a ∈ σ.A', ∀ a' ∈ σ.A', ∀ c ∈ C, ∀ c' ∈ C, a * c = a' * c' → σ.mu.r c c' → σ.F.r (a, c) (a', c')) ∧
  (∀ a ∈ σ.A', ∀ a' ∈ σ.A', ∀ c ∈ C, combinatoricsGraphDef_30 P σ.n a = combinatoricsGraphDef_30 P σ.n a' → σ.F.r (a, c) (a', c))

def CoreArithmeticNs24 : Prop := CoreArithmeticModelNs P A C τ₁ ∧ (τ₂.A' = ∅ ∨ CoreArithmeticModelNs P A C τ₂) ∧ Disjoint τ₁.A' τ₂.A' ∧ τ₁.A' ∪ τ₂.A' = σ.A' ∧
  ∀ τ ∈ [τ₁, τ₂], σ.n ≤ τ.n ∧ τ.lam ≤ σ.lam ∧ τ.mu ≤ σ.mu ∧ τ.F ≤ σ.F

def integrable_integral_eq_of_tendsto_lem (f : MatrixLinearStateNs K → ℝ) : ℝ := (#τ₁.A' / #σ.A' : ℝ) * f τ₁ + (#τ₂.A' / #σ.A' : ℝ) * f τ₂

def IsSubmoduleSumFinPlaceIffPred (ε : ℝ) : Prop := CoreArithmeticNs24 P A C σ τ₁ τ₂ ∧
  σ.IsLogPrimeEqPred P B C - integrable_integral_eq_of_tendsto_lem σ τ₁ τ₂ (IsLogPrimeEqPred P B C) ≤ ε * (σ.tensorLiouvilleDef_76 P B C - integrable_integral_eq_of_tendsto_lem σ τ₁ τ₂ (tensorLiouvilleDef_76 P B C)) ∧
  (integrable_integral_eq_of_tendsto_lem σ τ₁ τ₂ (tensorLiouvilleDef_76 P B C) < σ.tensorLiouvilleDef_76 P B C ∨ τ₂.A' = ∅ ∧ τ₁.A' = σ.A' ∧ τ₁.lam = σ.lam ∧ τ₁.mu = σ.mu ∧
    τ₁.F = σ.F ∧ ∃ q ∈ P, τ₁.n = Function.update σ.n q (σ.n q + 1))

def convexMeasureDef_866 (a c : K) : ℕ := #((σ.A' ×ˢ C).filter fun p => p.1 * p.2 = a * c ∧ σ.lam.r a p.1 ∧ σ.mu.r c p.2)

def schemes_curves_prop_lem_1272 (R₀ : ℕ) : Finset K := σ.A'.filter fun a => #B * #C ≤ 2 * #((B ×ˢ C).filter fun p => σ.convexMeasureDef_866 C a p.2 < R₀)

def IsAbelianHeightsExistsPred174 (ε κ : ℝ) (R₀ : ℕ) : Prop := CoreArithmeticModelNs P A C σ ∧
  (∃ a ∈ σ.A', ∃ a' ∈ σ.A', a ≠ a' ∧ combinatoricsGraphDef_30 P σ.n a = combinatoricsGraphDef_30 P σ.n a') ∧
  (#(σ.schemes_curves_prop_lem_1272 B C R₀) : ℝ) < κ / 2 * #σ.A' ∧ ∀ τ₁ τ₂ : MatrixLinearStateNs K, ¬ IsSubmoduleSumFinPlaceIffPred P A B C σ τ₁ τ₂ ε

end MatrixLinearStateNs

def MatrixLinearNs86 (K : Type) [Field K] [NumberField K] (κ K₁ : ℝ) (R₀ : ℕ) : Prop :=
  ∃ (T : Finset (Finset K)) (wt : Finset K → ℝ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (m : HeightOneSpectrum (𝓞 K) → Finset K → ℤ),
    (∀ Γ ∈ T, Γ.Nonempty ∧ (0 : K) ∉ Γ) ∧ (∀ Γ, 0 ≤ wt Γ) ∧ ∑ Γ ∈ T, wt Γ = 1 ∧
    (∀ Γ ∈ T, ∀ c ∈ Γ, ∀ c' ∈ Γ, (∀ q ∉ S, nat_deg_exists_lem q c = nat_deg_exists_lem q c') ∧ ∀ w : InfinitePlace K, w c < 2 * w c') ∧
    (1 / 4 : ℝ) ≤ ∑ Γ ∈ T with R₀ ≤ #Γ, wt Γ ∧
    ∀ q ∈ S, 1 ≤ Δ q ∧
      ∑ Γ ∈ T, wt Γ * (∑ c ∈ Γ, |(nat_deg_exists_lem q c : ℝ) - m q Γ|) / #Γ ≤ K₁ * Δ q ∧
      κ ≤ ∑ Γ ∈ T with R₀ ≤ #Γ, wt Γ *
        #((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * nat_deg_exists_lem q (p.2 / p.1 - 1)) / (#Γ : ℝ) ^ 2

end Corollaries.SumProduct
