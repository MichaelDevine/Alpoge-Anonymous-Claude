module
public import Proofs.AbelianHeights.SumProductFieldCoreArithmeticNs1810
public import Proofs.AbelianHeights.WittSubspaceNs746WittSubspacePred8

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct
open Finset Real NumberField IsDedekindDomain Module Arithmetic2.V.EffectiveForm Height
open scoped Pointwise Classical

def IsLogEqZeroPred : Prop := ∀ {Ω α β γ : Type} (μ : CoreArithmeticNs1810 Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ), μ.IsSumLePred20 →
  0 ≤ μ.abelianHeightsDef_846 X Y ∧ μ.abelianHeightsDef_846 X Y ≤ μ.artinGaloisDef_934 X ∧ μ.artinGaloisDef_934 X ≤ Real.log #(μ.supp.image X) ∧
  (μ.IsPrimeSpectrumMemPred2 Z Y → μ.abelianHeightsDef_846 X Z ≤ μ.abelianHeightsDef_846 X Y) ∧ (μ.IsPrimeSpectrumMemPred2 Y X → μ.abelianHeightsDef_846 X Y = 0) ∧
  μ.abelianHeightsDef_846 (fun ω => (X ω, Z ω)) Y = μ.abelianHeightsDef_846 Z Y + μ.abelianHeightsDef_846 X (fun ω => (Y ω, Z ω))

def IsAbelianHeightsNePred8 (ε κ : ℝ) : Prop := ∀ {Ω₁ Ω₂ G α β γ : Type} [AddCommGroup G] (μ₁ : CoreArithmeticNs1810 Ω₁) (μ₂ : CoreArithmeticNs1810 Ω₂)
  (x : Ω₁ → G) (al : Ω₁ → α) (y : Ω₂ → G) (be : Ω₂ → β) (W : Ω₁ × Ω₂ → γ), μ₁.IsSumLePred20 → μ₂.IsSumLePred20 →
  (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).IsPrimeSpectrumMemPred2 W (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) →
  ((μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).IsSumEqPred W).normDef_24 (fun p => x p.1.1 ≠ x p.2.1) ≤ κ →
  (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).abelianHeightsDef_846 (fun ω => x ω.1) W ≤ ε * (μ₁.abelianHeightsDef_846 x al + μ₂.abelianHeightsDef_846 y be)

def IsAbelianHeightsExistsPred50 : Prop := ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 2 ∧ IsAbelianHeightsNePred8 ε κ

def IsExpLePred2 : Prop := ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ {Ω₁ Ω₂ G α β γ : Type} [AddCommGroup G] (μ₁ : CoreArithmeticNs1810 Ω₁)
  (μ₂ : CoreArithmeticNs1810 Ω₂) (x : Ω₁ → G) (al : Ω₁ → α) (y : Ω₂ → G) (be : Ω₂ → β) (W : Ω₁ × Ω₂ → γ), μ₁.IsSumLePred20 → μ₂.IsSumLePred20 →
  (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).IsPrimeSpectrumMemPred2 W (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) →
  μ₁.abelianHeightsDef_846 x al + μ₂.abelianHeightsDef_846 y be < Real.exp (-21 / ε) →
  (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).abelianHeightsDef_846 (fun ω => x ω.1) W ≤ ε * (μ₁.abelianHeightsDef_846 x al + μ₂.abelianHeightsDef_846 y be)

def IsLogSqrtNePred : Prop := ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 4 → ∀ {Ω₁ Ω₂ G α β γ : Type} [AddCommGroup G] (μ₁ : CoreArithmeticNs1810 Ω₁)
  (μ₂ : CoreArithmeticNs1810 Ω₂) (x : Ω₁ → G) (al : Ω₁ → α) (y : Ω₂ → G) (be : Ω₂ → β) (W : Ω₁ × Ω₂ → γ), μ₁.IsSumLePred20 → μ₂.IsSumLePred20 →
  (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).IsPrimeSpectrumMemPred2 W (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) →
  ((μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).IsSumEqPred W).normDef_24 (fun p => x p.1.1 ≠ x p.2.1) ≤ κ →
  (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).abelianHeightsDef_846 (fun ω => x ω.1) W ≤
    κ * (1 - Real.log κ) + κ * Real.log 2 + Real.sqrt κ * (μ₁.abelianHeightsDef_846 x al + μ₂.abelianHeightsDef_846 y be)

def IsAbelianHeightsExistsPred276 : Prop := ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ κ₁ K₁ : ℝ, 0 < κ₁ ∧ 0 < K₁ ∧ ∀ {Ω₁ Ω₂ α β γ : Type}
  (μ₁ : CoreArithmeticNs1810 Ω₁) (μ₂ : CoreArithmeticNs1810 Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ),
  μ₁.IsSumLePred20 → μ₂.IsSumLePred20 →
  (∀ (l : α) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₁.normDef_24 (fun ω => lam ω = l ∧ 0 < s * X ω) ≤ μ₁.normDef_24 fun ω => lam ω = l) →
  (∀ (l : β) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₂.normDef_24 (fun ω => mu ω = l ∧ 0 < s * Y ω) ≤ μ₂.normDef_24 fun ω => mu ω = l) →
  (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).IsPrimeSpectrumMemPred2 W (fun ω => (lam ω.1, mu ω.2, X ω.1 + Y ω.2)) →
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₁.abelianHeightsDef_846 (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam = 0 ∨
    ε * μ₁.abelianHeightsDef_846 (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam <
      (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).abelianHeightsDef_846 (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) W) →
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₂.abelianHeightsDef_846 (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu = 0 ∨
    ε * μ₂.abelianHeightsDef_846 (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu <
      (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).abelianHeightsDef_846 (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) W) →
  (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).normDef_24 (fun ω => X ω.1 = 0 ∧ Y ω.2 = 0) = 1 ∨ ∃ Δ : ℕ, 1 ≤ Δ ∧
    κ₁ ≤ ((μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).IsSumEqPred W).normDef_24 (fun p => (Δ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) ∧
    μ₁.sumDef_6 (fun ω => |(X ω : ℝ)|) + μ₂.sumDef_6 (fun ω => |(Y ω : ℝ)|) ≤ K₁ * Δ

def ExpStruct18 : Prop := ∀ {Ω α β : Type} (μ : CoreArithmeticNs1810 Ω) (T : Ω → α) (V : Ω → β) (E : Ω → Prop) (K γ : ℝ), μ.IsSumLePred20 →
  0 < γ → μ.abelianHeightsDef_846 T V ≤ K → γ ≤ μ.normDef_24 E →
    ∃ τ : β → α, γ / 2 * Real.exp (-2 * K / γ) ≤ μ.normDef_24 fun ω => E ω ∧ T ω = τ (V ω)

def IsAbelianHeightsEqPred554 : Prop := IsLogEqZeroPred → IsExpLePred2
def IsAbelianHeightsEqPred500 : Prop := IsLogEqZeroPred → IsLogSqrtNePred
def IsAbelianHeightsEqPred424 : Prop := IsExpLePred2 → IsLogSqrtNePred → IsAbelianHeightsExistsPred50
def IsAbelianHeightsEqPred330 : Prop := IsLogEqZeroPred → IsAbelianHeightsExistsPred276
def IsAbelianHeightsEqPred148 : Prop := IsLogEqZeroPred → ExpStruct18

def IsNormAbsSumLePred (X : Finset ℂ) (ν : ℂ → ℝ) (θ : ℝ) (x : ℂ) : Set ℤ :=
  {l | ∑ y ∈ X with ‖y - x‖ ≤ (2 : ℝ) ^ l, ν y ≤ (1 - θ) * ∑ y ∈ X with ‖y - x‖ ≤ (2 : ℝ) ^ (l + 5), ν y}

def IsLogNcardNormNeZeroPred : Prop := ∀ (θ : ℝ) (N : ℕ) (X₁ X₂ : Finset ℂ) (ν₁ ν₂ : ℂ → ℝ), 0 < θ → θ < 1 / 4 → 1 ≤ N →
  (∀ y ∈ X₁, 1 / (N : ℝ) ≤ ν₁ y) → (∀ y ∈ X₂, 1 / (N : ℝ) ^ 2 ≤ ν₂ y) → ∑ y ∈ X₁, ν₁ y ≤ 1 → ∑ y ∈ X₂, ν₂ y ≤ 1 →
  (∀ x ∈ X₁, ((IsNormAbsSumLePred X₁ ν₁ θ x).ncard : ℝ) ≤ 5 * Real.log N / θ) ∧
  (∀ x ∈ X₂, ((IsNormAbsSumLePred X₂ ν₂ θ x).ncard : ℝ) ≤ 10 * Real.log N / θ) ∧
  ∀ σ c : ℂ, c ≠ 0 → (#((X₁.image (σ - ·)).filter fun a => a * c ∈ X₂ ∧
    ⌊Real.logb 2 ‖c‖⌋ ∉ Set.image2 (· - ·) (IsNormAbsSumLePred X₂ ν₂ θ (a * c)) (IsNormAbsSumLePred X₁ ν₁ θ (σ - a))) : ℝ) ≤
      36 ^ (15 * Real.log N / Real.log (1 / (2 * θ)))

def IsMatrixLinearExistsPred472 : Prop := ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ C₀ : ℝ, ∀ (K : Type) [Field K] [NumberField K] (A B C : Finset K)
  (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N →
  C₀ * (finrank ℚ K + 1) * Real.log (2 * finrank ℚ K + 2) ≤ Real.log N →
  (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) →
  (CoreArithmeticNs1810.ncard_eq_lem (A ×ˢ B ×ˢ C)).abelianHeightsDef_846 (fun ω => Quotient.mk (artin_galois_le_lem_16 K) ω.2.2) (fun ω => ω.1 * ω.2.2) ≤
    η / 70 * Real.log N

def IsMatrixLinearEqPred1262 : Prop := IsLogEqZeroPred → IsLogNcardNormNeZeroPred → IsMatrixLinearExistsPred472

namespace MatrixLinearStateNs
variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K)

def polynomial_rings_exists_lem_6 (n₀ : HeightOneSpectrum (𝓞 K) → ℤ) (h_step_hyp_54620 : Setoid K) : MatrixLinearStateNs K := ⟨A, n₀, ⊤, h_step_hyp_54620, Setoid.comap Prod.snd h_step_hyp_54620⟩

def IsAbelianHeightsMemPred8 (σ : MatrixLinearStateNs K) : Prop := ∀ a ∈ σ.A', ∀ a' ∈ σ.A', combinatoricsGraphDef_30 P σ.n a = combinatoricsGraphDef_30 P σ.n a' → a = a'

def IsAbelianHeightsLePred50 (σ : MatrixLinearStateNs K) (R₀ : ℕ) : Prop :=
  #σ.A' * #B * #C ≤ 2 * #((σ.A' ×ˢ B ×ˢ C).filter fun ω => σ.convexMeasureDef_866 C ω.1 ω.2.2 < R₀)

end MatrixLinearStateNs

def IsPrimeSpectrumDisjointExistsPred : Prop := IsLogEqZeroPred → ∀ (ε κ : ℝ) (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
  (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ₀ : MatrixLinearStateNs K), 0 < ε → 0 < κ → κ ≤ 1 / 2 →
  B.Nonempty → C.Nonempty → P.Nonempty → σ₀.CoreArithmeticModelNs P A C →
  ∃ L : Finset (MatrixLinearStateNs K), (∀ τ ∈ L, τ.CoreArithmeticModelNs P A C ∧ σ₀.n ≤ τ.n ∧ τ.lam ≤ σ₀.lam ∧ τ.mu ≤ σ₀.mu ∧ τ.F ≤ σ₀.F ∧
      (τ.IsAbelianHeightsExistsPred174 P A B C ε κ R₀ ∨ τ.IsAbelianHeightsMemPred8 P ∨ τ.IsAbelianHeightsLePred50 B C R₀)) ∧
    (L : Set (MatrixLinearStateNs K)).PairwiseDisjoint MatrixLinearStateNs.A' ∧ L.biUnion MatrixLinearStateNs.A' = σ₀.A' ∧
    σ₀.IsLogPrimeEqPred P B C - ε * σ₀.tensorLiouvilleDef_76 P B C - 4 * Real.log 2 / κ ≤ ∑ τ ∈ L, (#τ.A' / #σ₀.A' : ℝ) * τ.IsLogPrimeEqPred P B C

def Count2 : Prop := IsLogEqZeroPred → ∀ (η κ : ℝ) (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
  (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (N : ℕ) (n₀ : HeightOneSpectrum (𝓞 K) → ℤ)
  (h_step_hyp_54620 : Setoid K) (L : Finset (MatrixLinearStateNs K)),
  0 < η → η ≤ 1 → 0 < κ → κ ≤ 1 / 2 → 1 ≤ R₀ → A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A →
  (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N →
  Real.log (10 * R₀) ≤ η * Real.log N / 10 → 60 / (κ * η) ≤ Real.log N →
  (CoreArithmeticNs1810.ncard_eq_lem (A ×ˢ B ×ˢ C)).abelianHeightsDef_846 (fun ω => Quotient.mk h_step_hyp_54620 ω.2.2) (fun ω => ω.1 * ω.2.2) ≤
    η / 70 * Real.log N →
  (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) → (#(A * C) : ℝ) ≤ #A * #C * (N : ℝ) ^ (-η) →
  (∀ a ∈ A, ∀ a' ∈ A, combinatoricsGraphDef_30 P n₀ a = combinatoricsGraphDef_30 P n₀ a') →
  (∀ τ ∈ L, τ.CoreArithmeticModelNs P A C ∧ τ.mu ≤ h_step_hyp_54620 ∧ (τ.IsAbelianHeightsMemPred8 P ∨ τ.IsAbelianHeightsLePred50 B C R₀)) →
  (L : Set (MatrixLinearStateNs K)).PairwiseDisjoint MatrixLinearStateNs.A' → L.biUnion MatrixLinearStateNs.A' = A →
  (MatrixLinearStateNs.polynomial_rings_exists_lem_6 A n₀ h_step_hyp_54620).IsLogPrimeEqPred P B C - η / 70 * (MatrixLinearStateNs.polynomial_rings_exists_lem_6 A n₀ h_step_hyp_54620).tensorLiouvilleDef_76 P B C - 4 * Real.log 2 / κ ≤
    ∑ τ ∈ L, (#τ.A' / #A : ℝ) * τ.IsLogPrimeEqPred P B C → False

def IsPrimeSpectrumLogEqZeroPred : Prop := IsLogEqZeroPred → IsPrimeSpectrumDisjointExistsPred → Count2 → ∀ (η κ : ℝ) (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
  (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (N : ℕ) (h_step_hyp_54620 : Setoid K),
  0 < η → η ≤ 1 → 0 < κ → κ ≤ 1 / 2 → 1 ≤ R₀ → A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A →
  (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N → P.Nonempty → (∀ q ∉ P, ∀ x ∈ A ∪ C, nat_deg_exists_lem q x = 0) →
  Real.log (10 * R₀) ≤ η * Real.log N / 10 → 60 / (κ * η) ≤ Real.log N →
  (CoreArithmeticNs1810.ncard_eq_lem (A ×ˢ B ×ˢ C)).abelianHeightsDef_846 (fun ω => Quotient.mk h_step_hyp_54620 ω.2.2) (fun ω => ω.1 * ω.2.2) ≤
    η / 70 * Real.log N →
  (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) → (#(A * C) : ℝ) ≤ #A * #C * (N : ℝ) ^ (-η) →
  ∃ σ : MatrixLinearStateNs K, σ.mu ≤ h_step_hyp_54620 ∧ σ.IsAbelianHeightsExistsPred174 P A B C (η / 70) κ R₀

namespace MatrixLinearStateNs
variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (B C : Finset K) (σ : MatrixLinearStateNs K)

def IsPrimeSpectrumMemPred : Finset (HeightOneSpectrum (𝓞 K)) := P.filter fun q =>
  ¬ (∀ a ∈ σ.A', ∀ a' ∈ σ.A', σ.lam.r a a' → nat_deg_exists_lem q a = nat_deg_exists_lem q a') ∨ ¬ (∀ c ∈ C, ∀ c' ∈ C, σ.mu.r c c' → nat_deg_exists_lem q c = nat_deg_exists_lem q c')

def core_arithmetic_eq_lem_9530 (ω : K × K × K) : K × Quotient σ.lam × Quotient σ.mu :=
  (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)

def IsPrimeSpectrumAbsPrimeSpectrumLePred (q : HeightOneSpectrum (𝓞 K)) (Δ : ℕ) (m : K → ℤ) (K₁ κ₁ : ℝ) : Prop := 1 ≤ Δ ∧
  (∀ c ∈ C, ∀ c' ∈ C, σ.mu.r c c' → m c = m c') ∧
  (σ.schemes_curves_eq_lem_2 B C).sumDef_6 (fun ω => |(nat_deg_exists_lem q ω.2.2 : ℝ) - m ω.2.2|) ≤ K₁ * Δ ∧
  κ₁ ≤ ((σ.schemes_curves_eq_lem_2 B C).IsSumEqPred σ.core_arithmetic_eq_lem_9530).normDef_24 fun p => (Δ : ℤ) ≤ |nat_deg_exists_lem q p.1.2.2 - nat_deg_exists_lem q p.2.2.2|

def IsPrimeSpectrumLePred (q : HeightOneSpectrum (𝓞 K)) (Δ R₀ : ℕ) : ℝ :=
  ((σ.schemes_curves_eq_lem_2 B C).IsSumEqPred σ.core_arithmetic_eq_lem_9530).normDef_24 fun p => R₀ ≤ σ.convexMeasureDef_866 C p.1.1 p.1.2.2 ∧
    (p.1.2.2 = p.2.2.2 ∨ (Δ : ℤ) ≤ 3 * nat_deg_exists_lem q (p.2.2.2 / p.1.2.2 - 1))

end MatrixLinearStateNs

def IsPrimeSpectrumExistsPred10 : Prop := IsLogEqZeroPred → IsAbelianHeightsExistsPred276 → ∀ ε κ : ℝ, 0 < ε → ε ≤ 1 → 0 < κ → κ ≤ 1 / 2 →
  ∃ κ₁ K₁ : ℝ, 0 < κ₁ ∧ 0 < K₁ ∧ ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : MatrixLinearStateNs K), 1 ≤ R₀ → B.Nonempty → C.Nonempty →
    (0 : K) ∉ A → (0 : K) ∉ C → (∀ q ∉ P, ∀ x ∈ A ∪ C, nat_deg_exists_lem q x = 0) → σ.IsAbelianHeightsExistsPred174 P A B C ε κ R₀ →
    ∀ q ∈ σ.IsPrimeSpectrumMemPred P C, ∃ (Δ : ℕ) (m : K → ℤ), σ.IsPrimeSpectrumAbsPrimeSpectrumLePred B C q Δ m K₁ κ₁

def AbelianHeightsLawsNs6 : Prop := IsLogEqZeroPred → ExpStruct18 → ∀ ε κ κ₁ K₁ : ℝ, 0 < ε → ε ≤ 1 → 0 < κ → κ ≤ 1 / 2 → 0 < κ₁ →
  0 < K₁ → IsAbelianHeightsNePred8 ε κ → ∃ κ₃ : ℝ, 0 < κ₃ ∧ ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : MatrixLinearStateNs K), 1 ≤ R₀ → B.Nonempty → C.Nonempty →
    (0 : K) ∉ A → (0 : K) ∉ C → (∀ q ∉ P, ∀ x ∈ A ∪ C, nat_deg_exists_lem q x = 0) → σ.IsAbelianHeightsExistsPred174 P A B C ε κ R₀ →
    ∀ q ∈ σ.IsPrimeSpectrumMemPred P C, ∀ (Δ : ℕ) (m : K → ℤ), σ.IsPrimeSpectrumAbsPrimeSpectrumLePred B C q Δ m K₁ κ₁ → κ₃ ≤ σ.IsPrimeSpectrumLePred B C q Δ R₀

def IsPrimeSpectrumExistsPred : Prop := ∀ (ε κ κ₁ K₁ κ₃ : ℝ) (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
  (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : MatrixLinearStateNs K), 0 < κ → κ ≤ 1 / 2 → 1 ≤ R₀ →
  B.Nonempty → C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → (∀ q ∉ P, ∀ x ∈ A ∪ C, nat_deg_exists_lem q x = 0) → σ.mu ≤ artin_galois_le_lem_16 K →
  σ.IsAbelianHeightsExistsPred174 P A B C ε κ R₀ →
  (∀ q ∈ σ.IsPrimeSpectrumMemPred P C, ∃ (Δ : ℕ) (m : K → ℤ), σ.IsPrimeSpectrumAbsPrimeSpectrumLePred B C q Δ m K₁ κ₁ ∧ κ₃ ≤ σ.IsPrimeSpectrumLePred B C q Δ R₀) →
  MatrixLinearNs86 K κ₃ K₁ R₀

def IsPrimeSpectrumExistsPred8 : Prop := ∀ ε κ : ℝ, 0 < ε → ε ≤ 1 → 0 < κ → κ ≤ 1 / 2 →
  IsAbelianHeightsNePred8 ε κ → ∃ κ₃ K₁ : ℝ, 0 < κ₃ ∧ 0 < K₁ ∧ ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : MatrixLinearStateNs K), 1 ≤ R₀ → B.Nonempty → C.Nonempty →
    (0 : K) ∉ A → (0 : K) ∉ C → (∀ q ∉ P, ∀ x ∈ A ∪ C, nat_deg_exists_lem q x = 0) → σ.mu ≤ artin_galois_le_lem_16 K →
    σ.IsAbelianHeightsExistsPred174 P A B C ε κ R₀ → MatrixLinearNs86 K κ₃ K₁ R₀

def IsAbelianHeightsEqPred198 : Prop := IsLogEqZeroPred → IsAbelianHeightsExistsPred276 → ExpStruct18 → IsPrimeSpectrumExistsPred10 → AbelianHeightsLawsNs6 → IsPrimeSpectrumExistsPred → IsPrimeSpectrumExistsPred8

def Core : Prop := ∀ η : ℝ, 0 < η → ∃ κ K₁ : ℝ, 0 < κ ∧ 0 < K₁ ∧ ∀ r R₀ : ℕ, ∃ N₀ : ℕ,
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ∀ (A B C : Finset K) (N : ℕ), A.Nonempty → B.Nonempty →
    C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N → N₀ ≤ N →
    (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) → (#(A * C) : ℝ) ≤ #A * #C * (N : ℝ) ^ (-η) → MatrixLinearNs86 K κ K₁ R₀

def IsArtinGaloisEqPred580 : Prop := IsLogEqZeroPred → IsAbelianHeightsExistsPred50 → IsAbelianHeightsExistsPred276 → ExpStruct18 → IsMatrixLinearExistsPred472 → IsPrimeSpectrumLogEqZeroPred → IsPrimeSpectrumDisjointExistsPred → Count2 → IsPrimeSpectrumExistsPred8 →
  Core

def LogHeightFinrankLogStruct2 : Prop := ∀ (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) (c c' : K),
  c ≠ 0 → c' ≠ 0 → (∀ q ∉ S, nat_deg_exists_lem q c = nat_deg_exists_lem q c') → (∀ w : InfinitePlace K, w c' < 2 * w c) →
    affineHeight (c' / c) ≤ Real.log 2 + (∑ q ∈ S, |(nat_deg_exists_lem q c' : ℝ) - nat_deg_exists_lem q c| * logNorm q) / finrank ℚ K

def IsLogHeightFinrankNcardExistsPred : Prop := ∀ (r : ℕ) (H : ℝ), ∃ M : ℕ, ∀ (K : Type) [Field K] [NumberField K] (U : Finset K),
  finrank ℚ K ≤ r → (∀ x ∈ U, affineHeight x ≤ H) → #U ≤ M

def PolynomialRingsNs990 : Prop := ∀ e m : ℕ, ∃ D : ℕ, ∀ (K : Type) [Field K] [CharZero K] (U : Fin m → Finset K) (R : ℕ),
  1 ≤ R → (∀ j, R ≤ #(U j)) →
    (#((Fintype.piFinset U).filter fun u => Exceptional e u) : ℝ) * R ≤ D * #(Fintype.piFinset U)

def IsPrimeSpectrumLogHeightFinrankNeZeroPred (G : ℕ → ℕ) : Prop := ∀ g k : ℕ, 3 * k + 2 ≤ g → ∀ (K : Type) [Field K] [NumberField K],
  finrank ℚ K ≤ g → ∀ (s : K) (t : Fin k → K), s ≠ 0 → (∀ j, t j ≠ 0 ∧ t j ≠ 1) →
    ¬ Exceptional (G g) (fun o : Option (Fin k) => o.elim s t) →
    ∀ Q : Finset (HeightOneSpectrum (𝓞 K)), (∀ p ∉ Q, nat_deg_exists_lem p s = 0 ∧ ∀ j, nat_deg_exists_lem p (t j) = 0) →
      ∑ p ∈ Q, ∑ j, (max 0 (nat_deg_exists_lem p (t j - 1)) : ℝ) * logNorm p ≤ ∑ p ∈ Q, logNorm p +
        (logHeight₁ s + ∑ j, (logHeight₁ (t j) + 2 * logHeight₁ (t j - 1))) / (g + 1) +
        Real.log |(discr K : ℝ)| + G g

def IsAbelianHeightsEqPred234 : Prop := CombinatoricsGraphNs518 → ∀ G, Corollaries.WittSubspaceNs746.IsWittSubspacePropPred8 G → IsPrimeSpectrumLogHeightFinrankNeZeroPred G

def IsMatrixLinearLePred108 : Prop := ∀ r : ℕ, ∃ a b : ℝ, ∀ (K : Type) [Field K] [NumberField K] (k : ℕ) (u : Fin k → K) (T : ℝ),
  finrank ℚ K ≤ r → 0 ≤ T → IntermediateField.adjoin ℚ (Set.range u) = ⊤ → (∀ j, affineHeight (u j) ≤ T) →
    Real.log |(discr K : ℝ)| ≤ finrank ℚ K * (a * T + b)

def PolynomialRingsNs920 : Prop := ∀ (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] (φ : K' →+* K)
  (S : Finset (HeightOneSpectrum (𝓞 K))), (∀ x : K', affineHeight (φ x) = affineHeight x) ∧
  ∃ Q : Finset (HeightOneSpectrum (𝓞 K')), (∑ p ∈ Q, logNorm p) / finrank ℚ K' ≤ ∑ q ∈ S, logNorm q ∧
    (∀ x : K', (∑ q ∈ S, (max 0 (nat_deg_exists_lem q (φ x)) : ℝ) * logNorm q) / finrank ℚ K ≤
      (∑ p ∈ Q, (max 0 (nat_deg_exists_lem p x) : ℝ) * logNorm p) / finrank ℚ K') ∧
    ∀ x : K', x ≠ 0 → (∀ q ∉ S, nat_deg_exists_lem q (φ x) = 0) → ∀ p ∉ Q, nat_deg_exists_lem p x = 0

def AbelianHeightsStruct2 : Prop := ∀ (K : Type) [Field K] [NumberField K] (k : ℕ) (u : Fin k → K),
  ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (φ : K' →+* K) (u' : Fin k → K'),
    (∀ j, φ (u' j) = u j) ∧ IntermediateField.adjoin ℚ (Set.range u') = ⊤

def IsPrimeSpectrumFinrankSumExistsPred : Prop := ∀ r : ℕ, ∃ a : ℝ, ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ (e : ℕ) (C₁ : ℝ),
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ∀ (S : Finset (HeightOneSpectrum (𝓞 K)))
    (s : K) (u : Fin k → K) (T : ℝ), 0 ≤ T → s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
    (∀ q ∉ S, nat_deg_exists_lem q s = 0 ∧ ∀ j, nat_deg_exists_lem q (u j) = 0) → affineHeight s ≤ T → (∀ j, affineHeight (u j) ≤ T) →
    ¬ Exceptional e (fun o : Option (Fin k) => o.elim s u) →
      (∑ q ∈ S, ∑ j, (max 0 (nat_deg_exists_lem q (u j - 1)) : ℝ) * logNorm q) / finrank ℚ K ≤
        ∑ q ∈ S, logNorm q + a * T + ε * ∑ j, affineHeight (u j) + C₁

def IsAbelianHeightsEqPred130 : Prop := CombinatoricsGraphNs518 → IsMatrixLinearLePred108 → PolynomialRingsNs920 → AbelianHeightsStruct2 → ∀ G : ℕ → ℕ, IsPrimeSpectrumLogHeightFinrankNeZeroPred G → IsPrimeSpectrumFinrankSumExistsPred

def IsFinrankExistsPred34 : Prop := ∀ (r : ℕ) (κ K₁ : ℝ), 0 < κ → 0 < K₁ → ∃ R₀ : ℕ, 1 ≤ R₀ ∧
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ¬ MatrixLinearNs86 K κ K₁ R₀

def WittSubspaceNs1142 : Prop := LogHeightFinrankLogStruct2 → IsLogHeightFinrankNcardExistsPred → PolynomialRingsNs990 → IsPrimeSpectrumFinrankSumExistsPred → IsFinrankExistsPred34

def IsAbelianHeightsEqPred640 : Prop := SumProduct → IsFinrankExistsPred118

structure WittSubspaceNs1034 : Prop where
  core_arithmetic_le_lem_932 : IsLogEqZeroPred
  core_arithmetic_eq_lem_5002 : IsAbelianHeightsEqPred554
  core_arithmetic_eq_lem_23506 : IsAbelianHeightsEqPred500
  val_fld_1652 : IsAbelianHeightsEqPred424
  val_fld_4690 : IsAbelianHeightsEqPred330
  core_arithmetic_eq_lem_17788 : IsAbelianHeightsEqPred148
  combinatorics_graph_lt_lem_300 : IsLogNcardNormNeZeroPred
  matrix_linear_le_lem_1594 : IsMatrixLinearEqPred1262
  abelian_heights_eq_lem_348 : IsPrimeSpectrumDisjointExistsPred
  count : Count2
  abelian_heights_eq_lem_794 : IsPrimeSpectrumLogEqZeroPred
  val_fld_5746 : IsPrimeSpectrumExistsPred10
  val_fld_6722 : AbelianHeightsLawsNs6
  witt_subspace_eq_lem_98 : IsPrimeSpectrumExistsPred
  val_fld_6210 : IsAbelianHeightsEqPred198
  matrix_linear_eq_lem_11690 : IsArtinGaloisEqPred580
  witt_subspace_eq_lem_2580 : LogHeightFinrankLogStruct2
  core_arithmetic_eq_lem_9868 : IsLogHeightFinrankNcardExistsPred
  polynomial_rings_eq_lem_3772 : PolynomialRingsNs990
  mvpoly_poly_eq_lem_1682 : IsAbelianHeightsEqPred234
  discrNatDegAbsDef : IsMatrixLinearLePred108
  descend : PolynomialRingsNs920
  artin_galois_eq_lem_8776 : AbelianHeightsStruct2
  val_fld_2012 : IsAbelianHeightsEqPred130
  witt_subspace_eq_lem_2692 : WittSubspaceNs1142
  val_fld_1416 : IsAbelianHeightsEqPred640

theorem WittSubspaceNs1034.matrix_linear_prop_of_matrix_lem (s : WittSubspaceNs1034) : Core :=
  s.matrix_linear_eq_lem_11690 s.core_arithmetic_le_lem_932 (s.val_fld_1652 (s.core_arithmetic_eq_lem_5002 s.core_arithmetic_le_lem_932) (s.core_arithmetic_eq_lem_23506 s.core_arithmetic_le_lem_932))
    (s.val_fld_4690 s.core_arithmetic_le_lem_932) (s.core_arithmetic_eq_lem_17788 s.core_arithmetic_le_lem_932) (s.matrix_linear_le_lem_1594 s.core_arithmetic_le_lem_932 s.combinatorics_graph_lt_lem_300) s.abelian_heights_eq_lem_794
    s.abelian_heights_eq_lem_348 s.count
    (s.val_fld_6210 s.core_arithmetic_le_lem_932 (s.val_fld_4690 s.core_arithmetic_le_lem_932) (s.core_arithmetic_eq_lem_17788 s.core_arithmetic_le_lem_932) s.val_fld_5746 s.val_fld_6722 s.witt_subspace_eq_lem_98)

theorem WittSubspaceNs1034.abelian_heights_prop_lem_374 (s : WittSubspaceNs1034) (sizes : CombinatoricsGraphNs518) {G : ℕ → ℕ} (frame : Corollaries.WittSubspaceNs746.IsWittSubspacePropPred8 G) :
    IsFinrankExistsPred34 :=
  s.witt_subspace_eq_lem_2692 s.witt_subspace_eq_lem_2580 s.core_arithmetic_eq_lem_9868 s.polynomial_rings_eq_lem_3772
    (s.val_fld_2012 sizes s.discrNatDegAbsDef s.descend s.artin_galois_eq_lem_8776 G (s.mvpoly_poly_eq_lem_1682 sizes G frame))

theorem WittSubspaceNs1034.core_arithmetic_eq_lem_2052 (s : WittSubspaceNs1034) (sizes : CombinatoricsGraphNs518) {G : ℕ → ℕ} (frame : Corollaries.WittSubspaceNs746.IsWittSubspacePropPred8 G) :
    SumProduct ∧ IsFinrankExistsPred118 := by
  have sp : SumProduct := by
    intro d η hη
    obtain ⟨κ, K₁, hκ, hK₁, core⟩ := s.matrix_linear_prop_of_matrix_lem η hη
    obtain ⟨R₀, -, hR₀⟩ := s.abelian_heights_prop_lem_374 sizes frame d κ K₁ hκ hK₁
    obtain ⟨N₀, hN₀⟩ := core d R₀
    refine ⟨N₀, fun F _ _ hF A B C N hA hB hC h_step_hyp_23740 h_log_eq_hyp_24 hAN hBN h_det_le_hyp hN => ?_⟩
    by_contra h
    push_neg at h
    exact hR₀ F hF (hN₀ F hF A B C N hA hB hC h_step_hyp_23740 h_log_eq_hyp_24 hAN hBN h_det_le_hyp hN h.1 h.2)
  exact ⟨sp, s.val_fld_1416 sp⟩

end Corollaries.SumProduct
