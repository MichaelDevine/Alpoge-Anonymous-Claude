module
public import Proofs.Measure.MeasureGaloisNumberField309
public import Proofs.Measure.MeasureGaloisNumberFieldDefs12
public import Proofs.Measure.MeasurableMeasureZmod67

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

def expLogDef_2 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : AuxNs1686 L) (β : L ≃ₐ[ℚ] L) (T : ℝ), 2 ≤ T → w.aux_sym_9065 ≤ T →
    ∀ (n j : ℕ) (lam lo hi Y : ℝ) (Y₀ : ℕ) (ω : AuxNs26) (q : ℕ) [NeZero q],
    (n : ℝ) ≤ T → j ≤ n → T ^ c ≤ lam → 0.96 * lam < lo → lo < hi → hi < 1.09 * lam →
    ω.AuxNs381 (lam ^ c) Y → w.AuxNs1736 ω Y₀ (T ^ c)⁻¹ → Real.log Y ≤ T → lam ^ c ≤ ω.Λ → Y ^ n * lam ^ c ≤ q →
    (q : ℝ) ≤ Real.exp T →
    Nonempty (w.AuxStruct96 ω β q n (aux_sym_55 j (Set.Ioc lo hi)) (T ^ c) (lam * T ^ c) T⁻¹ (T ^ 4)⁻¹ T⁻¹)

def expNnrealDef_4 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∀ c₁ : ℕ, ∃ c : ℕ, ∀ (w : AuxNs1686 L) (β : L ≃ₐ[ℚ] L) (sc : AuxStruct286) (g : aux_sym_6503), w.AuxNs5751 c sc g sc.T →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], AuxNs5949 sc.n a → g.AuxNs4445 a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T →
      Nonempty (w.AuxStruct96 sc.ω β q sc.n a (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ c₁)⁻¹ (sc.T ^ (4 * c₁ + 4))⁻¹
        (sc.T ^ c₁)⁻¹)

def measurableExpLogDef (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c c' : ℕ, 1 ≤ c ∧ ∀ (w : AuxNs1686 L) (m : ℕ) (ℓ : ℝ) (sc sc₁ : AuxStruct286) (g : aux_sym_6503) (Lp : ℕ),
    c' ≤ m → 2 ≤ ℓ → sc.n = 2 * m → sc₁.n = 1 → sc₁.ω = sc.ω → sc₁.T = sc.T → sc₁.e = sc.e → sc₁.τ = sc.τ →
    sc₁.G = sc.G → sc₁.lo = sc.lo → sc₁.Y = sc.Y → sc.Y ≤ 4 * sc.lo → w.AuxNs3444 c' sc g → w.aux_sym_9065 ≤ ℓ →
    Real.log sc.Y ≤ ℓ → ℓ ≤ m → ℓ ^ c ≤ m → g.η ≤ ((m : ℝ) ^ c')⁻¹ →
    let vr := Real.exp (Lp * g.η)
    let j₀ := g.β * vr
    let wd := j₀ * (m : ℝ) ^ c
    let M := m * wd
    let a := (m : ℝ) ^ 2 * wd
    (m : ℝ) ^ c' ≤ vr → 4 * a ≤ g.β * Real.exp (g.K * g.η) → (m : ℝ) ^ c' ≤ sc.T →
    ∃ (k : ℕ) (r : Fin k → ℝ) (aux_sym_8806 : Fin k → AuxStruct14 g Lp) (iA aux_sym_6470 : Fin k → ℕ) (F : Fin k → ℝ → ℝ) (aux_sym_6518 : ℝ),
      0 < k ∧ (k : ℝ) ≤ (m : ℝ) ^ c' ∧ (m : ℝ) / ℓ ^ c ≤ aux_sym_6518 ∧ aux_sym_6518 ≤ m ∧
      (∀ α, 1 / 2 ≤ r α ∧ r α ≤ 2 ∧ (aux_sym_8806 α).n ≤ 2 * m ∧ Lp ≤ iA α ∧ iA α ≤ aux_sym_6470 α ∧ aux_sym_6470 α ≤ g.K) ∧
      (∀ α, r α * a = g.β * Real.exp (aux_sym_6470 α * g.η)) ∧
      (∀ α i, iA α ≤ i → i < aux_sym_6470 α → (aux_sym_8806 α).aux_sym_8806 i = 1) ∧ (∀ α i, aux_sym_6470 α ≤ i → (aux_sym_8806 α).aux_sym_8806 i = 0) ∧
      (∀ α, M / c ≤ g.β * Real.exp (iA α * g.η) ∧ g.β * Real.exp (iA α * g.η) ≤ c * M) ∧
      (∀ α, Measurable (F α)) ∧
      (∀ α μ, j₀ ≤ μ → 0 ≤ F α μ ∧ F α μ ≤ min (m : ℝ) (c * M / μ)) ∧
      (∀ α μ μ', j₀ ≤ μ → μ ≤ μ' → F α μ' ≤ F α μ + 10) ∧
      (∀ α μ μ', j₀ ≤ μ → μ ≤ μ' → μ * F α μ ≤ μ' * F α μ') ∧
      (∀ α μ, j₀ ≤ μ → μ ≤ r α * a → F α μ ≤ (aux_sym_8806 α).finsetIndicatorSumDef μ) ∧
      (∀ μ, 2 * j₀ ≤ μ →
        (∑ α, r α) * aux_sym_6518 * auxDef_2503 (μ / wd) - k * ℓ ^ c ≤ ∑ α, r α * F α (r α * μ) ∧
        ∑ α, r α * (aux_sym_8806 α).finsetIndicatorSumDef (r α * μ) ≤ (∑ α, r α) * aux_sym_6518 * auxDef_2503 (μ / wd) + k * ℓ ^ c) ∧
      ∑ α, r α * (aux_sym_8806 α).n ≤ 4 * (∑ α, r α) * aux_sym_6518 + k * ℓ ^ c ∧
      ∀ (h_step_42040 h_step_26419 : L ≃ₐ[ℚ] L) (aux_sym_9753 : ℕ) [NeZero aux_sym_9753] (aux_sym_5088 : ℕ → ℕ),
        sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ aux_sym_9753 → Real.log aux_sym_9753 ≤ m * ℓ ^ 2 →
        (∀ α, sc.Y * (g.β * sc.T) ^ c' ≤ aux_sym_5088 (aux_sym_8806 α).n + 1 ∧ aux_sym_5088 (aux_sym_8806 α).n + 1 ≤ aux_sym_9753 ∧
          Real.exp (ℓ ^ c) ≤ aux_sym_5088 (aux_sym_8806 α).n + 1) →
        ∀ (aux_sym_4873 : ∀ α, w.AuxNs3805 sc₁ h_step_42040 (aux_sym_5088 (aux_sym_8806 α).n + 1) (g.nnrealFinsetIndicatorDef_9 (iA α) (aux_sym_6470 α)))
          (JB : ∀ α, w.AuxNs3805 sc h_step_26419 aux_sym_9753 ((aux_sym_8806 α).nnrealFinsetIndicatorDef (iA α))),
          w.AuxNs5885 aux_sym_4873 ((m : ℝ) ^ c') (∑ α, r α * a * Real.log (aux_sym_5088 (aux_sym_8806 α).n + 1) + k * a * ℓ ^ c) ((m : ℝ) ^ 2)⁻¹ ∧
          w.AuxNs5885 JB ((m : ℝ) ^ c') (k * m * M * ℓ ^ c) ((m : ℝ) ^ 2)⁻¹

end aux_sym_9833.Field.AuxNs305
