module
public import Proofs.Measure.MeasureGaloisNumberField347
public import Proofs.Matrix.MatrixIdealRingHomDefs
public import Proofs.Metric.ZmodDistLog13

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def integralAlgHomNnrealDef {σ₀ σ₁ : Type} (n : ℕ) (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (j : σ₁)
    (aux_sym_5829 : L ≃ₐ[ℚ] L) (A₀ : Finset (σ₀ ⊕ σ₁)) (t : ℝ) : ℝ :=
  t * ∑ τ' : L ≃ₐ[ℚ] L, integralNnrealFinsetDef_3 n (b (some (.inr j), τ')) +
    ∑ m ∈ Finset.range n, (∫ μ in Set.Ioi (0 : ℝ),
      ((b (none, aux_sym_5829) m μ : ℝ) - b (some (.inr j), aux_sym_5829) m μ) * min t μ / μ) +
    t * ∑ γ ∈ A₀, ∑ τ' : L ≃ₐ[ℚ] L, integralNnrealFinsetDef_3 n (b (some γ, τ'))

open Classical in
structure AlgHomZmodDistStruct (w : AuxNs1686 L) (ω : AuxNs26) (n : ℕ) (T aux_sym_1872 h_step_47293 τ h_step_25573 ε e₁ R B : ℝ) {σ₀ σ₁ : Type} [Fintype σ₀]
    [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (aux_sym_5829 : L ≃ₐ[ℚ] L)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (k : ℕ) (V : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → 𝓞 L)
    (cN : Fin k → ℤ) (D : aux_sym_10033.AuxStruct29 w.W.M k) : Prop where
  hT : 100 ≤ T
  hn : ∀ P ∈ ω.S, n * Real.log P ≤ T
  hcard : (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ T
  hb : ∀ i, AuxNs5949 n (b i)
  aux_sym_4053 : 100 ≤ aux_sym_1872
  aux_sym_6184 : ∀ i m μ, (b i m μ : ℝ) ≤ aux_sym_1872
  he₁ : e₁ ≤ aux_sym_1872
  aux_sym_1093 : aux_sym_1872 ^ 2 * T ^ 2 + 1 ≤ R
  hsupp : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < h_step_47293
  aux_sym_9839 : ∀ P ∈ ω.S, h_step_47293 ≤ (P : ℝ)
  hint : ∀ m μ, b (some (.inr j), aux_sym_5829) m μ ≤ b (none, aux_sym_5829) m μ ∧
    b (none, aux_sym_5829) (m + 1) μ ≤ b (some (.inr j), aux_sym_5829) m μ
  hk : 3 ≤ k
  aux_sym_3898 : ∀ m μ, (b (none, aux_sym_5829) m μ : ℝ) - b (some (.inr j), aux_sym_5829) m μ ≠ 0 → μ ≤ aux_sym_1872 ∧
    2 * μ / k ≤ (b (none, aux_sym_5829) m μ : ℝ) - b (some (.inr j), aux_sym_5829) m μ ∧
    (b (none, aux_sym_5829) m μ : ℝ) - b (some (.inr j), aux_sym_5829) m μ ≤ μ
  heq : ∀ τ', τ' ≠ aux_sym_5829 → b (none, τ') = b (some (.inr j), τ')
  hV : ∀ α, Loc (V α)
  hω : w.AuxStruct101 ω
  aux_sym_10160 : w.aux_sym_9065 ≤ T
  aux_sym_1020 : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n), w.algHomZmodDef_5 P n τ E V
  hτ : 0 ≤ τ
  aux_sym_8195 : τ ≤ h_step_25573
  aux_sym_959 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * h_step_25573 ≤ 1 / 2
  hc : Function.Injective cN
  hneg : ∀ v, -((k : ℤ) + 2) ≤ cN v ∧ cN v ≤ -1
  aux_sym_5417 : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T ^ 2
  aux_sym_10702 : ω.AuxNs6603 ε fun P => Function.Injective fun v => (cN v : ZMod P)
  hg : ∀ v, D.g v = toF (auxDef_653 ((cN v : ℤ) : 𝓞 L))
  hR : ∀ v, (D.R v : ℝ) ≤ R
  hfin : ∀ v, w.AuxNs1526 (D.z v)
  hD : ∀ v, w.aux_decl_136 (D.z v) ≤ B
  aux_sym_9320 : ∀ v, ω.AuxNs6603 ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n),
    w.algHomZmodDef_5 P n τ E V →
    dist (w.aux_sym_27 P (D.z v)) (w.aux_sym_345.aux_decl_413 P n b
      (zmodDef_11 E (none, aux_sym_5829) (some (.inr j), aux_sym_5829) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁
  hε : (k + 2) * ε ≤ 1 / 2
  hΛ : ((k + 2) * (R + B + T + 100)) ^ 90 ≤ ω.Λ

end aux_sym_9833.Field.AuxNs305
