module

public import Proofs.Integration.IntegralZmodPrime3
public import Proofs.ZMod.ZmodPrimeNnreal47
public import Proofs.Matrix.MatrixNnreal
import Proofs.Measure.MeasureIntegrableIntegralLe84
import Proofs.Metric.ZmodDistLogEq9
import Proofs.Matrix.MatrixZmodPrimeEq33

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033

variable (w : AuxNs1686) {ω : AuxNs26} {n : ℕ} {T aux_sym_1872 lo hi h_step_47293 τ h_step_25573 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ℤ) (c : Fin k → ℤ) (D : aux_sym_10033.AuxStruct29 w.A.M k)

def aux_sym_6032 (aux_sym_1872 T τ e₁ : ℝ) (card k : ℕ) : ℝ :=
  cardDef_67 aux_sym_1872 T τ card k + 100 * k ^ 2 * (e₁ + 3) * aux_sym_1872 * T + 10 * aux_sym_1872 ^ 2 * T + 1

def auxDef_4286 (aux_sym_1872 T : ℝ) : ℕ := ⌈aux_sym_1872 ^ 2 * T ^ 2⌉₊

theorem card_option_le_of_zmod_lem_6 (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, AuxNs5949 n (b α))
    (aux_sym_4053 : 100 ≤ aux_sym_1872) (aux_sym_6184 : ∀ α m μ, (b α m μ : ℝ) ≤ aux_sym_1872) (he₁ : e₁ ≤ aux_sym_1872)
    (aux_sym_1093 : aux_sym_1872 ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < h_step_47293)
    (aux_sym_9839 : ∀ P ∈ ω.S, h_step_47293 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (aux_sym_3898 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ aux_sym_1872) (hV : ∀ α, Loc (V α))
    (aux_sym_1020 : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs1163 τ E V)
    (hτ : 0 ≤ τ) (aux_sym_8195 : τ ≤ h_step_25573) (aux_sym_959 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * h_step_25573 ≤ 1 / 2)
    (hc : Function.Injective c) (aux_sym_5417 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (aux_sym_10702 : ω.AuxNs6603 ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = aux_sym_3825 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.AuxNs1526 (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (aux_sym_9320 : ∀ v, ω.AuxNs6603 ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs1163 τ E V →
      dist (w.A.auxDef_6224 P (D.z v)) (w.aux_decl_413 P n b (zmodDef_11 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ) :
    0 ≤ nnrealSumDef_18 n b ∧ √(nnrealSumDef_18 n b) ≤ aux_sym_1872 * T ∧ (∀ v, aux_sym_2804 (D.z v) ≤ √(nnrealSumDef_18 n b) + e₁) ∧
    (k : ℝ) ^ 2 * nnrealSumDef_18 n b - 2 * k * integralNnrealFinsetDef_2 n (b none) (b (some (.inr j))) -
        aux_sym_6032 aux_sym_1872 T h_step_25573 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤ aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ^ 2 ∧
    ∀ aux_sym_8534 : aux_sym_788, aux_sym_2804 (aux_sym_8534.top w.A.toAuxStruct53) ^ 2 ≤ 3 * T → ∀ v,
      -(nnrealSumDef_11 n (fun b' : σ₁ => b (some (.inr b'))) + (integralNnrealFinsetDef_3 n (b none) +
        nnrealSumDef_11 n (fun a : σ₀ => b (some (.inl a))))) - 10 * (e₁ + 3) * T ≤
        aux_sym_6129 (D.z v) (aux_sym_8534.aux_sym_191 w.A.toAuxStruct53) := by
  have h1 := AuxNs4942.le_of_zmod_dist_lem_13 w j b V c D hT hn hcard hb aux_sym_4053 aux_sym_6184 he₁ aux_sym_1093 hsupp aux_sym_9839 hint hk aux_sym_3898 hlo hlh hhi hV aux_sym_1020 hτ aux_sym_8195 aux_sym_959 hc aux_sym_5417 aux_sym_10702 hg hR hfin hD aux_sym_9320 hε hΛ
  exact ⟨h1.1, h1.2.1, h1.2.2, AuxNs4942.card_option_le_of_zmod_lem w j b V c D hT hn hcard hb aux_sym_4053 aux_sym_6184 he₁ aux_sym_1093 hsupp aux_sym_9839 hint hk aux_sym_3898 hlo hlh hhi hV aux_sym_1020 hτ aux_sym_8195 aux_sym_959 hc aux_sym_5417 aux_sym_10702 hg hR hfin hD aux_sym_9320 hε hΛ,
    AuxNs4942.le_of_zmod_dist_lem_4 w j b V c D hT hn hcard hb aux_sym_4053 aux_sym_6184 he₁ aux_sym_1093 hsupp aux_sym_9839 hint hk aux_sym_3898 hlo hlh hhi hV aux_sym_1020 hτ aux_sym_8195 aux_sym_959 hc aux_sym_5417 aux_sym_10702 hg hR hfin hD aux_sym_9320 hε hΛ⟩

end aux_sym_9833
