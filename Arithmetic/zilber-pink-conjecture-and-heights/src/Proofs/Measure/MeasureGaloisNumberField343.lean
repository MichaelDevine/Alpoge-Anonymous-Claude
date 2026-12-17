module
public import Proofs.Measure.MeasurableMeasureGalois14
public import Proofs.Measure.MeasureGaloisNumberField273
public import Proofs.Galois.GaloisNumberFieldSum2
public import Proofs.Measure.MeasureIntegralGalois4
public import Proofs.ZMod.ZmodFinset3
public import Proofs.Galois.GaloisNumberFieldFinsetDefs2
public import Proofs.Measure.MeasurableExpNnreal2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

def distLogSqrtDef_2 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503), w.AuxNs3444 c sc g → ∀ (aux_sym_5829 : L ≃ₐ[ℚ] L),
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → AuxNs38 g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).AuxNs1162 (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)] (z : ℝ), (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) → z ≤ sc.T →
    ∀ (J : ∀ α, w.AuxNs3805 sc aux_sym_5829 (q α) (S α).aux_sym_3831) (R D ε : ℝ), w.AuxNs5885 J R D ε → 1 ≤ R → R ≤ sc.G →
      D ≤ sc.G → 0 ≤ ε → ε ≤ 1 →
    ∀ (Ω : σ → ℕ), (∀ α, 1 ≤ Ω α) → (∀ α, (Ω α : ℝ) * sc.T ^ c ≤ q α) →
    ∀ (Ps : Finset (aux_sym_360 L)), (∀ p ∈ Ps, ((p.1.P : ℕ) : ℝ) ≤ sc.T) →
    ∀ (π : aux_sym_360 L → 𝓞 L) (𝔫 : aux_sym_360 L → Ideal (𝓞 L)), (∀ p ∈ Ps, p.1.ι (π p) = 0 ∧ π p ≠ 0 ∧
      NumberField.house ((π p : 𝓞 L) : L) ≤ sc.T ∧ NumberField.house ((π p : L)⁻¹) ≤ sc.T ∧ 𝔫 p ≠ ⊥ ∧
      𝔫 p ≤ Ideal.span {π p} ∧
      ∀ α, sc.T ^ c * ((Ideal.absNorm (𝔫 p) : ℝ)) ^ ((1 : ℝ) / Fintype.card w.D) ≤ Ω α) →
    ∀ (s : σ → aux_sym_360 L → ℝ) (aux_sym_3442 : aux_sym_360 L → ℝ),
      (∀ α p, s α p = 0 ∨ g.β / sc.T ≤ s α p ∧ s α p ≤ g.β * sc.T) → (∀ α p, s α p ≤ aux_sym_3442 p) →
      (∀ p, 0 ≤ aux_sym_3442 p) →
    ∀ (N : ℕ), sc.T ^ c ≤ N → (N : ℝ) ≤ g.β →
    ∀ (h_step_2921 : σ → Type) [∀ α, Fintype (h_step_2921 α)] [∀ α, Nonempty (h_step_2921 α)] [∀ α, DecidableEq (h_step_2921 α)],
      (∀ α, Real.log (Fintype.card (h_step_2921 α)) ≤ z) →
    ∀ (X : ∀ k : σ × Fin N, aux_sym_1797 → aux_sym_8728 w.D (q k.1)) (Rx : ∀ k : σ × Fin N, aux_sym_1797 → h_step_2921 k.1),
      AuxNs2909 (fun o k => (X k o, Rx k o)) →
    ∀ ν : w.AuxNs3, ν.supp = Ps →
      (∀ p ∈ Ps, ν.n p = (w.aux_sym_195 p).aux_sym_344 (aux_sym_4518 Finset.univ fun k : σ × Fin N =>
        (s k.1 p).toNNReal • aux_sym_9505 w.W
          (fun o => (Ideal.Quotient.mk (𝔫 p) (w.algHomDef_175 aux_sym_5829 (X k) o), auxDef_12181 (Ω k.1) (X k o), Rx k o)))) →
    ∃ y : w.W.M.F, w.IsRat y ((N * R * sc.T) ^ c) (N * D + (N * R * sc.T) ^ c) ∧
      dist y (w.nnrealFinsetDef (fun k : σ × Fin N => J k.1) X) ≤
        4 * w.aux_sym_9065 * (ε + 1 / sc.T) * Real.sqrt (Fintype.card σ * N) ∧
      w.aux_sym_7532 ν y ≤ N * (D - ∑ p ∈ Ps, w.logCardDef_9 p * ∑ α, ((S α).aux_sym_5421 (hi α) (s α p) (p.1.P : ℕ) - g.β / sc.T -
          400 * w.aux_sym_9065 * ε * aux_sym_3442 p * Real.sqrt z)) + (N * R * sc.T * Real.log (g.β * sc.G)) ^ c

def zmodDistExpDef (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503), w.AuxNs3444 c sc g →
    ∀ (p : aux_sym_360 L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁),
      (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ sc.T →
    ∀ (τ : L ≃ₐ[ℚ] L) (S : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → AuxNs38 g), (∀ α i, (S α).φ i = 1) →
      (∀ α i, (S α).f i ≤ sc.n) →
    ∀ (l Lw : ℕ), (∀ i, l ≤ i → i < l + Lw → (S (none, τ)).f i = (S (some (.inr j), τ)).f i + 1) →
      (∀ i, (i < l ∨ l + Lw ≤ i) → (S (none, τ)).f i = (S (some (.inr j), τ)).f i) →
      Real.exp (Lw * g.η) ≤ (p.1.P : ℕ) * (1 - 1 / sc.T) →
      (∀ τ', τ' ≠ τ → ∀ i, (S (none, τ')).f i = (S (some (.inr j), τ')).f i) →
    ∀ (N : ℕ) [NeZero N] (h_step_41925 h_step_39495 : Type) [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495]
      (X : aux_sym_1797 → aux_sym_8728 w.D N) (T₀ : aux_sym_1797 → h_step_41925) (T₁ : aux_sym_1797 → h_step_39495),
      (Fintype.card h_step_41925 : ℝ) ≤ Real.exp sc.T → (Fintype.card h_step_39495 : ℝ) ≤ Real.exp sc.T →
      AuxNs2909 (fun o => (X o, T₀ o, T₁ o)) →
    ∀ (aux_sym_4014 : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)] (U : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)),
      (∀ γ, AuxNs2909 (U γ)) → (∀ a, auxDef_10189 (U (.inl a)) T₀) → (∀ b, auxDef_10189 (U (.inr b)) T₁) →
      (∀ γ, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ aux_sym_4014 γ ∧ (Fintype.card w.D : ℝ) * Real.log (aux_sym_4014 γ) ≤ sc.T) →
      (∀ P ∈ sc.ω.S, ∃ E : (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n),
        w.algHomZmodDef_5 P sc.n (sc.τ / 4) E (fun γ => w.algHomDef_175 1 (U γ))) →
      (aux_sym_4014 (.inr j) : ℝ) * sc.T ^ c ≤ N → (Fintype.card w.D : ℝ) * Real.log N ≤ sc.T →
    ∀ (u u' : 𝓞 L), p.1.ι (τ • u) = 0 → p.1.ι (τ • u') = 0 →
      Real.log (1 + NumberField.house (u : L)) ≤ sc.T → Real.log (1 + NumberField.house (u' : L)) ≤ sc.T →
    ∀ (V₀ V₀' : aux_sym_1797 → 𝓞 L), Loc V₀ → Loc V₀' →
      aux_sym_297 (fun o => V₀ o ≠ w.algHomDef_175 1 X o + u * w.algHomDef_175 1 (U (.inr j)) o) ≤ sc.τ / 4 →
      aux_sym_297 (fun o => V₀' o ≠ w.algHomDef_175 1 X o + u' * w.algHomDef_175 1 (U (.inr j)) o) ≤ sc.τ / 4 →
    ∀ x x' : w.W.M.F,
      w.AuxNs6522 sc (fun i => (S i).aux_sym_3831) (fun α => α.elim V₀ fun γ => w.algHomDef_175 1 (U γ)) x →
      w.AuxNs6522 sc (fun i => (S i).aux_sym_3831) (fun α => α.elim V₀' fun γ => w.algHomDef_175 1 (U γ)) x' →
      dist ((w.aux_sym_195 p).aux_sym_344 (g.β.toNNReal • x)) ((w.aux_sym_195 p).aux_sym_344 (g.β.toNNReal • x')) ≤ g.β / sc.T

def galoisNumberFieldAlgHomDef_7 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503), w.AuxNs3444 c sc g → sc.T⁻¹ ≤ g.η →
    ∀ (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ], (Fintype.card κ : ℝ) ≤ sc.T →
    ∀ (iA aux_sym_6470 : κ → ℕ), (∀ α, iA α ≤ aux_sym_6470 α ∧ aux_sym_6470 α ≤ g.K) →
    ∀ (S : κ → AuxNs38 g), (∀ α i, (S α).φ i = 1) → (∀ α i, (S α).f i ≤ sc.n) →
      (∀ α i, iA α ≤ i → (S α).f i = 0) →
    ∀ (q : κ → ℕ) [∀ α, NeZero (q α)], (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ q α) →
    ∀ (J : ∀ α, w.AuxNs3532 sc (q α) (fun τ' => (algHomDef_44 σ (g.aux_sym_4361 (iA α) (aux_sym_6470 α)) (S α) τ').aux_sym_3831)),
    ∀ (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)],
      (∀ α, Real.log (Fintype.card (Θ α)) ≤ sc.T) →
    ∀ (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (V : ∀ α, aux_sym_1797 → Θ α), AuxNs2909 (fun o α => (X α o, V α o)) →
    ∀ (Ps : Finset (aux_sym_360 L)), (∀ p ∈ Ps, (∀ a : 𝓞 L, p.1.ι (σ • a) = p.1.ι a ^ (p.1.P : ℕ)) ∧
      w.aux_sym_9065 < ((p.1.P : ℕ) : ℝ) ∧ (((p.1.P : ℕ) : ℝ)) ^ Fintype.card w.D ≤ sc.T ∧
      ∀ α, 16 * Real.exp ((aux_sym_6470 α - iA α : ℝ) * g.η) ≤ (p.1.P : ℕ)) →
    ∀ (s : κ → aux_sym_360 L → ℝ), (∀ α p, 0 ≤ s α p ∧ s α p ≤ g.β * sc.T) →
    ∃ (aux_sym_2771 : Type) (_ : Fintype aux_sym_2771) (_ : DecidableEq aux_sym_2771) (Z : aux_sym_1797 → aux_sym_2771) (aux_sym_4990 : w.W.M.F),
      AuxNs2909 (fun o => ((fun α => (X α o, V α o)), Z o)) ∧ AuxNs3846 aux_sym_4990 ∧ aux_sym_34 Z aux_sym_4990 ∧ aux_sym_2804 aux_sym_4990 ≤ sc.T ^ 4 ∧
      w.aux_sym_49 aux_sym_4990 (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ 20)⁻¹ ∧
      ∀ p ∈ Ps, (w.aux_sym_195 p).b ((w.algHomNnrealFinsetDef J X ⊞₂ aux_sym_4990) ⊞₂ aux_sym_9505 w.W (fun o α => V α o))
          ((w.aux_sym_195 p).aux_sym_344 (aux_sym_4646 w.W (fun α o => (p.1.ι (w.algHomDef_175 1 (X α) o), V α o))
            (fun α => (s α p).toNNReal))) ≤
        ∑ α, (s α p * (Real.log (p.1.P : ℕ) + Real.log (Fintype.card (Θ α)) + 3 * g.η) +
          200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) + g.β / sc.T

def auxDef_13446 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  galoisNumberFieldDef_2 L → expNnrealDef_4 L → measurableExpLogDef L → distLogSqrtDef_2 L → zmodDistExpDef L → galoisNumberFieldAlgHomDef_7 L →
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → primeEventuallyFilterDef_3 (idealAlgHomPrimeDef L) (primeDef_167 L) δ

end aux_sym_9833.Field.AuxNs305
