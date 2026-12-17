import Proofs.NumberField.NumberFieldPlaceMvpoly36

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6557
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_349 aux_sym_5167.aux_sym_10058
  aux_sym_5167.aux_sym_10058.aux_sym_5681
open aux_sym_5167.V.aux_sym_309 (AuxNs2862)

def mvpolyMatrixDetDef_25 : Prop := ∀ (N n k a a' κ E : ℕ), 0 < n → ∀ G k' : ℕ,
  16 * (a + a' + κ + E + k + N + G + 4) ^ 3 ≤ k' →
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (AuxNs265 p)) (num : β → MvPolynomial α (AuxNs265 p)) (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ)
    (τ : auxDef_117 α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N → Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) → AuxNs2862 p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    ((E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k : ℕ) * t ≤ γ 0 → γ' ≤ γ 1 →
    ((E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k : ℕ) * t + (a' + G) * s ≤ γ 2 → ∀ x : auxDef_117 α β μ → AuxNs265 p,
      mvpolyPrimeDef_17 p n 3 k' x (mvpolyDef_41 den num e E mon) (auxDef_9153 u) (auxDef_303 a G) τ γ →
      (eval (fun l => x (.inl (.inl l))) den * (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0

def AuxNs2830 : Prop := AuxNs210 → mvpolyMatrixDetDef_25

end aux_sym_5167.AuxNs105.AuxNs6557
