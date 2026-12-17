module
public import Proofs.Measure.MeasureZmodDistDefs4
public import Proofs.Measure.MeasureIntegralPrime4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

def aux_sym_6503.AuxNs4445 (g : aux_sym_6503) (a : ℕ → ℝ → ℝ≥0) : Prop :=
  (∀ m, ∀ i < g.K, ∀ μ ∈ g.aux_sym_2084 i, ∀ μ' ∈ g.aux_sym_2084 i, a m μ = a m μ') ∧
    ∀ m μ, (∀ i < g.K, μ ∉ g.aux_sym_2084 i) → a m μ = 0

def AuxNs38.aux_sym_5421 {g : aux_sym_6503} (S : AuxNs38 g) (hi s : ℝ) (P : ℕ) : ℝ :=
  ∑ i ∈ (Finset.range g.K).filter (fun i : ℕ => 3 * hi / P ≤ g.β * Real.exp ((i : ℝ) * g.η)),
    g.η * S.φ i * min (S.f i * (g.β * Real.exp ((i : ℝ) * g.η))) s

def expLogDef_2 : Prop :=
  ∃ c : ℕ, ∀ (w : AuxNs1686) (T : ℝ), 2 ≤ T → ∀ (n j : ℕ) (lam lo hi Y : ℝ) (Y₀ : ℕ) (ω : AuxNs26) (q : ℕ) [NeZero q],
    (n : ℝ) ≤ T → j ≤ n → T ^ c ≤ lam → 0.96 * lam < lo → lo < hi → hi < 1.09 * lam →
    ω.AuxNs381 (lam ^ c) Y → ω.AuxNs397 Y₀ (T ^ c)⁻¹ → Real.log Y ≤ T → lam ^ c ≤ ω.Λ → Y ^ n * lam ^ c ≤ q →
    (q : ℝ) ≤ Real.exp T →
    Nonempty (w.AuxStruct96 ω q n (aux_sym_55 j (Set.Ioc lo hi)) (T ^ c) (lam * T ^ c) T⁻¹ (T ^ 4)⁻¹ T⁻¹)

def expNnrealDef_4 : Prop :=
  ∀ c₁ : ℕ, ∃ c : ℕ, ∀ (w : AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_4585 c sc g sc.T →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], AuxNs5949 sc.n a → g.AuxNs4445 a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T →
      Nonempty (w.AuxStruct96 sc.ω q sc.n a (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ c₁)⁻¹ (sc.T ^ (4 * c₁ + 4))⁻¹
        (sc.T ^ c₁)⁻¹)

def distLogSqrtDef_2 : Prop :=
  ∃ c : ℕ, ∀ (w : AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → AuxNs38 g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).AuxNs1162 (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)] (z : ℝ), (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, Real.log (q α) ≤ z) → z ≤ sc.T →
    ∀ (J : ∀ α, w.AuxNs3805 sc (q α) (S α).aux_sym_3831) (R D ε : ℝ), w.AuxNs5885 J R D ε → 1 ≤ R → R ≤ sc.G → D ≤ sc.G → 0 ≤ ε → ε ≤ 1 →
    ∀ (Ω : σ → ℕ), (∀ α, 1 ≤ Ω α) → (∀ α, sc.T ^ c ≤ Ω α) → (∀ α, (Ω α : ℝ) * sc.T ^ c ≤ q α) →
    ∀ (Ps : Finset Nat.Primes), (∀ P ∈ Ps, (P : ℝ) ≤ sc.T) →
    ∀ (s : σ → Nat.Primes → ℝ) (aux_sym_3442 : Nat.Primes → ℝ),
      (∀ α P, s α P = 0 ∨ g.β / sc.T ≤ s α P ∧ s α P ≤ g.β * sc.T) → (∀ α P, s α P ≤ aux_sym_3442 P) → (∀ P, 0 ≤ aux_sym_3442 P) →
    ∀ (N : ℕ), sc.T ^ c ≤ N → (N : ℝ) ≤ g.β →
    ∀ (v : σ → ℕ) [∀ α, NeZero (v α)], (∀ α, Real.log (v α) ≤ z) →
    ∀ (X : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1)) (Rx : ∀ k : σ × Fin N, aux_sym_1797 → Fin (v k.1)),
      AuxNs2909 (fun ω k => (X k ω, Rx k ω)) →
    ∀ ν : aux_sym_279.AuxNs3 w.A, ν.supp = Ps →
      (∀ P ∈ Ps, ν.n P = (w.A.pl P).aux_sym_344 (aux_sym_4518 Finset.univ fun k : σ × Fin N =>
        (s k.1 P).toNNReal • aux_sym_9505 w.A.toAuxStruct53
          (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1, Rx k ω)))) →
    ∃ y : w.A.M.F, IsRat w.d y ((N * R * sc.T) ^ c) (N * D + (N * R * sc.T) ^ c) ∧
      dist y (w.nnrealFinsetDef (fun k : σ × Fin N => J k.1) X) ≤ 2 * (ε + 1 / sc.T) * Real.sqrt (Fintype.card σ * N) ∧
      w.d.aux_sym_7532 ν y ≤ N * (D - ∑ P ∈ Ps, Real.log P * ∑ α, ((S α).aux_sym_5421 (hi α) (s α P) P - g.β / sc.T -
          100 * ε * aux_sym_3442 P * Real.sqrt z)) + (N * R * sc.T * Real.log (g.β * sc.G)) ^ c

def zmodDistExpDef : Prop :=
  ∃ c : ℕ, ∀ (w : AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g →
    ∀ (q₀ : Nat.Primes), (q₀ : ℝ) ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁),
      (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ sc.T →
    ∀ (S : Option (σ₀ ⊕ σ₁) → AuxNs38 g), (∀ α i, (S α).φ i = 1) → (∀ α i, (S α).f i ≤ sc.n) →
    ∀ (l L : ℕ), (∀ i, l ≤ i → i < l + L → (S none).f i = (S (some (.inr j))).f i + 1) →
      (∀ i, (i < l ∨ l + L ≤ i) → (S none).f i = (S (some (.inr j))).f i) →
      Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (N : ℕ) [NeZero N] (h_step_41925 h_step_39495 : Type) [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495]
      (X : aux_sym_1797 → ZMod N) (T₀ : aux_sym_1797 → h_step_41925) (T₁ : aux_sym_1797 → h_step_39495),
      (Fintype.card h_step_41925 : ℝ) ≤ Real.exp sc.T → (Fintype.card h_step_39495 : ℝ) ≤ Real.exp sc.T →
      AuxNs2909 (fun ω => (X ω, T₀ ω, T₁ ω)) →
    ∀ (aux_sym_4014 : σ₀ ⊕ σ₁ → ℕ) [∀ β, NeZero (aux_sym_4014 β)] (U : ∀ β, aux_sym_1797 → ZMod (aux_sym_4014 β)),
      (∀ β, AuxNs2909 (U β)) → (∀ a, auxDef_10189 (U (.inl a)) T₀) → (∀ b, auxDef_10189 (U (.inr b)) T₁) →
      (∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ aux_sym_4014 β ∧ (aux_sym_4014 β : ℝ) ≤ Real.exp sc.T) →
      (∀ P ∈ sc.ω.S, ∃ E : σ₀ ⊕ σ₁ → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 (fun ω β => E β ω) ∧
        ∀ β, aux_sym_297 (fun ω => E β ω ≠ aux_sym_4713 _ (aux_sym_1850 (U β)) ω) ≤ sc.τ / 4) →
      (aux_sym_4014 (.inr j) : ℝ) * sc.T ^ c ≤ N → (N : ℝ) ≤ Real.exp sc.T →
    ∀ (u u' : ℤ), u ≡ u' [ZMOD (q₀ : ℕ)] → Real.log (1 + |u|) ≤ sc.T → Real.log (1 + |u'|) ≤ sc.T →
    ∀ (V₀ V₀' : aux_sym_1797 → ℤ), Loc V₀ → Loc V₀' →
      aux_sym_297 (fun ω => V₀ ω ≠ aux_sym_1850 X ω + u * aux_sym_1850 (U (.inr j)) ω) ≤ sc.τ / 4 →
      aux_sym_297 (fun ω => V₀' ω ≠ aux_sym_1850 X ω + u' * aux_sym_1850 (U (.inr j)) ω) ≤ sc.τ / 4 →
    ∀ x x' : w.A.M.F,
      w.AuxNs6522 sc (fun α => (S α).aux_sym_3831) (fun α => α.elim V₀ fun β => aux_sym_1850 (U β)) x →
      w.AuxNs6522 sc (fun α => (S α).aux_sym_3831) (fun α => α.elim V₀' fun β => aux_sym_1850 (U β)) x' →
      dist ((w.A.pl q₀).aux_sym_344 (g.β.toNNReal • x)) ((w.A.pl q₀).aux_sym_344 (g.β.toNNReal • x')) ≤ g.β / sc.T

def measurableExpLogDef : Prop :=
  ∃ c c' : ℕ, 1 ≤ c ∧ ∀ (w : AuxNs1686) (m : ℕ) (ℓ : ℝ) (sc sc₁ : AuxStruct286) (g : aux_sym_6503) (L : ℕ),
    c' ≤ m → 2 ≤ ℓ → sc.n = 2 * m → sc₁.n = 1 → sc₁.ω = sc.ω → sc₁.T = sc.T → sc₁.e = sc.e → sc₁.τ = sc.τ →
    sc₁.G = sc.G → sc₁.lo = sc.lo → sc₁.Y = sc.Y → sc.Y ≤ 4 * sc.lo → AuxNs1240 c' sc g →
    Real.log sc.Y ≤ ℓ → ℓ ≤ m → ℓ ^ c ≤ m → g.η ≤ ((m : ℝ) ^ c')⁻¹ →
    let vr := Real.exp (L * g.η)
    let j₀ := g.β * vr
    let wd := j₀ * (m : ℝ) ^ c
    let M := m * wd
    let a := (m : ℝ) ^ 2 * wd
    (m : ℝ) ^ c' ≤ vr → 4 * a ≤ g.β * Real.exp (g.K * g.η) → (m : ℝ) ^ c' ≤ sc.T →
    ∃ (k : ℕ) (r : Fin k → ℝ) (aux_sym_8806 : Fin k → AuxStruct14 g L) (iA aux_sym_6470 : Fin k → ℕ) (F : Fin k → ℝ → ℝ) (aux_sym_6518 : ℝ),
      0 < k ∧ (k : ℝ) ≤ (m : ℝ) ^ c' ∧ (m : ℝ) / ℓ ^ c ≤ aux_sym_6518 ∧ aux_sym_6518 ≤ m ∧
      (∀ α, 1 / 2 ≤ r α ∧ r α ≤ 2 ∧ (aux_sym_8806 α).n ≤ 2 * m ∧ L ≤ iA α ∧ iA α ≤ aux_sym_6470 α ∧ aux_sym_6470 α ≤ g.K) ∧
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
      ∀ (aux_sym_9753 : ℕ) [NeZero aux_sym_9753] (aux_sym_5088 : ℕ → ℕ),
        sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ aux_sym_9753 → Real.log aux_sym_9753 ≤ m * ℓ ^ 2 →
        (∀ α, sc.Y * (g.β * sc.T) ^ c' ≤ aux_sym_5088 (aux_sym_8806 α).n + 1 ∧ aux_sym_5088 (aux_sym_8806 α).n + 1 ≤ aux_sym_9753 ∧
          Real.exp (ℓ ^ c) ≤ aux_sym_5088 (aux_sym_8806 α).n + 1) →
        ∀ (aux_sym_4873 : ∀ α, w.AuxNs3805 sc₁ (aux_sym_5088 (aux_sym_8806 α).n + 1) (g.nnrealFinsetIndicatorDef_9 (iA α) (aux_sym_6470 α)))
          (JB : ∀ α, w.AuxNs3805 sc aux_sym_9753 ((aux_sym_8806 α).nnrealFinsetIndicatorDef (iA α))),
          w.AuxNs5885 aux_sym_4873 ((m : ℝ) ^ c') (∑ α, r α * a * Real.log (aux_sym_5088 (aux_sym_8806 α).n + 1) + k * a * ℓ ^ c) ((m : ℝ) ^ 2)⁻¹ ∧
          w.AuxNs5885 JB ((m : ℝ) ^ c') (k * m * M * ℓ ^ c) ((m : ℝ) ^ 2)⁻¹

def auxDef_13446 : Prop :=
  Nonempty AuxNs1686 → expNnrealDef_4 → measurableExpLogDef → distLogSqrtDef_2 → zmodDistExpDef →
    ∀ δ : ℝ, δ < 1 / 2 → primeEventuallyFilterDef_4 δ

end aux_sym_9833
