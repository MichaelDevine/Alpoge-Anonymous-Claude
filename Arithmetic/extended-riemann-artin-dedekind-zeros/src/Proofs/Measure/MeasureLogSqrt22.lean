module
public import Proofs.Measure.MeasureExpLog2
public import Proofs.General.LogNnrealDefs3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs4777
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

def logDef_142 : Prop :=
  ∃ (h_step_15061 : ℕ) (c : ℝ), 0 < c ∧ ∀ ce : ℕ, h_step_15061 ≤ ce → ∀ (C₁ C₂ : ℝ) (cg : ℕ), 0 ≤ C₂ → ∃ C : ℝ, ∀ ϑ A : ℝ, 0 < ϑ → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ a : ℝ,
    ∃ (a' : ℝ) (c' : ℕ), ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∃ (m : ℕ) (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (_ : Nonempty Λ) (f : Λ → ℤ → ℕ) (G e₀ : ℕ),
      c * n ≤ m ∧ m ≤ n ∧ AuxNs6111 η f ∧ expDef_78 c m η f ∧ (∀ ℓ k, f ℓ k ≤ m) ∧ (Fintype.card Λ : ℝ) ≤ x ^ a' ∧
      C₂ * Real.log n ≤ G ∧ (G : ℝ) ≤ 2 * C₂ * Real.log n + 2 ∧ (e₀ : ℝ) ≤ C * n * Real.log n ∧
      ∀ (w : AuxNs1686) (sc : AuxStruct286) (h : ℝ), LogStruct9 ce c' B x sc h → sc.n = n →
        (m + 1) * Real.log 5 + cg * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 ∧
        auxDef_14228 w sc h η m f (fun s => e₀ + (G + 1) * s) (C * n ^ 2 * Real.log n) n (sc.T ^ (-(3 / 4 : ℝ)))
          ((n : ℝ) ^ (-C₁)) (3 * sc.n * Real.log sc.Y) (sc.T ^ (1 / 1000 : ℝ) / 3) (x ^ (-A))

def logSqrtCardDef_3 : Prop :=
  ∀ c₁ : ℝ, ∃ (c₂ : ℝ) (c : ℕ), ∀ Θ : ℝ, 10 ^ 9 ≤ Θ →
    ∀ (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (m : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
      (f : Λ → ℤ → ℕ) (e e' : ℕ → ℕ) (G : ℕ) (E ρ o ε lo U δ zc : ℝ),
    m ≤ sc.n → AuxNs6111 η f → (∀ ℓ k, f ℓ k ≤ m) →
    (∀ s ≤ m, e s ≤ e' s) → e' 0 = e 0 →
    Θ ^ c₂ ≤ 2 ^ G → (∀ s < m, e s + G + 1 ≤ e (s + 1)) →
    (m + 1) * Real.log 5 + c * Real.log sc.T ≤ ((e 0 : ℝ) - 1) * Real.log 2 →
    (∀ s ≤ m, (m : ℝ) ^ 2 * e' s ≤ Θ) → ρ ≤ Θ → 0 ≤ E → E ≤ Θ → ε ≤ Θ ^ (-c₂) →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) / 2 →
    (∀ s ≤ m, Real.log (2 ^ e' s) ≤ sc.T ^ (1 / 2000 : ℝ)) →
    (∀ s ≤ m, zc + c * Real.log sc.T + Real.log 2 ≤ Real.log (2 ^ e s)) →
    2 * sc.n * Real.log sc.Y + c * Real.log sc.T ≤ lo → lo ≤ 3 * Θ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    0 ≤ δ →
    2 * sc.T ^ (1 / 2000 : ℝ) + Θ ^ 3 ≤ U →
    0 ≤ zc → zc ≤ lo → AuxNs2680 w sc h η m 0 (logDef_54 η) lo (U + 30 * Real.log sc.T) zc →
    aux_sym_6649 c Θ sc h η (Fintype.card Λ * (m + 1)) → (Fintype.card Λ * (m + 1) : ℝ) * (4 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ S : sqrtCardDef_2 w sc h η m f e E ρ o ε,
      ∃ S' : sqrtCardDef_2 w sc h η m f e' (E + 1 / Θ) (Θ ^ 3) (2 * o + sc.T⁻¹) (Θ ^ (-c₁)),
        aux_sym_7357.AuxNs6750 sc (nnrealDef_224 h η m f) S.y lo U δ →
          aux_sym_7357.AuxNs6750 sc (nnrealDef_224 h η m f) S'.y lo (U - Θ ^ 3) (2 * δ + Θ ^ 6 * (o + o₁ sc + Real.sqrt η))

def logFinsetCardDef_8 : Prop :=
  ∃ (h_step_15061 : ℕ) (C₃ : ℝ), ∀ ce : ℕ, h_step_15061 ≤ ce → ∀ β₀ cp : ℝ, 0 < β₀ → β₀ ≤ 1 / 100 → 0 < cp → ∃ c₁ cr C : ℝ, 0 < c₁ ∧ 0 < cr ∧
    ∀ (ϑ C' A'' : ℝ) (cg : ℕ), 0 < ϑ → ∃ (A' h₀ : ℝ), 0 < h₀ ∧ ∀ a : ℝ, ∃ (a' : ℝ) (c : ℕ),
    ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (m : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] (f : Λ → ℤ → ℕ) (e₀ G G' : ℕ),
      cp * n ≤ m → m ≤ n → (Fintype.card Λ : ℝ) ≤ x ^ a → AuxNs6111 η f → expDef_78 cp m η f → (∀ ℓ k, f ℓ k ≤ m) →
      ((e₀ + (G + 1) * m : ℕ) : ℝ) ≤ n * Real.log x ^ 2 → (G' : ℝ) ≤ C' * Real.log x →
    ∃ side : ℕ, (n : ℝ) * Real.log x ^ 3 / Real.log 2 ≤ side ∧
      (side : ℝ) ≤ 2 * n * Real.log x ^ 3 / Real.log 2 ∧
    ∃ (r N M' : ℕ) (g : Fin N → ℤ → ℕ) (k₀ : ℤ) (h_step_2939 : ℕ), cr * n ≤ r ∧ r ≤ n ∧ 1 ≤ N ∧ 1 ≤ M' ∧
      ((N * M' : ℕ) : ℝ) ≤ x ^ a' ∧ (∀ t k, g t k ≤ r) ∧ AuxNs6111 η g ∧ 0 ≤ k₀ ∧ |(k₀ : ℝ) * η| ≤ 1 ∧
      (∀ t k, g t k ≠ 0 → 0 ≤ k - k₀ ∧ (k - k₀ + 1) * η ≤ β₀) ∧
      c₁ * n ≤ η * ∑ k ∈ Finset.Ico k₀ (k₀ + ⌈β₀ / η⌉), (∑ t, (g t k : ℝ)) / N ∧
      ((h_step_2939 + (G' + 1) * r : ℕ) : ℝ) ≤ 2 * n * Real.log x ^ 3 ∧
      ∀ (w : AuxNs1686) (sc : AuxStruct286) (h : ℝ) (E ρ o ε lo U δ : ℝ), LogStruct9 ce c B x sc h → sc.n = n →
        (r + 1) * Real.log 5 + cg * Real.log sc.T ≤ ((h_step_2939 : ℝ) - 1) * Real.log 2 ∧
        (0 ≤ E → E ≤ (n : ℝ) ^ 3 → ρ ≤ x ^ a → lo = 3 * sc.n * Real.log sc.Y →
          sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U → ε ≤ (n : ℝ) ^ (-C₃) → o ≤ sc.T ^ (-(7 / 10 : ℝ)) → δ ≤ x ^ (-A') →
          auxDef_14228 w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε lo U δ →
          Nonempty (sqrtCardDef_2 w sc h η r (Λ := Fin N × Fin M') (fun α => g α.1) (fun s => h_step_2939 + (G' + 1) * s)
            (C * (E + n ^ 2 * Real.log n)) n (sc.T ^ (-(3 / 5 : ℝ))) (x ^ (-A''))))

end aux_sym_10207.AuxNs4777
