module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace aux_sym_10207

open Real MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

noncomputable def aux_sym_7892 (η : ℝ) (ψ : ℕ → ℝ) (s : ℕ) (u : ℝ) : ℝ :=
  if (s : ℝ) * η ≤ u then ψ ⌊(u - s * η) / η⌋₊ else 0

open scoped Classical in
noncomputable def aux_decl_779 {ι : Type*} [Fintype ι] (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ)
    (aux_sym_5829 : ι → G) (num start : ι → ℕ) : G → ℝ → ℝ :=
  fun τ u => ∑ i with aux_sym_5829 i = τ,
    aux_sym_7892 η (φ τ ⌊(start i : ℝ) * η⌋₊ (num i)) (start i) u

noncomputable def integralPrimeLogDef_2 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (f : G → ℝ → ℝ) : ℝ :=
  ∑ p ∈ Finset.Iic ⌊rexp T⌋₊ with p.Prime ∧ K0 < p,
    ∑ j ∈ Finset.Icc 1 ⌊T / Real.log p⌋₊,
      Real.log p * ∑ c : G, sh c p * ∑ τ : G,
        ∫ u in (0 : ℝ)..T, f τ (u - j * Real.log p) * f (c ^ j * τ) u * rexp (-u)

noncomputable def integralSumDef_3 (T : ℝ) (f : G → ℝ → ℝ) : ℝ :=
  ∑ τ : G, ∫ u in (0 : ℝ)..T, f τ u * rexp (-u)

noncomputable def aux_sym_127 (T : ℝ) (f : G → ℝ → ℝ) : ℝ :=
  ∑ τ : G, ∫ u in (0 : ℝ)..T, f τ u

def logFinsetCardDef_9 (sh : G → ℕ → ℝ) : Prop :=
  ∀ β : ℝ, 0 < β → β ≤ 1 / 10 → ∃ c1 : ℝ, 0 < c1 ∧ ∃ C1 : ℝ, ∃ K0 : ℕ,
    ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∀ δ : ℝ, 0 < δ → ∀ aux_sym_8380 : ℝ, ∃ T ≥ aux_sym_8380, ∃ η : ℝ, 0 < η ∧ η ≤ β ∧
      ∃ φ : G → ℕ → ℕ → ℕ → ℝ,
        (∀ (τ : G) (b n k : ℕ), 0 ≤ φ τ b n k ∧ φ τ b n k ≤ n) ∧
        (∀ (τ : G) (b n k : ℕ), β < ((k : ℝ) + 1) * η → φ τ b n k = 0) ∧
        (∀ (τ : G) (b n : ℕ), rexp (ε * T) ≤ n → (n : ℝ) ≤ rexp (9 / 10 * T) →
          c1 * n ≤ η * ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), φ τ b n k) ∧
        ∀ (ι : Type) [Fintype ι] (aux_sym_5829 : ι → G) (num start : ι → ℕ),
          (∀ i, rexp (ε * T) ≤ num i ∧ (num i : ℝ) ≤ rexp (9 / 10 * T)) →
          (∀ i, (start i : ℝ) * η + β ≤ T) →
          (∀ i j, i ≠ j → aux_sym_5829 i = aux_sym_5829 j →
            (start i : ℝ) * η + β < start j * η ∨ (start j : ℝ) * η + β < start i * η) →
          integralPrimeLogDef_2 sh K0 T (aux_decl_779 η φ aux_sym_5829 num start) ≤
            integralSumDef_3 T (aux_decl_779 η φ aux_sym_5829 num start) * aux_sym_127 T (aux_decl_779 η φ aux_sym_5829 num start) /
                Fintype.card G +
              ∑ i, (num i : ℝ) ^ 2 * rexp (-((start i : ℝ) * η)) *
                (C1 * Real.log (num i) + δ * T) +
              rexp (ε * T) * (1 + integralSumDef_3 T (aux_decl_779 η φ aux_sym_5829 num start))

end aux_sym_10207
