import Proofs.NumberField.NumberFieldPlaceMvpoly50

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
open aux_sym_4249 MvPolynomial NumberField aux_sym_349

def numberFieldLogDef_30 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ)
    (U V : Fin s → 𝓞 F), 0 < J → Real.log (9 * numberFieldFinrankExpDef_4 F) ≤ J / 4 →
    (∀ l, aux_sym_2211 (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, aux_sym_2211 (U j) ≤ aux_sym_2211 (z (u j)) + Real.log (9 * numberFieldFinrankExpDef_4 F) ∧
      aux_sym_2211 (V j) ≤ aux_sym_2211 (z (u j)) + Real.log (9 * numberFieldFinrankExpDef_4 F)) →
    ∀ l, aux_sym_2211 (auxDef_10818 z U V l) ≤ auxDef_6204 τ l * (2 * J) ∧ auxDef_6204 τ l ≤ 1 / 4

def numberFieldMvpolyEvalDef_4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (s k Q Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (U V m : Fin s → 𝓞 F), 1 ≤ k → Q' ≤ Q → 0 < J →
    (∀ i, numberFieldMvpolyCoeffDef_7 k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j : Fin s, m j * z (u j) = U j * V j ∧ (Q' : ℝ) * aux_sym_2211 (m j) ≤ 2 * J) →
    ∀ i, numberFieldMvpolyCoeffDef_7 (auxDef_5527 k) Q' (2 * J) (mvpolyDef_63 ρ u m i) ∧ eval (auxDef_10818 z U V) (mvpolyDef_63 ρ u m i) = 0

def numberFieldRingHomComplexDef_19 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s k : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ)
    (γ : ℕ → ℝ) (M : 𝓞 F) (U V m : Fin s → 𝓞 F), 1 ≤ k → s ≤ k → 0 < J →
    k * Real.log (9 * numberFieldFinrankExpDef_4 F ^ 2) ≤ J →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (aux_sym_4393 (z (u j)) / J)) →
    M ≠ 0 → aux_sym_4393 M ≤ k * J →
    (∀ j : Fin s, m j ≠ 0 ∧ (∀ φ : F →+* ℂ, house (U j : F) ≤ 3 * ‖φ (U j)‖) ∧
      aux_sym_4393 (z (u j)) ≤ aux_sym_4393 (U j) ∧ aux_sym_4393 (m j) ≤ Real.log (9 * numberFieldFinrankExpDef_4 F ^ 2)) →
    (∀ j < s, g j ≤ auxDef_5527 k ∧
      (∀ φ : F →+* ℂ, house ((auxDef_10818 z U V (auxDef_12958 u s j) : 𝓞 F) : F) ≤
        3 * ‖φ ((auxDef_10818 z U V (auxDef_12958 u s j) : 𝓞 F) : F)‖) ∧
      0 ≤ γ j / 2 ∧ γ j / 2 + 1 / (auxDef_5527 k : ℝ) ≤ g j * (aux_sym_4393 (auxDef_10818 z U V (auxDef_12958 u s j)) / (2 * J))) ∧
    M * ∏ j, m j ≠ 0 ∧ aux_sym_4393 (M * ∏ j, m j) ≤ (auxDef_5527 k : ℝ) * (2 * J)

end aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
