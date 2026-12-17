module
public import Proofs.Weierstrass.MeasureIntegralWeierstrass2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

noncomputable def aux_sym_6545 (g : ℍ → ℂ) (s : Set ℍ) : ℝ≥0∞ :=
  ∫⁻ z in ((↑) : ℍ → ℂ) '' s, ‖g (ofComplex z)‖ₑ ^ 2

def aux_sym_314 (h Y : ℝ) : Set ℍ := {τ | 0 ≤ τ.re ∧ τ.re < h ∧ Y ≤ τ.im}

def measurableComplexDef : Prop :=
  ∀ (g : ℍ → ℂ) (γ : SL(2, ℤ)) (s : Set ℍ), MeasurableSet (((↑) : ℍ → ℂ) '' s) →
    aux_sym_6545 (g ∣[(2 : ℤ)] γ) s = aux_sym_6545 g ((fun τ => γ • τ) '' s)

def complexNormExpDef_2 : Prop :=
  ∀ (g : ℍ → ℂ) (h Y : ℝ) (b : ℕ → ℂ), 0 < h → 0 < Y → b 0 = 0 →
    (∀ τ : ℍ, HasSum (fun n : ℕ => b n * Function.Periodic.qParam h τ ^ n) (g τ)) →
      aux_sym_6545 g (aux_sym_314 h Y) =
        ∑' n : ℕ, ENNReal.ofReal (h ^ 2 * ‖b n‖ ^ 2 * exp (-4 * π * n * Y / h) / (4 * π * n)) ∧
      aux_sym_6545 g (aux_sym_314 h Y) ≠ ⊤

def AuxNs6621 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M →
    AuxNs4803 f a → cardDef_11 a → ∀ Y : ℝ, 0 < Y →
      aux_sym_6545 f (aux_sym_314 1 Y) ≤ ENNReal.ofReal (C * Y ^ (-1 - δ))

def auxDef_1005 : Prop := complexNormExpDef_2 → AuxNs6130 → AuxNs6621

def AuxNs2166 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2), 1 ≤ M →
    ENNReal.ofReal (integralComplexNormDef_2 f) =
      ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, aux_sym_6545 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ModularGroup.fd ∧
    ENNReal.ofReal (integralComplexNormDef_2 f) ≤ 2 * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      aux_sym_6545 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ModularGroup.fd ∩ {τ | τ.im ≤ 2 * M})

def auxDef_2824 : Prop := complexNormExpDef_2 → measurableComplexDef → AuxNs2166

def cardDef_6 : Prop :=
  ∀ (M : ℕ) (τ : ℍ) (c₀ d₀ : ℤ), 1 ≤ M → 1 / 2 ≤ τ.im → τ.im ≤ 2 * M →
    ∃ s : Finset (ℤ × ℤ), 2 * M ≤ s.card ∧ ∀ v ∈ s, v ≠ 0 ∧ v.1 ≡ c₀ [ZMOD M] ∧ v.2 ≡ d₀ [ZMOD M] ∧
      ‖(v.1 : ℂ) * τ + v.2‖ ^ 2 ≤ 8 * (M : ℝ) ^ 3 * τ.im

def complexContinuousSumDef_2 : Prop :=
  ∀ (g : ℍ → ℂ) (Y : ℝ) (s : Set SL(2, ℤ)), Continuous g → (∀ τ : ℍ, g (ModularGroup.T • τ) = g τ) →
    (∀ γ ∈ s, ∀ γ' ∈ s, γ 1 = γ' 1 → γ = γ') →
      ∑' γ : s, aux_sym_6545 (g ∣[(2 : ℤ)] (γ : SL(2, ℤ)))
        (ModularGroup.fd ∩ {τ | Y ≤ ((γ : SL(2, ℤ)) • τ).im}) ≤ 2 * aux_sym_6545 g (aux_sym_314 1 Y)

def auxDef_9232 : Prop := measurableComplexDef → complexContinuousSumDef_2

def complexEnnrealNnrealDef : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2), 1 ≤ M →
    (M.totient * (2 * M) : ℝ≥0∞) * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      aux_sym_6545 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ModularGroup.fd ∩ {τ | τ.im ≤ 2 * M}) ≤
      2 * ∑' k : ℕ, aux_sym_6545 f (aux_sym_314 1 (((k : ℝ) + 1) ^ 2 / (8 * (M : ℝ) ^ 3)))

def auxDef_3795 : Prop := cardDef_6 → complexContinuousSumDef_2 → complexEnnrealNnrealDef

def auxDef_12052 : Prop := AuxNs6621 → AuxNs2166 → complexEnnrealNnrealDef → AuxNs6130 → auxDef_9873

def complexDef_462 (M : ℕ) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair) (k : ℕ) (w : ℂ) : Prop :=
  ∃ τ : Fin k → ℍ, (∀ i, c * aux_sym_10246 a (τ i) - w ∈ L.lattice) ∧
    ∀ i j, ∀ γ ∈ Gamma0 M, γ • τ i = τ j → i = j

def auxDef_5852 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair) (k : ℕ), 1 ≤ M → 1 ≤ c →
    a 1 ≠ 0 → AuxNs4803 f a → IsOpen {w | complexDef_462 M a c L k w}

def auxDef_13739 : Prop := AuxNs1700 → auxDef_5852

def complexDef_92 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair), 1 ≤ M → 1 ≤ c →
    a 1 ≠ 0 → AuxNs4803 f a → subgroupDef_36 (Gamma0 M) a c L → ∃ B : Set ℂ, B.Countable ∧
      ∀ k : ℕ, closure {w | complexDef_462 M a c L k w} ⊆ B ∪ {w | complexDef_462 M a c L k w}

def auxDef_12801 : Prop := AuxNs1700 → complexDef_92

def measurableIntegralComplexDef_3 : Prop :=
  ∀ (g : ℂ → ℂ) (U s : Set ℂ), IsOpen U → DifferentiableOn ℂ g U → s ⊆ U → MeasurableSet s →
    {z ∈ U | deriv g z = 0}.Countable →
      AEMeasurable (fun w : ℂ => ((s ∩ g ⁻¹' {w}).encard : ℝ≥0∞)) ∧
      ∫⁻ w : ℂ, ((s ∩ g ⁻¹' {w}).encard : ℝ≥0∞) = ∫⁻ z in s, ‖deriv g z‖ₑ ^ 2

def measurableIntegralComplexDef_2 : Prop :=
  ∀ (L : PeriodPair) (n : ℂ → ℝ≥0∞) (k : ℝ≥0∞), AEMeasurable n →
    ((∀ᵐ w : ℂ, k ≤ ∑' l : L.lattice, n (w + l)) → k * ENNReal.ofReal (complexDef_387 L) ≤ ∫⁻ w, n w) ∧
    ((∀ᵐ w : ℂ, ∑' l : L.lattice, n (w + l) ≤ k) → ∫⁻ w, n w ≤ k * ENNReal.ofReal (complexDef_387 L)) ∧
    0 < complexDef_387 L

def auxDef_2236 : Prop :=
  AuxNs1700 → auxDef_5852 → complexDef_92 → measurableIntegralComplexDef_3 → measurableIntegralComplexDef_2 → AuxNs2166 → auxDef_10300

def auxDef_5505 : Prop :=
  AuxNs1700 → measurableIntegralComplexDef_3 → measurableIntegralComplexDef_2 → AuxNs2166 → auxDef_10300 → auxDef_12394

def primeComplexFinsetDef : Prop :=
  ∀ (N p : ℕ) (g : ℍ → ℂ) (β : SL(2, ℤ)), p.Prime → β 0 0 = 1 → β 1 0 = -N → (p : ℤ) ∣ β 1 1 →
    (∀ γ ∈ Gamma0 (p * N), g ∣[(2 : ℤ)] γ = g) → ∀ γ ∈ Gamma0 N,
      (g + ∑ j ∈ Finset.range p, g ∣[(2 : ℤ)] (β * ModularGroup.T ^ j)) ∣[(2 : ℤ)] γ =
        g + ∑ j ∈ Finset.range p, g ∣[(2 : ℤ)] (β * ModularGroup.T ^ j)

def primeDef_177 : Prop :=
  ∀ (M p : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (e : ℤ), p.Prime → AuxNs4803 f a → a 1 ≠ 0 →
    (∀ n, a (p * n) = e * a n) → p ∣ M

def auxDef_1535 : Prop := primeComplexFinsetDef → primeDef_177

def primeDef_127 : Prop :=
  ∀ (M p : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), p.Prime → AuxNs4803 f a → a 1 ≠ 0 →
    (∀ n, a (p * n) = 0) → p ^ 2 ∣ M

def auxDef_12479 : Prop := primeComplexFinsetDef → primeDef_177 → primeDef_127

def auxDef_4842 : Prop := weierstrassPrimeDef_13 → primeDef_177 → primeDef_127 → weierstrassDef_51

def matrixPrimeDef_4 : Prop :=
  ∀ (N p k : ℕ), p.Prime → p ∣ N → ∀ γ ∈ Gamma0 N, ∃ (ρ : Equiv.Perm (Fin (p ^ k)))
    (δ : Fin (p ^ k) → SL(2, ℤ)), ∀ i, δ i * γ⁻¹ ∈ Gamma1 N ∧
      !![1, ((i : ℕ) : ℤ); 0, (p : ℤ) ^ k] * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
        (δ i : Matrix (Fin 2) (Fin 2) ℤ) * !![1, ((ρ i : ℕ) : ℤ); 0, (p : ℤ) ^ k]

def auxDef_4322 : Prop := AuxNs1700 → matrixPrimeDef_4 → weierstrassPrimeDef_13 → weierstrassDef_49

end AuxNs3019
