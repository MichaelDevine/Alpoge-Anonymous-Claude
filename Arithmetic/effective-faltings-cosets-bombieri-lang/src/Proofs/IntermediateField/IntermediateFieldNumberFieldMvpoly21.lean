module
public import Proofs.NumberField.NumberFieldMvpolyFinrank23
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly3
public import Proofs.NumberField.NumberFieldMvpolyFinrank65
public import Proofs.NumberField.NumberFieldMvpolyFinrank34
public import Proofs.NumberField.NumberFieldMvpoly5
public import Proofs.NumberField.NumberFieldMvpolyFinrank52

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607.AuxNs3439

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def numberFieldDef_114 (C : ℕ → ℕ) : Prop :=
  ∀ δ : ℕ, 2 ≤ δ → ∀ j : ℕ, 1 ≤ j → ∀ (F : Type) [Field F] [NumberField F] (f : AuxNs2124 F δ)
    (x : Fin (δ ^ j) → Fin 2 → F), auxDef_10038 x → (∀ i, f.auxDef_7416 (x i)) →
      idealLogSumDef_2 x ≤ (C δ : ℝ) * ((δ ^ j : ℕ) : ℝ) * j * f.size

def numberFieldDef_89 (C : ℕ → ℕ) : Prop :=
  ∀ δ, 2 ≤ δ → ∀ (F : Type) [Field F] [NumberField F] (f : AuxNs2124 F δ) (x : Fin 2 → F),
    f.auxDef_7416 x → logHeight x ≤ (C δ : ℝ) * f.size

def intermediateFieldNumberFieldFinrankDef_19 (C : ℕ → ℕ) : Prop :=
  ∀ d (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Set F) (J : ℝ), 1 ≤ J → (∀ t ∈ S, logHeight₁ t ≤ J) → IntermediateField.adjoin ℚ S = ⊤ →
      log |(discr F : ℝ)| ≤ (C d : ℝ) * J

def numberFieldFinrankDef_78 (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d J : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    {t : F | logHeight₁ t ≤ J}.encard ≤ B d J

def numberFieldFinrankDef_88 (C : ℕ → ℕ) : Prop :=
  ∀ k, 13 ≤ k → ∀ (F : Type) [Field F] [NumberField F] (x : Fin k → Fin 2 → F), auxDef_10038 x →
    sumDef_78 x ≤ 3 * k * (k - 1) ^ 2 * (logHeight (prodDef_24 x) - idealLogSumDef_2 x) +
      10 * k ^ 2 * idealLogSumDef_2 x + (C k : ℝ) * finrank ℚ F

def AuxNs2302 (n : ℕ → ℕ) : Prop :=
  ∀ δ, 2 ≤ δ → ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : AuxNs2124 F δ),
    f.AuxNs285 → (finrank ℚ F : ℝ) ≤ 1 / ((n δ : ℝ) + 1) * f.size → ∀ u : Fin k → Fin 2 → F,
      (∀ i, f.auxDef_7416 (u i)) → (∀ s, auxDef_10038 (choice f u s)) →
        ∃ s, 1 / ((n δ : ℝ) + 1) * k ^ 4 * f.size ≤ sumDef_78 (choice f u s)

def numberFieldFinrankDef_109 (n : ℕ → ℕ) : Prop :=
  ∀ δ, 2 ≤ δ → ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : AuxNs2124 F δ),
    numberFieldDef_162 f → (finrank ℚ F : ℝ) ≤ 1 / ((n δ : ℝ) + 1) * f.size → ∀ u : Fin k → Fin 2 → F,
      (∀ i, f.auxDef_7416 (u i)) → (∀ s, auxDef_10038 (choice f u s)) →
        ∃ s, 1 / ((n δ : ℝ) + 1) * k ^ 4 * f.size ≤ sumDef_78 (choice f u s)

def numberFieldMvpolyAevalDef_7 (B : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ δ, 1 ≤ δ → ∀ k E e, e ≤ E → ∀ G : MvPolynomial (Fin k × Fin 2) ℤ, mvpolyDef_47 G e →
    ∀ (F : Type) [Field F] [NumberField F] (f : AuxNs2124 F δ), ¬ f.auxDef_2468 (B δ k E) → ∃ u : Fin k → Fin 2 → F,
      (∀ i, f.auxDef_7416 (u i)) ∧ ∀ s, auxDef_10038 (choice f u s) ∧ aeval (fun p => choice f u s p.1 p.2) G ≠ 0

def auxDef_13755 (B : ℕ → ℕ → ℕ) (δ d : ℕ) : ℕ := 2 * δ + 3 + ∑ d' ∈ Finset.range (d + 1), B δ d'

def numberFieldFinrankDef_69 : Prop :=
  ∀ B : ℕ → ℕ → ℕ, (∀ δ, 2 ≤ δ → ∀ d (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : AuxNs2124 F δ, f.AuxNs285 → f.auxDef_2468 (B δ d)) →
  ∀ δ, 2 ≤ δ → ∀ d (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : AuxNs2124 F δ, f.auxDef_2468 (auxDef_13755 B δ d)

def numberFieldDef_97 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ),
    (∀ δ, 2 ≤ δ → ∀ f : AuxNs2124 F δ, numberFieldDef_162 f → f.auxDef_2468 (B δ)) →
      ∀ δ, 2 ≤ δ → ∀ f : AuxNs2124 F δ, f.auxDef_2468 (B δ + 2)

def numberFieldMvpolyFinrankDef_94 (E C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ k, 4 ≤ k → ∀ d n, ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ), e ≤ E k d n ∧ mvpolyDef_47 G e ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, auxDef_10038 x →
      aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (prodDef_24 x) ≤ idealLogSumDef_2 x + 1 / ((n : ℝ) + 1) * sumDef_78 x + log |(discr F : ℝ)| +
          (C k d n : ℝ)

def numberFieldMvpolyFinrankDef_64 (E C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ k, 4 ≤ k → ∀ d n, ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ), e ≤ E k d n ∧ mvpolyDef_47 G e ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, auxDef_10038 x →
      aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (prodDef_24 x) ≤ idealLogSumDef_2 x + 1 / ((n : ℝ) + 1) * sumDef_78 x +
          (C k d n : ℝ) * (1 + log |(discr F : ℝ)|)

end aux_sym_5167.AuxNs1607.AuxNs3439
