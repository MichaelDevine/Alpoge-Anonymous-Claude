module
public import Proofs.NumberField.NumberFieldPrimeSum

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs2404.AuxNs6557

open aux_sym_4157 AuxNs3019 IsDedekindDomain NumberField Real Module

def numberFieldPrimeDef_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F) (p : ℕ)
    (v : HeightOneSpectrum (𝓞 F)), y ^ 2 = x ^ 3 + a * x + b → AuxNs3019.auxDef_11912 (a : F) x y t →
    p.Prime → 5 ≤ p → v.valuation F (p : F) < 1 →
      (∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k → 0 < AuxNs3019.aux_sym_7900 v (t i - t j) →
        0 < AuxNs3019.aux_sym_7900 v (t j - t k) → (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b) ∧
      (∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        0 < AuxNs3019.aux_sym_7900 v (t i - t j) → 0 < AuxNs3019.aux_sym_7900 v (t k - t l) →
          (p : ℤ) ∣ y ∧ (p : ℤ) ∣ a + 3 * x ^ 2)

def auxDef_9417 : Prop := AuxNs3019.auxDef_6299 → numberFieldPrimeDef_5

def primeDef_13 : Prop :=
  ∀ (a b x y : ℤ) (p : ℕ), p.Prime → y ^ 2 = x ^ 3 + a * x + b →
    ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b) ∨ ((p : ℤ) ∣ y ∧ (p : ℤ) ∣ a + 3 * x ^ 2) →
      (p : ℤ) ^ 2 ∣ 4 * a ^ 3 + 27 * b ^ 2

def numberFieldPrimeDef_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F) (p : ℕ)
    (v : HeightOneSpectrum (𝓞 F)), y ^ 2 = x ^ 3 + a * x + b → AuxNs3019.auxDef_11912 (a : F) x y t →
    p.Prime → 5 ≤ p → v.valuation F (p : F) < 1 → (p : ℤ) ∣ 4 * a ^ 3 + 27 * b ^ 2 →
    ¬ (p : ℤ) ^ 2 ∣ 4 * a ^ 3 + 27 * b ^ 2 →
      ∃ j k : Fin 4, j ≠ k ∧ 2 * AuxNs3019.aux_sym_7900 v (t j - t k) = AuxNs3019.aux_sym_7900 v (p : F) ∧
        ∀ j' k' : Fin 4, j' ≠ k' → ¬ (j' = j ∧ k' = k) → ¬ (j' = k ∧ k' = j) →
          AuxNs3019.aux_sym_7900 v (t j' - t k') = 0

def auxDef_4598 : Prop :=
  AuxNs3019.auxDef_6299 → auxDef_9280 → numberFieldPrimeDef_5 → primeDef_13 → numberFieldPrimeDef_2 →
    numberFieldPrimeDef_3

def AuxNs3878 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (p : ℕ), p.Prime →
    v.valuation F (p : F) < 1 →
      AuxNs3019.aux_sym_7900 v (p : F) =
        v.asIdeal.ramificationIdx ℤ

def galoisNumberFieldAlgHomDef_8 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] (v : HeightOneSpectrum (𝓞 F)) (p : ℕ),
    p.Prime → v.valuation F (p : F) < 1 →
      v.asIdeal.ramificationIdx ℤ ≤
        Nat.card {σ : F ≃ₐ[ℚ] F // ∀ z : 𝓞 F, v.valuation F (σ (z : F) - z) < 1}

def intermediateFieldNumberFieldPrimeDef_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F) (p : ℕ)
    (v : HeightOneSpectrum (𝓞 F)) (j k : Fin 4), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    y ^ 2 = x ^ 3 + a * x + b → AuxNs3019.auxDef_11912 (a : F) x y t →
    IntermediateField.adjoin ℚ (Set.range t) = ⊤ → p.Prime → v.valuation F (p : F) < 1 → j ≠ k →
    (∀ j' k' : Fin 4, j' ≠ k' → ¬ (j' = j ∧ k' = k) → ¬ (j' = k ∧ k' = j) →
      AuxNs3019.aux_sym_7900 v (t j' - t k') = 0) →
      AuxNs3019.aux_sym_7900 v (p : F) ≤ 2

def auxDef_2828 : Prop :=
  AuxNs3019.auxDef_6299 → AuxNs3878 → galoisNumberFieldAlgHomDef_8 → intermediateFieldNumberFieldPrimeDef_2

def auxDef_13658 : Prop :=
  AuxNs3019.auxDef_6299 → auxDef_9280 → numberFieldPrimeDef_3 → intermediateFieldNumberFieldPrimeDef_2 → AuxNs3019.intermediateFieldNumberFieldPrimeDef

end aux_sym_5167.AuxNs2404.AuxNs6557
