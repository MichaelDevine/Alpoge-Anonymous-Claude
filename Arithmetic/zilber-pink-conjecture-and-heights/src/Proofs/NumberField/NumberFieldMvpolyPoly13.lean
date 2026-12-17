module
public import Proofs.WittVector.WittNumberFieldMvpoly4

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167
open aux_sym_4249 MvPolynomial NumberField

def numberFieldPolyFinrankDef_40 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ), Module.finrank ℚ F = d →
    ∃ θ : 𝓞 F, (minpoly ℚ (θ : F)).natDegree = d ∧ Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * numberFieldLogDef_31 F

def numberFieldPolyFinrankDef_49 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F), Module.finrank ℚ F = d →
    (minpoly ℚ (θ : F)).natDegree = d → Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * numberFieldLogDef_31 F →
    ∃ f : Polynomial ℤ, f.Monic ∧ f.natDegree = d ∧ Polynomial.aeval θ f = 0 ∧
      LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)) ∧ ∀ i, aux_sym_17 (f.coeff i) ≤ aux_sym_1105 d * numberFieldLogDef_31 F

def numberFieldPolyFinrankDef_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ), Module.finrank ℚ F = d →
    f.Monic → f.natDegree = d → Polynomial.aeval θ f = 0 → LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)) →
    Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * numberFieldLogDef_31 F →
    ∃ Δ : ℤ, Δ ≠ 0 ∧ (∃ A B : Polynomial ℤ, A * f + B * Polynomial.derivative f = Polynomial.C Δ) ∧
      aux_sym_17 Δ ≤ 4 * (d + 1) ^ 3 * numberFieldLogDef_31 F ∧ ∀ x : 𝓞 F, ∃ v : Fin d → ℤ, (Δ : 𝓞 F) * x = ∑ a : Fin d, v a • θ ^ (a : ℕ)

def numberFieldPolyFinrankDef_4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ), Module.finrank ℚ F = d →
    f.Monic → f.natDegree = d → Polynomial.aeval θ f = 0 → LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)) →
    Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * numberFieldLogDef_31 F →
    Δ ≠ 0 → aux_sym_17 Δ ≤ 4 * (d + 1) ^ 3 * numberFieldLogDef_31 F →
    ∀ (x : 𝓞 F) (v : Fin d → ℤ), (Δ : 𝓞 F) * x = ∑ a : Fin d, v a • θ ^ (a : ℕ) →
      ∀ a, aux_sym_17 (v a) ≤ Real.log (max 1 (house (x : F))) + aux_sym_1105 d * numberFieldLogDef_31 F

def auxDef_10301 : Prop := numberFieldPolyFinrankDef_40 → numberFieldPolyFinrankDef_49 → numberFieldPolyFinrankDef_3 → numberFieldPolyFinrankDef_4 → numberFieldPolyFinrankDef_28

end aux_sym_5167
