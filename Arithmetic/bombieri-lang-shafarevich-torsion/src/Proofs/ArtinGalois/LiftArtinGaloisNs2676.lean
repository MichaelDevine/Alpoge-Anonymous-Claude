module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual.Lift
open Module Polynomial IntermediateField
open scoped NNReal

def ArtinGaloisNs2676 : Prop := IsArtinGaloisPropPred102 fun E F _ _ _ _ _ _ => ∀ (l : ℕ) (σ : F ≃ₐ[E] F), l.Prime →
  finrank E F = l → σ ≠ 1 → ∃ (ζ : ArtinGaloisStruct462) (z : F), IsPrimitiveRoot ζ l ∧ z ≠ 0 ∧
    σ z = algebraMap ArtinGaloisStruct462 F ζ * z ∧ z ^ l ∈ Set.range (algebraMap E F) ∧ E⟮z⟯ = ⊤

def IsFinrankLePred2 : Prop := MatrixLinearRelationsNs → SchemesCurvesNs386 → ArtinGaloisNs320 → CoreArithmeticNs3038 → IsArtinGaloisExistsPred468 → ArtinGaloisNs2296 → ArtinGaloisNs3076 →
  IsArtinGaloisPropPred102 fun E F _ _ _ _ _ _ => ∀ (s : ArtinGaloisDefsNs6) (g : ℕ) (v : Valuation E ℝ≥0) (T x : Fin g → E) (φ ψ f u : E)
    (σ : F ≃ₐ[E] F) (z : F) (ζ c : ArtinGaloisStruct462), finrank E F = s.p → ArtinGaloisStruct134 s v T →
    sum_eq_lem_32 ArtinGaloisStruct462 φ x = sum_eq_lem_32 ArtinGaloisStruct462 ψ T → IsPrimitiveRoot ζ s.p → s.v (ζ - 1) < s.v c → s.v c ≤ 1 → v u ≤ 1 →
    (∀ t, 1 ≤ v (u - t ^ s.p)) → v f = 1 → f = 1 + algebraMap ArtinGaloisStruct462 E c ^ s.p * u → z ^ s.p = algebraMap E F f →
    σ z = algebraMap ArtinGaloisStruct462 F ζ * z → ∃ w : Valuation F ℝ≥0,
      IsArtinGaloisExistsPred332 s w (sum_eq_lem_32 ArtinGaloisStruct462 (algebraMap E F φ) (algebraMap E F ∘ x)) (v ψ * (s.v (ζ - 1) / s.v c) ^ (s.p - 1)) ∧
        ∀ y, w (σ y - y) * s.v c ≤ s.v (ζ - 1) * w y

def IsArtinGaloisExistsPred500 : Prop := MatrixLinearRelationsNs → ArtinGaloisNs320 → PolynomialRingsNs888 → ArtinGaloisStruct556 fun E _ _ s v =>
  ∀ (g : ℕ) (T : Fin g → E) (ψ f : E) (c : ArtinGaloisStruct462) (r : ℝ≥0), ArtinGaloisStruct134 s v T → ψ ≠ 0 → v (f - 1) ≤ r →
    r < 1 → c ≠ 0 → s.v c < 1 → ∃ (v' : Valuation E ℝ≥0) (T' : Fin g → E) (k : ArtinGaloisStruct462), CoreArithmeticNs1794 s v' ∧
      IsFrame v' T' ∧ sum_eq_lem_32 ArtinGaloisStruct462 ψ T = sum_eq_lem_32 ArtinGaloisStruct462 (ψ * algebraMap ArtinGaloisStruct462 E c ^ g) T' ∧ v' ψ = v ψ ∧ k ≠ 0 ∧
        v' (f / algebraMap ArtinGaloisStruct462 E k ^ s.p - 1) ≤ r * s.v c

def ArtinGaloisNs1454 : Prop := ArtinGaloisNs320 → IsArtinGaloisPropPred102 fun E F _ _ _ _ _ _ => ∀ (s : ArtinGaloisDefsNs6)
  (v : Valuation F ℝ≥0) (ζ : ArtinGaloisStruct462) (z : F) (f : E), finrank E F = s.p →
    (∀ c, v (algebraMap ArtinGaloisStruct462 F c) = s.v c) → IsPrimitiveRoot ζ s.p → E⟮z⟯ = ⊤ → z ^ s.p = algebraMap E F f →
    v (algebraMap E F f - 1) ≤ s.v (ζ - 1) ^ s.p → ConvexMeasureNs2102 E v ((z - 1) / algebraMap ArtinGaloisStruct462 F (ζ - 1))

end Arithmetic2.AbelianHeights.Dual.Lift
