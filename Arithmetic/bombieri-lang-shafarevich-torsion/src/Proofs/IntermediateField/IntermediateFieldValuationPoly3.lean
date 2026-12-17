module
public import Proofs.General.AuxLemmas259

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual.Lift
open Module Polynomial IntermediateField
open scoped NNReal

def AuxNs5832 : Prop := auxDef_7897 fun E F _ _ _ _ _ _ => ∀ (l : ℕ) (σ : F ≃ₐ[E] F), l.Prime →
  finrank E F = l → σ ≠ 1 → ∃ (ζ : aux_sym_7787) (z : F), IsPrimitiveRoot ζ l ∧ z ≠ 0 ∧
    σ z = algebraMap aux_sym_7787 F ζ * z ∧ z ^ l ∈ Set.range (algebraMap E F) ∧ E⟮z⟯ = ⊤

def valuationFinrankAlgHomDef : Prop := AuxNs1400 → AuxNs2730 → AuxNs930 → AuxNs5178 → auxDef_11713 → AuxNs5030 → AuxNs6686 →
  auxDef_7897 fun E F _ _ _ _ _ _ => ∀ (s : aux_sym_3292) (g : ℕ) (v : Valuation E ℝ≥0) (T x : Fin g → E) (φ ψ f u : E)
    (σ : F ≃ₐ[E] F) (z : F) (ζ c : aux_sym_7787), finrank E F = s.p → ValuationNnrealStruct s v T →
    aux_sym_198 aux_sym_7787 φ x = aux_sym_198 aux_sym_7787 ψ T → IsPrimitiveRoot ζ s.p → s.v (ζ - 1) < s.v c → s.v c ≤ 1 → v u ≤ 1 →
    (∀ t, 1 ≤ v (u - t ^ s.p)) → v f = 1 → f = 1 + algebraMap aux_sym_7787 E c ^ s.p * u → z ^ s.p = algebraMap E F f →
    σ z = algebraMap aux_sym_7787 F ζ * z → ∃ w : Valuation F ℝ≥0,
      valuationNnrealDef_17 s w (aux_sym_198 aux_sym_7787 (algebraMap E F φ) (algebraMap E F ∘ x)) (v ψ * (s.v (ζ - 1) / s.v c) ^ (s.p - 1)) ∧
        ∀ y, w (σ y - y) * s.v c ≤ s.v (ζ - 1) * w y

def valuationAlgHomNnrealDef_26 : Prop := AuxNs1400 → AuxNs930 → AuxNs2721 → valuationNnrealDef_25 fun E _ _ s v =>
  ∀ (g : ℕ) (T : Fin g → E) (ψ f : E) (c : aux_sym_7787) (r : ℝ≥0), ValuationNnrealStruct s v T → ψ ≠ 0 → v (f - 1) ≤ r →
    r < 1 → c ≠ 0 → s.v c < 1 → ∃ (v' : Valuation E ℝ≥0) (T' : Fin g → E) (k : aux_sym_7787), AuxNs3083 s v' ∧
      AuxNs564 v' T' ∧ aux_sym_198 aux_sym_7787 ψ T = aux_sym_198 aux_sym_7787 (ψ * algebraMap aux_sym_7787 E c ^ g) T' ∧ v' ψ = v ψ ∧ k ≠ 0 ∧
        v' (f / algebraMap aux_sym_7787 E k ^ s.p - 1) ≤ r * s.v c

def AuxNs3285 : Prop := AuxNs930 → auxDef_7897 fun E F _ _ _ _ _ _ => ∀ (s : aux_sym_3292)
  (v : Valuation F ℝ≥0) (ζ : aux_sym_7787) (z : F) (f : E), finrank E F = s.p →
    (∀ c, v (algebraMap aux_sym_7787 F c) = s.v c) → IsPrimitiveRoot ζ s.p → E⟮z⟯ = ⊤ → z ^ s.p = algebraMap E F f →
    v (algebraMap E F f - 1) ≤ s.v (ζ - 1) ^ s.p → AuxNs6535 E v ((z - 1) / algebraMap aux_sym_7787 F (ζ - 1))

end aux_sym_5167.aux_sym_6953.Dual.Lift
