import Proofs.NumberField.NumberFieldMvpolyFinrank101
import Proofs.Scheme.SchemeSheafIntermediateField

noncomputable section

namespace aux_sym_5167.AuxNs1180

open MvPolynomial NumberField Module Height V.aux_sym_956 V.aux_sym_7037 AuxNs228 AuxNs5459 AuxNs3700

def mvpolyAlgHomDef_23 {M r : ℕ} (X : AuxNs2966 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : ℕ) : Prop :=
  AuxNs376.IsLogGeneralTypeInternal (fun j => map (algebraMap ℤ ℚ) (B j)) e X.x X.n

variable (G : ℕ → ℕ)

def numberFieldFinrankLogDef_68 : Prop := ∀ (g M r e : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (X : AuxNs2966 M),
  AuxStruct29 g B (fun _ => e) ![] → X.AuxNs32 g → (∃ j, aeval X.x (B j) ≠ 0) → mvpolyAlgHomDef_23 X B e →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), AuxNs3351 X.x y → aux_sym_6190 (G g) (y ∘ X.T) ∨
    logHeight y ≤ G g * aux_decl_297 B (fun _ => e) y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def numberFieldFinrankLogDef_9 : Prop := ∀ (g M r e : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ), AuxStruct29 g B (fun _ => e) ![] →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    logHeight y ≤ G g * aux_decl_297 B (fun _ => e) y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ∨
      ∃ X : AuxNs2966 M, 0 < X.n ∧ X.AuxNs32 (G g) ∧ AuxNs3351 X.x y ∧
        (∀ ρ, aux_sym_388 g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) ∧ ¬ mvpolyAlgHomDef_23 X B e

def numberFieldMvpolyFinrankDef_74 : Prop := ∀ (g M r s e a' t : ℕ) (E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ) (a : Fin s → ℕ)
  (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ) (h : MvPolynomial (Option (Fin (M + 1))) ℤ), M + r ≤ g →
  (∀ i, AuxNs2025 g (a i) (E i)) → (∀ j, AuxNs2025 g e (B j)) → AuxNs2025 t a' h →
  ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (θ : 𝓞 F), aux_sym_6190 g ![(θ : F)] →
    HyperbolicModuloInternal (aux_decl_194 (σ θ) E B) {x | aux_sym_42 (σ θ) x h = 0} → ∀ y ∈ aux_decl_194 (θ : F) E B, aux_sym_42 (θ : F) y h ≠ 0 →
      logHeight y ≤ G g * auxDef_20 (θ : F) B (fun _ => e) y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def AuxNs1889 : Prop := numberFieldFinrankLogDef_68 fun g => ack 19 (g + 5)

def AuxNs5216 : Prop := numberFieldFinrankLogDef_9 fun g => ack 21 (g + 5)

def AuxNs5459 : Prop := numberFieldMvpolyFinrankDef_74 fun g => ack 21 (g + 5)

end aux_sym_5167.AuxNs1180
