import Proofs.NumberField.NumberFieldMvpolyFinrank101
import Proofs.MvPolynomial.MvpolyComplexDerivNeZero

noncomputable section

namespace aux_sym_5167.AuxNs4873

open MvPolynomial NumberField Module Height V.aux_sym_956 V.aux_sym_7037 AuxNs228 AuxNs5459 AuxNs3700

def zerosAt_2 {M : ℕ} {R : Type} [CommRing R] (θ : R) (E : Set (MvPolynomial (Option (Fin (M + 1))) ℤ)) :
    Set (Fin (M + 1) → R) := {y | y ≠ 0 ∧ ∀ P ∈ E, aux_sym_42 θ y P = 0}

variable (G : ℕ → ℕ)

def LevelWithInternal : Prop := ∀ (g M r m : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : AuxNs2966 M)
  (f : Fin (X.n + 1) → X.K), AuxStruct29 g B e ![] → X.AuxNs32 g → 0 < m → m ≤ g → (∃ j, aeval X.x (B j) ≠ 0) →
  (∀ i, X.AuxNs6166 B m 0 (f i)) → (AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), AuxNs3351 X.x y → aux_sym_6190 (G g) (y ∘ X.T) ∨
    logHeight y ≤ G g * aux_decl_297 B e y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def numberFieldFinrankLogDef_68 : Prop := ∀ (g M : ℕ) (X : AuxNs2966 M), M ≤ g → X.AuxNs32 g → IsGeneralTypeInternal ℚ X.K X.n →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), AuxNs3351 X.x y → aux_sym_6190 (G g) (y ∘ X.T) ∨
    logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def numberFieldFinrankLogDef_9 : Prop := ∀ g M : ℕ, M ≤ g → ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 →
  logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ∨ ∃ X : AuxNs2966 M, 0 < X.n ∧ X.AuxNs32 (G g) ∧
    AuxNs3351 X.x y ∧ (∀ ρ, aux_sym_388 g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) ∧ ¬ IsGeneralTypeInternal ℚ X.K X.n

def numberFieldMvpolyFinrankDef_74 : Prop := ∀ (g M : ℕ) (E : Set (MvPolynomial (Option (Fin (M + 1))) ℤ)), M ≤ g →
  (∀ P ∈ E, ∃ a, AuxNs2025 g a P) → ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (θ : F), aux_sym_6190 g ![θ] →
    ∀ y ∈ zerosAt_2 θ E, (NoEntireCurve2 (zerosAt_2 (σ θ) E) ∨ ∃ (s a : ℕ) (h : MvPolynomial (Option (Fin (M + 1))) ℤ),
      AuxNs2025 s a h ∧ aux_sym_42 θ y h ≠ 0 ∧ HyperbolicModuloInternal (zerosAt_2 (σ θ) E) {x | aux_sym_42 (σ θ) x h = 0}) →
      logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def AuxNs345 : Prop := LevelWithInternal fun g => ack 19 (g + 5)

def AuxNs1889 : Prop := numberFieldFinrankLogDef_68 fun g => ack 19 (g + 5)

def AuxNs5216 : Prop := numberFieldFinrankLogDef_9 fun g => ack 21 (g + 5)

def AuxNs5459 : Prop := numberFieldMvpolyFinrankDef_74 fun g => ack 21 (g + 6)

end aux_sym_5167.AuxNs4873
