import Proofs.NumberField.NumberFieldMvpolyFinrank109
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly112
import Proofs.NumberField.NumberFieldMvpolyMatrix91
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation77

noncomputable section

namespace aux_sym_5167.AuxNs4873

open MvPolynomial NumberField Module Height V.aux_sym_956 V.aux_sym_7037 AuxNs228 AuxNs5459 AuxNs3700

def mvpolyDef_181 : Prop := ∀ (M r m : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (X : AuxNs2966 M) (f : Fin (X.n + 1) → X.K),
  0 < X.n → 0 < m → (∀ i, X.AuxNs6166 B m 0 (f i)) → (AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0) →
    auxDef_4963 X B ((X.n * m) ^ X.n)

def AuxNs896 (m₀ : ℕ → ℕ) : Prop := ∀ (M : ℕ) (X : AuxNs2966 M), 0 < X.n → AuxNs5782.AuxNs1889 X.K →
  ∃ f : Fin (X.n + 1) → X.K, (∀ i, AuxNs3108.AuxNs315 X (m₀ X.n) (f i)) ∧
    AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0

def auxDef_12534 : Prop := ∀ (M : ℕ) (X : AuxNs2966 M), IsGeneralTypeInternal ℚ X.K X.n → AuxNs5782.AuxNs1889 X.K

def auxDef_845 : Prop := algHomSubalgebraDef_4 → subalgebraDef_18 → AuxNs5782.numberFieldRingHomDef_3 → auxDef_12534

def aevalDef_24 (G : ℕ → ℕ) : Prop := ∀ g M : ℕ, M ≤ g → ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F),
  y 0 = 1 → logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ∨ ∃ X : AuxNs2966 M, 0 < X.n ∧
    X.AuxNs32 (G g) ∧ AuxNs3351 X.x y ∧ (∀ ρ, aux_sym_388 g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) ∧ ¬ AuxNs5782.AuxNs1889 X.K

def intermediateFieldNumberFieldMvpolyDef_6 : Prop := ∀ (k : IntermediateField ℚ ℂ) [NumberField k] (N : ℕ) (S : Set (Fin N → ℂ))
  (y : Fin N → ℂ) (b : Fin N), NoEntireCurve2 S → y b = 1 →
  (∀ x : Fin N → ℂ, x ≠ 0 → (∀ a (f : MvPolynomial (Fin N) k), f.IsHomogeneous a → aeval y f = 0 → aeval x f = 0) →
    x ∈ S) → AuxNs5782.AuxNs1889 (IntermediateField.adjoin k (Set.range y))

def auxDef_6906 : Prop := complexDef_145 → AuxNs5782.numberFieldRingHomDef_3 → intermediateFieldNumberFieldMvpolyDef_6

def AuxNs5128 : Prop := AuxNs5782.numberFieldRingHomDef_3 → AuxNs5782.intermediateFieldNumberFieldMvpolyDef_22 → intermediateFieldNumberFieldMvpolyDef_6 →
  ∀ G, aevalDef_24 G → numberFieldMvpolyFinrankDef_74 fun g => G (g + 1)

end aux_sym_5167.AuxNs4873
