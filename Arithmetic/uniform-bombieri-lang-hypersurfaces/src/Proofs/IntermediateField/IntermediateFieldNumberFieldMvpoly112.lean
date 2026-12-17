import Proofs.Measure.MeasureMvpolyMatrix35
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs11
import Proofs.NumberField.NumberFieldMvpolyFinrank95

noncomputable section

namespace aux_sym_5167.AuxNs3700

open MvPolynomial NumberField Module Height V V.aux_sym_7037 AuxNs228 AuxNs5459 aux_sym_7962.Cone aux_sym_7962.AuxNs2938

variable {M r : ℕ}

def auxDef_4963 (X : AuxNs2966 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (v : ℕ) : Prop := ∀ L : ℕ,
  ∃ (m i t : ℕ) (f : Fin t → X.K), L * (i + 1) ≤ m ∧ LinearIndependent ℚ f ∧ (∀ a, X.AuxNs6166 B m i (f a)) ∧
    m ^ X.n ≤ v * t

def AuxNs1384 (X : AuxNs2966 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (u : ℕ) : Prop := ∃ a : ℕ,
  ∀ (m i t : ℕ) (f : Fin t → X.K), LinearIndependent ℚ f → (∀ a, X.AuxNs6166 B m i (f a)) → t ≤ u * (m + i + a) ^ X.n

def intermediateFieldMvpolyRingHomDef_2 (X : AuxNs2966 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (c : ℝ) : Prop :=
  ∃ (k : IntermediateField ℚ X.K) (σ : k →+* ℂ), Algebra.IsAlgebraic ℚ k ∧ AuxNs296 {y : AuxStruct22 (M + 1) | y ≠ 0 ∧
    (∀ (ρ : MvPolynomial (Fin (M + 1)) k) (e : ℕ), ρ.IsHomogeneous e → aeval X.x ρ = 0 → eval₂ σ y ρ = 0) ∧
      ∃ j, aeval y (B j) ≠ 0} c

def auxDef_8903 {K : Type} [Field K] [CharZero K] {n : ℕ} (τ : Fin n → K) (e : ℕ) (f : K) : Prop :=
  IsIntegral (ring τ) f ∧ ∀ l O, auxDef_12910 τ l O → f / τ l ^ e ∈ O

def auxDef_2773 : Prop := ∀ (n : ℕ) (X : aux_sym_6047 n), ∃ a : ℕ, ∀ (e t : ℕ) (f : Fin t → X.K), LinearIndependent ℚ f →
  (∀ i, auxDef_8903 X.τ e (f i)) → t ≤ finrank (IntermediateField.adjoin ℚ (Set.range X.τ)) X.K * (e + a) ^ n

def AuxNs273 : Prop := ∀ (g M : ℕ) (X : AuxNs2966 M), X.AuxNs32 g →
  finrank (IntermediateField.adjoin ℚ (Set.range (X.x ∘ X.T))) X.K ≤ g ^ (M + 1)

def auxDef_27 : Prop := ∀ (M r u v : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (X : AuxNs2966 M), auxDef_4963 X B v →
  AuxNs1384 X B u → X.AuxNs2938 B (2 * (2 * M + 3) ^ ((M + 1) * u * v * 3 ^ X.n + 1)) 0 X.x

def mvpolyDef_9 : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (X : AuxNs2966 M),
  1 ≤ g * auxDef_13294 X B → auxDef_4963 X B (2 * g * X.n.factorial)

variable (G : ℕ → ℕ)

def AuxNs6044 : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : AuxNs2966 M),
  AuxStruct29 g B e ![] → X.AuxNs32 g → (∃ j, aeval X.x (B j) ≠ 0) → ∃ c ≠ (0 : X.K), ∀ m i f, X.AuxNs6166 B m i f →
    auxDef_8903 (X.x ∘ X.T) (G g * (m + i)) (c ^ (m + i) * f)

def mvpolyAevalDef_43 : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : AuxNs2966 M),
  AuxStruct29 g B e ![] → X.AuxNs32 g → (∃ j, aeval X.x (B j) ≠ 0) → AuxNs1384 X B (G g)

def mvpolyAevalDef_91 : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : AuxNs2966 M),
  AuxStruct29 g B e ![] → X.AuxNs32 g → (∃ j, aeval X.x (B j) ≠ 0) → 0 < X.n → intermediateFieldMvpolyRingHomDef_2 X B g → auxDef_4963 X B (G g)

def numberFieldMvpolyFinrankDef_53 (Q : ∀ {M r : ℕ}, ℕ → AuxNs2966 M → (Fin r → MvPolynomial (Fin (M + 1)) ℤ) → Prop) : Prop :=
  ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ), AuxStruct29 g B e ![] →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    (∀ X : AuxNs2966 M, 0 < X.n → AuxNs3351 X.x y → (∀ ρ, aux_sym_388 g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) → Q g X B) →
    logHeight y ≤ G (g + finrank ℚ F) * (1 + aux_decl_297 B e y + Real.log |(discr F : ℝ)|)

def auxDef_7369 : Prop := AuxNs5957.intermediateFieldValuationMvpolyDef → auxDef_2773
def auxDef_14033 : Prop := AuxNs5957.intermediateFieldValuationMvpolyDef → mvpolyPrimeAevalDef_15 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → mvpolyAevalSumDef_8 G →
  auxDef_132 G → AuxNs6044 G'
def auxDef_2255 : Prop := auxDef_2773 → AuxNs273 → ∀ G G', Lift G G' → AuxNs6044 G → mvpolyAevalDef_43 G'
def auxDef_9581 : Prop := sum_aux_7 → ∀ G G', Lift G G' → (numberFieldMvpolyFinrankDef_53 G fun g X B => intermediateFieldMvpolyRingHomDef_2 X B g) → numberFieldMvpolyFinrankDef_81 G'

end aux_sym_5167.AuxNs3700
