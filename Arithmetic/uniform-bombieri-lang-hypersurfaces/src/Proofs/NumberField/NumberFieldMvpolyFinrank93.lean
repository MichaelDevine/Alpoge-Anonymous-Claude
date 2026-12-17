import Proofs.NumberField.NumberFieldMvpolyFinrank103
import Proofs.NumberField.NumberFieldDerivationKaehler

noncomputable section

namespace aux_sym_5167.AuxNs1180

open MvPolynomial NumberField Module Height V.aux_sym_956 V.aux_sym_7037 AuxNs228 AuxNs5459 AuxNs3700

variable {M r : ℕ}

def auxDef_5983 (X : AuxNs2966 M) (O : ValuationSubring X.K) (b : Fin (M + 1)) : Prop :=
  (∀ q : ℚ, algebraMap ℚ X.K q ∈ O) ∧ X.x b ≠ 0 ∧ ∀ i, X.x i / X.x b ∈ O

def aux_sym_10349 (X : AuxNs2966 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (O : ValuationSubring X.K) (b : Fin (M + 1)) : Prop :=
  ∃ j, O.valuation (aeval (fun i => X.x i / X.x b) (B j)) = 1

def mvpolyDef_62 (X : AuxNs2966 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) : Prop := ∃ (m : ℕ) (f : Fin (X.n + 1) → X.K),
  (AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0) ∧ ∀ i O b, auxDef_5983 X O b → ∃ u : Fin X.n → X.K,
    (∀ l, u l ≠ 0) ∧ O.valuation (f i) ≤ O.valuation (X.aux_sym_219 u) ^ m ∧ (aux_sym_10349 X B O b → ∀ l, O.valuation (u l) = 1)

def numberFieldMvpolyDef : Prop := ∀ (M r N s d : ℕ) (X : AuxNs2966 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (k : Type) [Field k]
  [NumberField k] [Algebra k X.K] (g : Fin s → MvPolynomial (Fin N) k) (x : Fin N → X.K), 0 < X.n →
  AuxNs376.IsLogGeneralTypeInternal g d x X.n → (∀ O b, auxDef_5983 X O b → aux_sym_10349 X B O b → AuxNs376.OffBoundary2 g d x O) → mvpolyDef_62 X B

def auxDef_2756 : Prop := numberFieldDerivationMatrixDef_2 → numberFieldMvpolyDef

def mvpolyDef_122 : Prop := numberFieldMvpolyDef → ∀ (M r e : ℕ) (X : AuxNs2966 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ), 0 < X.n →
  (∀ j, (B j).IsHomogeneous e) → mvpolyAlgHomDef_23 X B e → mvpolyDef_62 X B

def AuxNs896 (m₀ : ℕ → ℕ) : Prop := ∀ (M r : ℕ) (X : AuxNs2966 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ),
  0 < X.n → (∀ j, (B j).IsHomogeneous (e j)) → (∃ j, aeval X.x (B j) ≠ 0) → mvpolyDef_62 X B →
    ∃ f : Fin (X.n + 1) → X.K, (∀ i, X.AuxNs6166 B (m₀ X.n) 0 (f i)) ∧
      AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0

def aevalDef_24 (G : ℕ → ℕ) : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ),
  AuxStruct29 g B e ![] → ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    logHeight y ≤ G g * aux_decl_297 B e y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ∨
      ∃ X : AuxNs2966 M, 0 < X.n ∧ X.AuxNs32 (G g) ∧ AuxNs3351 X.x y ∧
        (∀ ρ, aux_sym_388 g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) ∧ ¬ mvpolyDef_62 X B

def AuxNs5128 : Prop := numberFieldDef_217 → AuxNs376.mvpolyComplexAevalDef_3 → numberFieldMvpolyDef →
  ∀ G G', Lift G G' → aevalDef_24 G → numberFieldMvpolyFinrankDef_74 G'

end aux_sym_5167.AuxNs1180
