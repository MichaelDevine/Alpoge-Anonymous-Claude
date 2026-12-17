import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs11
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs11
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation22

noncomputable section

namespace aux_sym_5167.AuxNs228

open MvPolynomial NumberField Module Height aux_sym_4157 V.aux_sym_956 V.aux_sym_7037

variable (G G' : ℕ → ℕ)

def numberFieldMvpolyFinrankDef_13 : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
    ((P.M + P.r ≤ g ∧ AlgebraicIndependent ℚ (P.x ∘ T) ∧ (∀ b, aux_sym_9536 g (P.x ∘ T) (P.x b)) ∧ ∀ j, aux_sym_388 g (P.g j)) ∧
      m + k + N ≤ g ∧ ∀ i, AuxNs6360 g P.x (f i / P.aux_sym_10671 (P.x ∘ T) ^ m)) →
    (∀ i (O : ValuationSubring P.K) (b : Fin (P.M + 1)), mvpolyAlgHomAevalDef_18 ℚ P.n O → (∀ i, P.x i / P.x b ∈ O) →
      ∃ u : Fin P.n → P.K, P.aux_sym_10671 u ≠ 0 ∧ f i / (P.x b ^ k * P.aux_sym_10671 u ^ m) ∈ O ∧
        ((∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) → ∀ l, O.valuation (u l) = 1)) →
    (∀ i, aux_sym_388 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), AuxNs3351 P.x y →
      aux_sym_6190 (G (g + finrank ℚ F)) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
        m * P.logSumDef_13 y + (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
          (m * (Real.log |(discr F : ℝ)| / finrank ℚ F) + G (g + finrank ℚ F))

def auxDef_9598 : Prop := ∀ (g d : ℕ) (F : Type) [Field F] [CharZero F] (y : Fin (d + 2) → F), d + 2 ≤ g →
  Function.Injective y → y 0 = 0 → y 1 = 1 → ∃ (s : ℕ) (X : aux_sym_7962.AuxNs2938.AuxNs6477 d), g ≤ s ∧ G^[9] s ≤ G' g ∧
    X.AuxStruct302 s X.y ∧ AuxNs3351 X.y y ∧ ¬ aux_sym_6190 (G^[9] s) (y ∘ X.T)

def AuxNs279 : Prop := ∀ (g M : ℕ) (F : Type) [Field F] [CharZero F] (y : Fin (M + 1) → F), M + 2 ≤ g → y 0 = 1 →
  ∃ (s : ℕ) (X : AuxNs2966 M), g ≤ s ∧ G^[9] s ≤ G' g ∧ X.AuxNs32 s ∧ AuxNs3351 X.x y ∧ ¬ aux_sym_6190 (G^[9] s) (y ∘ X.T)

def numberFieldMvpolyFinrankDef_93 : Prop := ∀ (g M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : AuxNs2966 M) (q : X.K), AuxStruct29 g B e p → X.AuxNs32 g → m + k ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → q ≠ 0 → aux_sym_9536 g (X.x ∘ X.T) q → (∀ i, X.AuxNs6166 B m k (aeval X.x (p i) * q)) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), AuxNs3351 X.x y →
    aux_sym_6190 (G (g + finrank ℚ F)) (y ∘ X.T) ∨ logHeight (fun i => aeval y (p i)) ≤
      m * (aux_decl_297 B e y + Real.log |(discr F : ℝ)|) + (k + 1) * logHeight y + G (g + finrank ℚ F)

def mvpolyAevalDef_15 : Prop := ∀ (g M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : AuxNs2966 M) (q : X.K), AuxStruct29 g B e p → X.AuxNs32 g → m + k ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → q ≠ 0 → (∀ i, X.AuxNs6166 B m k (aeval X.x (p i) * q)) →
    ∃ (L : ℕ) (q' : X.K), 0 < L ∧ L ≤ G g ∧ q' ≠ 0 ∧ aux_sym_9536 (G g) (X.x ∘ X.T) q' ∧
      ∀ i, X.AuxNs6166 B (m * L) ((k + 1) * L) (aeval X.x (p i) ^ L * q')

def AuxNs4548 : Prop := ∀ G G', auxDef_9598 G G' → AuxNs279 G G'
def auxDef_5045 : Prop := ∀ G₀ G G' : ℕ → ℕ, (∀ b, G₀ b ≤ G b) → Lift G G' → AuxNs32.AuxNs263 G → numberFieldMvpolyFinrankDef_13 G₀ → numberFieldMvpolyFinrankDef_93 G'
def AuxNs1929 : Prop := ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → aux_sym_7962.Cone.auxDef_1919 G → mvpolyAevalDef_15 G'
def auxDef_6366 : Prop := ∀ G G', Lift G G' → numberFieldMvpolyFinrankDef_93 G → mvpolyAevalDef_15 G → numberFieldMvpolyFinrankDef_5 G'
def auxDef_4231 : Prop := ∀ G G₁ G', aux_sym_8606 G → Lift G₁ G' → AuxNs32.AuxNs263 G → AuxNs279 G G₁ → numberFieldMvpolyFinrankDef_5 G →
  numberFieldMvpolyFinrankDef_30 G'

end aux_sym_5167.AuxNs228
