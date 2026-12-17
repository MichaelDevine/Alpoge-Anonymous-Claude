import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs11

noncomputable section

namespace aux_sym_5167.AuxNs3108

open MvPolynomial NumberField Module Height V.aux_sym_956 V.aux_sym_7037 AuxNs228

variable {M : ℕ}

def aux_sym_343 (X : AuxNs2966 M) (u : Fin X.n → X.K) : X.K := (Matrix.of fun i j => X.D j (u i)).det

def AuxNs315 (X : AuxNs2966 M) (m : ℕ) (f : X.K) : Prop := ∀ O : ValuationSubring X.K, mvpolyAlgHomAevalDef_18 ℚ X.n O →
  ∃ u : Fin X.n → X.K, (∀ l, u l ∈ O) ∧ aux_sym_343 X u ≠ 0 ∧ f / aux_sym_343 X u ^ m ∈ O

def aux_sym_6058 (X : AuxNs2966 M) (m : ℕ) : Prop := ∃ q : X.K, q ≠ 0 ∧ ∀ i, AuxNs315 X m (X.x i * q)

def aux_decl_108 (E : Set (MvPolynomial (Fin (M + 1)) ℤ)) (ρ : MvPolynomial (Fin (M + 1)) ℤ) (F : Type) [Field F] :
    Set (Fin (M + 1) → F) := {z | z 0 = 1 ∧ (∀ P ∈ E, aeval z P = 0) ∧ aeval z ρ ≠ 0}

variable (G : ℕ → ℕ)

def numberFieldMvpolyFinrankDef_23 : Prop := ∀ (g M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : AuxNs2966 M) (q : X.K), AuxStruct29 g B e p → X.AuxNs32 g → m + k ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → q ≠ 0 → (∀ i, X.AuxNs6166 B m k (aeval X.x (p i) * q)) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), AuxNs3351 X.x y →
    aux_sym_6190 (G g) (y ∘ X.T) ∨ logHeight (fun i => aeval y (p i)) ≤ m * aux_decl_297 B e y +
      (k + 1 / (g + 1) : ℝ) * logHeight y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def numberFieldMvpolyFinrankDef_109 : Prop := ∀ (g M : ℕ) (E : Set (MvPolynomial (Fin (M + 1)) ℤ)) (ρ : MvPolynomial (Fin (M + 1)) ℤ),
  M ≤ g → (∀ P ∈ E, aux_sym_388 g P) → (∀ (F : Type) [Field F] [NumberField F], (aux_decl_108 E ρ F).Finite) →
  (∀ X : AuxNs2966 M, 2 ≤ X.n → X.x ∈ aux_decl_108 E ρ X.K → ∃ m ≤ g, aux_sym_6058 X m) →
  ∀ (F : Type) [Field F] [NumberField F], ∀ y ∈ aux_decl_108 E ρ F,
    logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def AuxNs3439 : Prop := (numberFieldMvpolyFinrankDef_23 fun g => ack 18 (g + 5)) ∧ numberFieldMvpolyFinrankDef_109 fun g => ack 20 (g + 5)

end aux_sym_5167.AuxNs3108
