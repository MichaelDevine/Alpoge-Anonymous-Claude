import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs11

noncomputable section

namespace aux_sym_5167.AuxNs228

open MvPolynomial NumberField Module Height V.aux_sym_7037

variable {M r N : ℕ}

def AuxNs2966.AuxNs2938 (X : AuxNs2966 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (m k : ℕ) (v : Fin N → X.K) : Prop :=
  ∃ (s : ℕ) (q : X.K), 0 < s ∧ q ≠ 0 ∧ ∀ i, X.AuxNs6166 B (m * s) (k * s) (v i ^ s * q)

def AuxNs2966.mvpolyDef_343 (X : AuxNs2966 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (a b : ℕ) (v : Fin N → X.K) : Prop :=
  ∀ t, X.AuxNs2938 B (a * t) (b * t + 1) fun i => v i ^ t

def auxDef_163 : Prop := ∀ (M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : AuxNs2966 M)
  (v : Fin N → X.K), (∀ j, (B j).IsHomogeneous (e j)) → (∃ j, aeval X.x (B j) ≠ 0) → X.AuxNs2938 B m k v →
    ∃ q ≠ (0 : X.K), ∀ i, X.AuxNs6166 B (m + 1) (k + (X.n + 1)) (v i * q)

variable (G : ℕ → ℕ)

def numberFieldMvpolyFinrankDef_10 : Prop := ∀ (g M r N a b : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : AuxNs2966 M), AuxStruct29 g B e p → X.AuxNs32 g → a + b ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → (X.mvpolyDef_343 B a b fun i => aeval X.x (p i)) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), AuxNs3351 X.x y →
    aux_sym_6190 (G (g + finrank ℚ F)) (y ∘ X.T) ∨ logHeight (fun i => aeval y (p i)) ≤
      (a + 1 / (g + 1) : ℝ) * (aux_decl_297 B e y + Real.log |(discr F : ℝ)|) + (b + 1 / (g + 1) : ℝ) * logHeight y +
        G (g + finrank ℚ F)

def numberFieldMvpolyFinrankDef_105 : Prop := ∀ (g M r N a b : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ), AuxStruct29 g B e p → a + b ≤ g →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    (∀ X : AuxNs2966 M, 0 < X.n → AuxNs3351 X.x y → (∀ ρ, aux_sym_388 g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) →
      X.mvpolyDef_343 B a b fun i => aeval X.x (p i)) →
    logHeight (fun i => aeval y (p i)) ≤ (a + 1 / (g + 1) : ℝ) * (aux_decl_297 B e y + Real.log |(discr F : ℝ)|) +
      (b + 1 / (g + 1) : ℝ) * logHeight y + G (g + finrank ℚ F)

def computableDef_189 : Prop := Computable (aux_sym_1727 const) ∧ numberFieldMvpolyFinrankDef_10 (aux_sym_1727 const) ∧ numberFieldMvpolyFinrankDef_105 (aux_sym_1727 const)

end aux_sym_5167.AuxNs228
