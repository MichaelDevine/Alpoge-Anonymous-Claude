import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs11
import Proofs.Measure.MeasureIntegrableIntegral13

noncomputable section

namespace aux_sym_5167.AuxNs3700

open MvPolynomial NumberField Module Height IsDedekindDomain Filter V.aux_sym_7037 AuxNs228 AuxNs5459

variable {M r s : ℕ}

def auxDef_13294 (X : AuxNs2966 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) : ENNReal :=
  limsup (fun m : ℕ => X.n.factorial * (Module.rank ℚ (Submodule.span ℚ {f | X.AuxNs6166 B m 0 f})).toENat /
    (m : ENNReal) ^ X.n) atTop

def AuxNs296 {N : ℕ} (S : Set (AuxStruct22 N)) (c : ℝ) : Prop := ∀ f : ℂ → AuxStruct22 N, DifferentiableOn ℂ f (Metric.ball 0 1) →
  (∀ z ∈ Metric.ball (0 : ℂ) 1, f z ∈ S) → aux_decl_566 (f 0) (deriv f 0) ≤ c

def aux_sym_42 {R : Type} [CommRing R] (θ : R) (y : Fin (M + 1) → R) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) : R :=
  aeval (fun o : Option (Fin (M + 1)) => o.elim θ y) P

def AuxNs2025 (g e : ℕ) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) : Prop :=
  P.IsWeightedHomogeneous (fun o => o.elim 0 fun _ => 1) e ∧ aux_sym_388 g P

def aux_decl_194 {R : Type} [CommRing R] (θ : R) (E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ)
    (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ) : Set (Fin (M + 1) → R) :=
  {y | y ≠ 0 ∧ (∀ i, aux_sym_42 θ y (E i) = 0) ∧ ∃ j, aux_sym_42 θ y (B j) ≠ 0}

def auxDef_20 {F : Type} [Field F] [NumberField F] (θ : F) (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ)
    (e : Fin r → ℕ) (y : Fin (M + 1) → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∀ j, ∃ b, v.valuation F (aux_sym_42 θ y (B j)) < v.valuation F (y b) ^ e j),
    Real.log (Ideal.absNorm v.asIdeal)

variable (G : ℕ → ℕ)

def numberFieldMvpolyFinrankDef_89 : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ), AuxStruct29 g B e ![] →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    (∀ X : AuxNs2966 M, 0 < X.n → AuxNs3351 X.x y → (∀ ρ, aux_sym_388 g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) →
      1 ≤ g * auxDef_13294 X B) →
    logHeight y ≤ G (g + finrank ℚ F) * (1 + aux_decl_297 B e y + Real.log |(discr F : ℝ)|)

def numberFieldMvpolyFinrankDef_81 : Prop := ∀ (g M r s : ℕ) (E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ) (a : Fin s → ℕ)
  (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ) (e : Fin r → ℕ), M + r ≤ g → (∀ i, AuxNs2025 g (a i) (E i)) →
  (∀ j, AuxNs2025 g (e j) (B j)) → ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (θ : 𝓞 F),
    aux_sym_6190 g ![(θ : F)] → AuxNs296 (aux_decl_194 (σ θ) E B) g → ∀ y ∈ aux_decl_194 (θ : F) E B,
      logHeight y ≤ G (g + finrank ℚ F) * (1 + auxDef_20 (θ : F) B e y + Real.log |(discr F : ℝ)|)

def AuxNs3439 : Prop := Computable (aux_sym_1727^[2] const) ∧ numberFieldMvpolyFinrankDef_89 (aux_sym_1727^[2] const) ∧ numberFieldMvpolyFinrankDef_81 (aux_sym_1727^[2] const)

end aux_sym_5167.AuxNs3700
