module
public import Proofs.NumberField.NumberFieldKaehlerMvpoly

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField Module MvPolynomial MeasureTheory

def matrixComplexDerivDef_17 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), AuxNs1421 τ →
    ∀ c : aux_sym_10374 g M, Differentiable ℂ fun z => aux_sym_3667 M τ z c

def matrixDetComplexDef_26 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∀ (b : aux_sym_10374 g M) (z : Fin g → ℂ),
      aux_sym_3667 M τ z b ≠ 0 → ∃ I : Fin g → aux_sym_10374 g M,
        (Matrix.of fun j k : Fin g => fderiv ℂ (fun z => aux_sym_3667 M τ z (I j) / aux_sym_3667 M τ z b) z
                (Pi.single k 1)).det ≠ 0

def numberFieldMvpolyMatrixDef_25 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ →
          ∀ (b : aux_sym_10374 g M) (φ : aux_sym_9361 hM ρ b →+* ℂ),
            (∀ a : L, φ (algebraMap L (aux_sym_9361 hM ρ b) a) = i a) →
            (∀ k : aux_sym_9361 hM ρ b, IsAlgebraic L (k : intermediateFieldMvpolyAlgHomDef_5 hM ρ) →
              ∀ᵐ z, mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ (((k : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) : F) z = φ k) →
            ∃ z : Fin g → ℂ, aux_sym_3667 M τ z b ≠ 0 ∧ ∀ c,
              φ ⟨auxDef_13540 hM ρ c / auxDef_13540 hM ρ b,
                Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩ =
                aux_sym_3667 M τ z c / aux_sym_3667 M τ z b

def numberFieldMvpolyMatrixDef_56 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ →
          ∀ (b : aux_sym_10374 g M) (r : intermediateFieldMvpolyAlgHomDef_5 hM ρ),
            (∃ H : (Fin g → ℂ) → ℂ, DifferentiableOn ℂ H {z | aux_sym_3667 M τ z b ≠ 0} ∧
              ∀ᵐ z, mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ (((r : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) : F) z = H z) → r ∈ aux_sym_9361 hM ρ b

def kaehlerMvpolyMatrixDef : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), AuxNs1421 τ →
    ∀ (L : Type) [Field L] (i : L →+* ℂ) (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F), mvpolyMatrixRingHomDef_8 L i τ M F ρ →
      ∀ (m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g) (r : Fin g → intermediateFieldMvpolyAlgHomDef_5 hM ρ),
        ∃ J : intermediateFieldMvpolyAlgHomDef_5 hM ρ,
          exteriorPower.ιMulti _ g (fun j => KaehlerDifferential.D L _ (r j)) =
            J • m.kaehlerAlgHomCoeffDef L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) ∧
          ∀ᵐ z, mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ (((J : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) : F) z * mvpolyMatrixDetDef_8 hM m i τ (Equiv.refl _) (fun _ => 1) z =
            (Matrix.of fun j k : Fin g => fderiv ℂ (mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ (((r j : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) : F)) z (Pi.single k 1)).det

def numberFieldMvpolyMatrixDef_22 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ → ∀ m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g, m.AuxNs315 →
          ∃ c : ℂ, c ≠ 0 ∧ ∀ᵐ z, mvpolyMatrixDetDef_8 hM m i τ (Equiv.refl _) (fun _ => 1) z = c

def numberFieldMvpolyMatrixDef_51 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ → ∀ m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g, m.AuxNs315 →
          ∃ c : ℂ, c ≠ 0 ∧ ∀ (b : aux_sym_10374 g M) (I : Fin g → aux_sym_10374 g M),
            ∃ J ∈ aux_sym_9361 hM ρ b, kaehlerMvpolyAlgHomDef hM ρ b I = J • m.kaehlerAlgHomCoeffDef L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) ∧
              ∀ᵐ z, c * mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ (((J : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) : F) z = (Matrix.of fun j k : Fin g => fderiv ℂ (fun z => aux_sym_3667 M τ z (I j) / aux_sym_3667 M τ z b) z
                (Pi.single k 1)).det

def auxDef_5250 : Prop :=
  matrixComplexDerivDef_17 → kaehlerMvpolyMatrixDef → numberFieldMvpolyMatrixDef_22 → numberFieldMvpolyMatrixDef_56 →
    numberFieldMvpolyMatrixDef_51

def numberFieldMvpolyMatrixDef_21 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ → ∀ m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g, m.AuxNs315 →
          ∀ b : aux_sym_10374 g M, ∃ (n : ℕ) (a J : Fin n → intermediateFieldMvpolyAlgHomDef_5 hM ρ)
            (I : Fin n → Fin g → aux_sym_10374 g M),
            (∀ k, a k ∈ aux_sym_9361 hM ρ b ∧ J k ∈ aux_sym_9361 hM ρ b ∧
              kaehlerMvpolyAlgHomDef hM ρ b (I k) = J k • m.kaehlerAlgHomCoeffDef L (intermediateFieldMvpolyAlgHomDef_5 hM ρ)) ∧
            ∑ k, a k * J k = 1

def auxDef_12131 : Prop :=
  matrixComplexDerivDef_17 → matrixDetComplexDef_26 → numberFieldMvpolyMatrixDef_25 → numberFieldMvpolyMatrixDef_51 → numberFieldMvpolyMatrixDef_21

def auxDef_7686 : Prop := numberFieldMvpolyMatrixDef_21 → numberFieldMvpolyMatrixDef_55

theorem aux_lem_28716 (h_step_50921 : matrixComplexDerivDef_17) (h_step_877 : matrixDetComplexDef_26)
    (h_step_12801 : numberFieldMvpolyMatrixDef_25) (h_step_3579 : numberFieldMvpolyMatrixDef_56) (h_step_28865 : kaehlerMvpolyMatrixDef)
    (h_step_31251 : numberFieldMvpolyMatrixDef_22) (h_step_42791 : auxDef_5250) (h_step_18378 : auxDef_12131)
    (h_step_53547 : auxDef_7686) : numberFieldMvpolyMatrixDef_55 :=
  h_step_53547 (h_step_18378 h_step_50921 h_step_877 h_step_12801 (h_step_42791 h_step_50921 h_step_28865 h_step_31251 h_step_3579))

def matrixComplexDef_198 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), AuxNs1421 τ →
    ∀ c : aux_sym_10374 g M, AnalyticOnNhd ℂ (fun z => aux_sym_3667 M τ z c) Set.univ

def measureComplexDef_3 : Prop :=
  ∀ (g : ℕ) (f : (Fin g → ℂ) → ℂ), AnalyticOnNhd ℂ f Set.univ → (∃ z, f z ≠ 0) →
    volume {z | f z = 0} = 0

def mvpolyMatrixRingHomDef_21 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), AuxNs1421 τ →
    ∀ (L : Type) [Field L] (i : L →+* ℂ) (Q : MvPolynomial (aux_sym_10374 g M) L),
      Q ∉ mvpolyMatrixIdealDef_10 L i τ M →
        ∀ᵐ z, MvPolynomial.eval₂ i (fun c => aux_sym_3667 M τ z c) Q ≠ 0

def auxDef_8571 : Prop := matrixComplexDef_198 → measureComplexDef_3 → mvpolyMatrixRingHomDef_21

def auxDef_6328 : Prop := matrixComplexDef_198 → mvpolyMatrixRingHomDef_21 → kaehlerMvpolyMatrixDef

def mvpolyMatrixRingHomDef_4 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∀ p : aux_sym_10374 g M → ℂ, p ≠ 0 →
      (∀ P ∈ mvpolyMatrixIdealDef_10 ℂ (RingHom.id ℂ) τ M, MvPolynomial.eval p P = 0) →
        ∃ (z : Fin g → ℂ) (κ : ℂ), κ ≠ 0 ∧ ∀ c, p c = κ * aux_sym_3667 M τ z c

def numberFieldMvpolyMatrixDef_46 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ →
      ∀ (n : ℕ) (r : Fin n → intermediateFieldMvpolyAlgHomDef_5 hM ρ) (c : Fin n → ℂ), c ≠ 0 →
        (∀ᵐ z, ∑ j, c j * mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ (((r j : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) : F) z = 0) →
          ∃ e : Fin n → intermediateFieldMvpolyAlgHomDef_5 hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
            ∑ j, e j * r j = 0

def auxDef_14210 : Prop :=
  matrixComplexDef_61 → matrixComplexDef_198 → mvpolyMatrixRingHomDef_21 → mvpolyMatrixRingHomDef_4 →
    numberFieldMvpolyMatrixDef_46 → numberFieldMvpolyMatrixDef_25

def measureNumberFieldMvpolyDef_2 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ →
          ∀ (b : aux_sym_10374 g M) (φ : aux_sym_9361 hM ρ b →+* ℂ) (z₀ : Fin g → ℂ),
            (∀ a : L, φ (algebraMap L (aux_sym_9361 hM ρ b) a) = i a) →
            (∀ k : aux_sym_9361 hM ρ b, IsAlgebraic L (k : intermediateFieldMvpolyAlgHomDef_5 hM ρ) →
              ∀ᵐ z, mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ (((k : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) : F) z = φ k) →
            aux_sym_3667 M τ z₀ b ≠ 0 →
            (∀ c, φ ⟨auxDef_13540 hM ρ c / auxDef_13540 hM ρ b,
                Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩ =
                aux_sym_3667 M τ z₀ c / aux_sym_3667 M τ z₀ b) →
            ∀ r : intermediateFieldMvpolyAlgHomDef_5 hM ρ, (∃ (H : (Fin g → ℂ) → ℂ) (U : Set (Fin g → ℂ)),
              IsOpen U ∧ z₀ ∈ U ∧ AnalyticOnNhd ℂ H U ∧
                ∀ᵐ z ∂(volume.restrict U), mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ (((r : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) : F) z = H z) →
            ∃ s t : aux_sym_9361 hM ρ b, φ t ≠ 0 ∧ r * t = s

def numberFieldMvpolyMatrixDef : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ →
          ∀ (b : aux_sym_10374 g M) (r : intermediateFieldMvpolyAlgHomDef_5 hM ρ),
            (∃ H : (Fin g → ℂ) → ℂ, AnalyticOnNhd ℂ H {z | aux_sym_3667 M τ z b ≠ 0} ∧
              ∀ᵐ z, mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ (((r : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) : F) z = H z) → r ∈ aux_sym_9361 hM ρ b

def auxDef_11464 : Prop :=
  matrixComplexDef_198 → measureComplexDef_3 → mvpolyMatrixRingHomDef_21 → numberFieldMvpolyMatrixDef_25 →
    measureNumberFieldMvpolyDef_2 → numberFieldMvpolyMatrixDef

def auxDef_4285 : Prop :=
  matrixComplexDef_198 → mvpolyMatrixRingHomDef_21 → kaehlerMvpolyMatrixDef → numberFieldMvpolyMatrixDef_22 →
    numberFieldMvpolyMatrixDef → numberFieldMvpolyMatrixDef_51

def auxDef_5299 : Prop :=
  matrixComplexDef_198 → mvpolyMatrixRingHomDef_21 → matrixDetComplexDef_26 → numberFieldMvpolyMatrixDef_25 → numberFieldMvpolyMatrixDef_51 →
    numberFieldMvpolyMatrixDef_21

theorem aux_lem_18242 (h_step_55697 : matrixComplexDef_61) (hAn : matrixComplexDef_198) (h_step_1423 : measureComplexDef_3)
    (h_step_877 : matrixDetComplexDef_26) (h_step_18518 : mvpolyMatrixRingHomDef_4) (h_step_23585 : numberFieldMvpolyMatrixDef_46)
    (h_step_46249 : measureNumberFieldMvpolyDef_2) (h_step_31251 : numberFieldMvpolyMatrixDef_22)
    (h_step_46407 : auxDef_8571) (h_step_50802 : auxDef_6328) (h_step_42125 : auxDef_14210)
    (h_step_22957 : auxDef_11464) (h_step_42791 : auxDef_4285)
    (h_step_18378 : auxDef_5299) (h_step_53547 : auxDef_7686) : numberFieldMvpolyMatrixDef_55 := by
  have h_step_6393 := h_step_46407 hAn h_step_1423
  have h_step_12801 := h_step_42125 h_step_55697 hAn h_step_6393 h_step_18518 h_step_23585
  exact h_step_53547 (h_step_18378 hAn h_step_6393 h_step_877 h_step_12801 (h_step_42791 hAn h_step_6393 (h_step_50802 hAn h_step_6393) h_step_31251 (h_step_22957 hAn h_step_1423 h_step_6393 h_step_12801 h_step_46249)))

end aux_sym_5167.aux_sym_6953
