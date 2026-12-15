module
public import Proofs.AbelianHeights.MvpolyPoly1234

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField Module MvPolynomial MeasureTheory

def IsDiffMatrixEqPred : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
    ∀ c : CoreArithmeticNs3768 g M, Differentiable ℂ fun z => matrixDef_362 M τ z c

def IsMatrixDetDerivExistsPred : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ (b : CoreArithmeticNs3768 g M) (z : Fin g → ℂ),
      matrixDef_362 M τ z b ≠ 0 → ∃ I : Fin g → CoreArithmeticNs3768 g M,
        (Matrix.of fun j k : Fin g => fderiv ℂ (fun z => matrixDef_362 M τ z (I j) / matrixDef_362 M τ z b) z
                (Pi.single k 1)).det ≠ 0

def IsMvpolyPolyMatrixExistsPred68 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ →
          ∀ (b : CoreArithmeticNs3768 g M) (φ : mvpolyPolyDef_1234 hM ρ b →+* ℂ),
            (∀ a : L, φ (algebraMap L (mvpolyPolyDef_1234 hM ρ b) a) = i a) →
            (∀ k : mvpolyPolyDef_1234 hM ρ b, IsAlgebraic L (k : mvpolyPolyDef_804 hM ρ) →
              ∀ᵐ z, mvpolyPolyDef_1036 i τ (Equiv.refl _) (fun _ => 1) ρ (((k : mvpolyPolyDef_804 hM ρ)) : F) z = φ k) →
            ∃ z : Fin g → ℂ, matrixDef_362 M τ z b ≠ 0 ∧ ∀ c,
              φ ⟨IsDiffMatrixMatrixEventuallyPred hM ρ c / IsDiffMatrixMatrixEventuallyPred hM ρ b,
                Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩ =
                matrixDef_362 M τ z c / matrixDef_362 M τ z b

def IsMvpolyPolyMatrixExistsPred156 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ →
          ∀ (b : CoreArithmeticNs3768 g M) (r : mvpolyPolyDef_804 hM ρ),
            (∃ H : (Fin g → ℂ) → ℂ, DifferentiableOn ℂ H {z | matrixDef_362 M τ z b ≠ 0} ∧
              ∀ᵐ z, mvpolyPolyDef_1036 i τ (Equiv.refl _) (fun _ => 1) ρ (((r : mvpolyPolyDef_804 hM ρ)) : F) z = H z) → r ∈ mvpolyPolyDef_1234 hM ρ b

def IsMvpolyPolyMatrixExistsPred116 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
    ∀ (L : Type) [Field L] (i : L →+* ℂ) (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F), IsMvpolyPolyPropPred40 L i τ M F ρ →
      ∀ (m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g) (r : Fin g → mvpolyPolyDef_804 hM ρ),
        ∃ J : mvpolyPolyDef_804 hM ρ,
          exteriorPower.ιMulti _ g (fun j => KaehlerDifferential.D L _ (r j)) =
            J • m.primeSpectrumCoeffDef L (mvpolyPolyDef_804 hM ρ) ∧
          ∀ᵐ z, mvpolyPolyDef_1036 i τ (Equiv.refl _) (fun _ => 1) ρ (((J : mvpolyPolyDef_804 hM ρ)) : F) z * mvpolyPolyDef_400 hM m i τ (Equiv.refl _) (fun _ => 1) z =
            (Matrix.of fun j k : Fin g => fderiv ℂ (mvpolyPolyDef_1036 i τ (Equiv.refl _) (fun _ => 1) ρ (((r j : mvpolyPolyDef_804 hM ρ)) : F)) z (Pi.single k 1)).det

def IsMvpolyPolyMatrixExistsPred52 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ → ∀ m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g, m.Regular2 →
          ∃ c : ℂ, c ≠ 0 ∧ ∀ᵐ z, mvpolyPolyDef_400 hM m i τ (Equiv.refl _) (fun _ => 1) z = c

def IsMvpolyPolyMatrixExistsPred132 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ → ∀ m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g, m.Regular2 →
          ∃ c : ℂ, c ≠ 0 ∧ ∀ (b : CoreArithmeticNs3768 g M) (I : Fin g → CoreArithmeticNs3768 g M),
            ∃ J ∈ mvpolyPolyDef_1234 hM ρ b, mvpolyPolyDef_510 hM ρ b I = J • m.primeSpectrumCoeffDef L (mvpolyPolyDef_804 hM ρ) ∧
              ∀ᵐ z, c * mvpolyPolyDef_1036 i τ (Equiv.refl _) (fun _ => 1) ρ (((J : mvpolyPolyDef_804 hM ρ)) : F) z = (Matrix.of fun j k : Fin g => fderiv ℂ (fun z => matrixDef_362 M τ z (I j) / matrixDef_362 M τ z b) z
                (Pi.single k 1)).det

def IsSchemesCurvesEqPred156 : Prop :=
  IsDiffMatrixEqPred → IsMvpolyPolyMatrixExistsPred116 → IsMvpolyPolyMatrixExistsPred52 → IsMvpolyPolyMatrixExistsPred156 →
    IsMvpolyPolyMatrixExistsPred132

def IsMvpolyPolyMatrixExistsPred48 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ → ∀ m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g, m.Regular2 →
          ∀ b : CoreArithmeticNs3768 g M, ∃ (n : ℕ) (a J : Fin n → mvpolyPolyDef_804 hM ρ)
            (I : Fin n → Fin g → CoreArithmeticNs3768 g M),
            (∀ k, a k ∈ mvpolyPolyDef_1234 hM ρ b ∧ J k ∈ mvpolyPolyDef_1234 hM ρ b ∧
              mvpolyPolyDef_510 hM ρ b (I k) = J k • m.primeSpectrumCoeffDef L (mvpolyPolyDef_804 hM ρ)) ∧
            ∑ k, a k * J k = 1

def IsSchemesCurvesEqPred342 : Prop :=
  IsDiffMatrixEqPred → IsMatrixDetDerivExistsPred → IsMvpolyPolyMatrixExistsPred68 → IsMvpolyPolyMatrixExistsPred132 → IsMvpolyPolyMatrixExistsPred48

def IsSchemesCurvesEqPred228 : Prop := IsMvpolyPolyMatrixExistsPred48 → IsMvpolyPolyMatrixExistsPred152

theorem schemes_curves_prop_lem_1442 (h_step_hyp_57534 : IsDiffMatrixEqPred) (h_step_hyp_1060 : IsMatrixDetDerivExistsPred)
    (h_step_hyp_14516 : IsMvpolyPolyMatrixExistsPred68) (h_step_hyp_4060 : IsMvpolyPolyMatrixExistsPred156) (h_step_hyp_32752 : IsMvpolyPolyMatrixExistsPred116)
    (h_step_hyp_35448 : IsMvpolyPolyMatrixExistsPred52) (h_exists_hyp_344 : IsSchemesCurvesEqPred156) (h_step_hyp_20774 : IsSchemesCurvesEqPred342)
    (h_step_hyp_60506 : IsSchemesCurvesEqPred228) : IsMvpolyPolyMatrixExistsPred152 :=
  h_step_hyp_60506 (h_step_hyp_20774 h_step_hyp_57534 h_step_hyp_1060 h_step_hyp_14516 (h_exists_hyp_344 h_step_hyp_57534 h_step_hyp_32752 h_step_hyp_35448 h_step_hyp_4060))

def IsAnalyticMatrixEqPred : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
    ∀ c : CoreArithmeticNs3768 g M, AnalyticOnNhd ℂ (fun z => matrixDef_362 M τ z c) Set.univ

def IsAnalyticAbsExistsPred2 : Prop :=
  ∀ (g : ℕ) (f : (Fin g → ℂ) → ℂ), AnalyticOnNhd ℂ f Set.univ → (∃ z, f z ≠ 0) →
    volume {z | f z = 0} = 0

def IsMvpolyPolyMatrixNeZeroPred8 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
    ∀ (L : Type) [Field L] (i : L →+* ℂ) (Q : MvPolynomial (CoreArithmeticNs3768 g M) L),
      Q ∉ mvpolyPolyIdealDef_176 L i τ M →
        ∀ᵐ z, MvPolynomial.eval₂ i (fun c => matrixDef_362 M τ z c) Q ≠ 0

def IsSchemesCurvesEqPred258 : Prop := IsAnalyticMatrixEqPred → IsAnalyticAbsExistsPred2 → IsMvpolyPolyMatrixNeZeroPred8

def IsSchemesCurvesEqPred184 : Prop := IsAnalyticMatrixEqPred → IsMvpolyPolyMatrixNeZeroPred8 → IsMvpolyPolyMatrixExistsPred116

def IsMvpolyPolyMatrixExistsPred12 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ p : CoreArithmeticNs3768 g M → ℂ, p ≠ 0 →
      (∀ P ∈ mvpolyPolyIdealDef_176 ℂ (RingHom.id ℂ) τ M, MvPolynomial.eval p P = 0) →
        ∃ (z : Fin g → ℂ) (κ : ℂ), κ ≠ 0 ∧ ∀ c, p c = κ * matrixDef_362 M τ z c

def IsMvpolyPolyMatrixExistsPred118 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ →
      ∀ (n : ℕ) (r : Fin n → mvpolyPolyDef_804 hM ρ) (c : Fin n → ℂ), c ≠ 0 →
        (∀ᵐ z, ∑ j, c j * mvpolyPolyDef_1036 i τ (Equiv.refl _) (fun _ => 1) ρ (((r j : mvpolyPolyDef_804 hM ρ)) : F) z = 0) →
          ∃ e : Fin n → mvpolyPolyDef_804 hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
            ∑ j, e j * r j = 0

def IsSchemesCurvesEqPred392 : Prop :=
  IsMatrixExistsPred62 → IsAnalyticMatrixEqPred → IsMvpolyPolyMatrixNeZeroPred8 → IsMvpolyPolyMatrixExistsPred12 →
    IsMvpolyPolyMatrixExistsPred118 → IsMvpolyPolyMatrixExistsPred68

def IsMvpolyPolyMatrixExistsPred104 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ →
          ∀ (b : CoreArithmeticNs3768 g M) (φ : mvpolyPolyDef_1234 hM ρ b →+* ℂ) (z₀ : Fin g → ℂ),
            (∀ a : L, φ (algebraMap L (mvpolyPolyDef_1234 hM ρ b) a) = i a) →
            (∀ k : mvpolyPolyDef_1234 hM ρ b, IsAlgebraic L (k : mvpolyPolyDef_804 hM ρ) →
              ∀ᵐ z, mvpolyPolyDef_1036 i τ (Equiv.refl _) (fun _ => 1) ρ (((k : mvpolyPolyDef_804 hM ρ)) : F) z = φ k) →
            matrixDef_362 M τ z₀ b ≠ 0 →
            (∀ c, φ ⟨IsDiffMatrixMatrixEventuallyPred hM ρ c / IsDiffMatrixMatrixEventuallyPred hM ρ b,
                Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩ =
                matrixDef_362 M τ z₀ c / matrixDef_362 M τ z₀ b) →
            ∀ r : mvpolyPolyDef_804 hM ρ, (∃ (H : (Fin g → ℂ) → ℂ) (U : Set (Fin g → ℂ)),
              IsOpen U ∧ z₀ ∈ U ∧ AnalyticOnNhd ℂ H U ∧
                ∀ᵐ z ∂(volume.restrict U), mvpolyPolyDef_1036 i τ (Equiv.refl _) (fun _ => 1) ρ (((r : mvpolyPolyDef_804 hM ρ)) : F) z = H z) →
            ∃ s t : mvpolyPolyDef_1234 hM ρ b, φ t ≠ 0 ∧ r * t = s

def IsMvpolyPolyMatrixExistsPred4 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ →
          ∀ (b : CoreArithmeticNs3768 g M) (r : mvpolyPolyDef_804 hM ρ),
            (∃ H : (Fin g → ℂ) → ℂ, AnalyticOnNhd ℂ H {z | matrixDef_362 M τ z b ≠ 0} ∧
              ∀ᵐ z, mvpolyPolyDef_1036 i τ (Equiv.refl _) (fun _ => 1) ρ (((r : mvpolyPolyDef_804 hM ρ)) : F) z = H z) → r ∈ mvpolyPolyDef_1234 hM ρ b

def IsSchemesCurvesEqPred332 : Prop :=
  IsAnalyticMatrixEqPred → IsAnalyticAbsExistsPred2 → IsMvpolyPolyMatrixNeZeroPred8 → IsMvpolyPolyMatrixExistsPred68 →
    IsMvpolyPolyMatrixExistsPred104 → IsMvpolyPolyMatrixExistsPred4

def IsSchemesCurvesEqPred128 : Prop :=
  IsAnalyticMatrixEqPred → IsMvpolyPolyMatrixNeZeroPred8 → IsMvpolyPolyMatrixExistsPred116 → IsMvpolyPolyMatrixExistsPred52 →
    IsMvpolyPolyMatrixExistsPred4 → IsMvpolyPolyMatrixExistsPred132

def IsSchemesCurvesEqPred158 : Prop :=
  IsAnalyticMatrixEqPred → IsMvpolyPolyMatrixNeZeroPred8 → IsMatrixDetDerivExistsPred → IsMvpolyPolyMatrixExistsPred68 → IsMvpolyPolyMatrixExistsPred132 →
    IsMvpolyPolyMatrixExistsPred48

theorem schemes_curves_prop_lem_882 (h_step_hyp_62912 : IsMatrixExistsPred62) (hAn : IsAnalyticMatrixEqPred) (h_step_hyp_1640 : IsAnalyticAbsExistsPred2)
    (h_step_hyp_1060 : IsMatrixDetDerivExistsPred) (h_step_hyp_20934 : IsMvpolyPolyMatrixExistsPred12) (h_step_hyp_26658 : IsMvpolyPolyMatrixExistsPred118)
    (h_step_hyp_52250 : IsMvpolyPolyMatrixExistsPred104) (h_step_hyp_35448 : IsMvpolyPolyMatrixExistsPred52)
    (h_step_hyp_52428 : IsSchemesCurvesEqPred258) (h_step_hyp_57386 : IsSchemesCurvesEqPred184) (h_step_hyp_47638 : IsSchemesCurvesEqPred392)
    (h_step_hyp_25966 : IsSchemesCurvesEqPred332) (h_exists_hyp_344 : IsSchemesCurvesEqPred128)
    (h_step_hyp_20774 : IsSchemesCurvesEqPred158) (h_step_hyp_60506 : IsSchemesCurvesEqPred228) : IsMvpolyPolyMatrixExistsPred152 := by
  have h_eq_hyp_1110 := h_step_hyp_52428 hAn h_step_hyp_1640
  have h_step_hyp_14516 := h_step_hyp_47638 h_step_hyp_62912 hAn h_eq_hyp_1110 h_step_hyp_20934 h_step_hyp_26658
  exact h_step_hyp_60506 (h_step_hyp_20774 hAn h_eq_hyp_1110 h_step_hyp_1060 h_step_hyp_14516 (h_exists_hyp_344 hAn h_eq_hyp_1110 (h_step_hyp_57386 hAn h_eq_hyp_1110) h_step_hyp_35448 (h_step_hyp_25966 hAn h_step_hyp_1640 h_eq_hyp_1110 h_step_hyp_14516 h_step_hyp_52250)))

end Arithmetic2.AbelianHeights
