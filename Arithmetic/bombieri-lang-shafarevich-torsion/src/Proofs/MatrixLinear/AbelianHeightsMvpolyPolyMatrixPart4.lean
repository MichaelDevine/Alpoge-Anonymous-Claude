module
public import Proofs.PolynomialRings.AbelianHeightsMatrixSumMatrixPart2
public import Proofs.CoreArithmetic.AbelianHeightsPolyCoeffNat
public import Proofs.PolynomialRings.AbelianHeightsMatrixDetExists

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex MvPolynomial Filter Topology

def IsMvpolyPolyMatrixExistsPred82 : Prop :=
  ∀ g M : ℕ, 0 < M → ∃ L : ℕ, 0 < L ∧
    ∃ Φ : MvPolynomial (CoreArithmeticNs3768 g M ⊕ Frame g M) ℂ →ₗ[ℂ] ((matrixDef_580 g → ℤ) → ℂ),
      (∀ G T, Φ G T ≠ 0 → ∀ x : Fin g → ℝ, 0 ≤ ∑ p : matrixDef_580 g, (T p : ℝ) * x p.1.1 * x p.1.2) ∧
      (∀ G (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
        HasSum (fun T : matrixDef_580 g → ℤ =>
            Φ G T * exp (2 * Real.pi * I * (∑ p : matrixDef_580 g, (T p : ℂ) * τ p.1.1 p.1.2) / L))
          (aeval (matrixDef_196 M τ) G)) ∧
      (∀ m T, IsAlgebraic ℚ (Φ (monomial m 1) T)) ∧
      ∀ G, (∀ τ, Siegel τ → aeval (matrixDef_196 M τ) G = 0) → Φ G = 0

def IsMvpolyPolySubmoduleEqZeroPred2 : Prop :=
  ∀ g M : ℕ, 0 < M → ∀ G : MvPolynomial (CoreArithmeticNs3768 g M ⊕ Frame g M) ℂ,
    (∀ τ, Siegel τ → aeval (matrixDef_196 M τ) G = 0) →
      G ∈ Submodule.span ℂ {G' | (∀ τ, Siegel τ → aeval (matrixDef_196 M τ) G' = 0) ∧
        ∀ m, IsAlgebraic ℚ (G'.coeff m)}

def IsMvpolyPolyWeightedHomogExistsPred38 : Prop :=
  ∀ g M : ℕ, ∃ K : ℝ, ∀ k : ℕ, 1 ≤ k →
    ∀ s : Finset (MvPolynomial (CoreArithmeticNs3768 g M ⊕ Frame g M) ℂ),
      (∀ G ∈ s, G.IsWeightedHomogeneous (polynomialRingsDef_156 g M) k) →
      LinearIndependent ℂ (fun G : s => fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ} =>
        aeval (matrixDef_196 M τ.1) G.1) →
      (s.card : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2)

def IsMvpolyPolyExistsPred244 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∃ h : MvPolynomial (CoreArithmeticNs3768 g M ⊕ Frame g M) ℂ,
      (∃ τ, Siegel τ ∧ eval (matrixDef_196 M τ) h ≠ 0) ∧
      ∀ x : CoreArithmeticNs3768 g M ⊕ Frame g M → ℂ,
        (∀ G : MvPolynomial (CoreArithmeticNs3768 g M ⊕ Frame g M) ℂ,
          (∀ τ, Siegel τ → eval (matrixDef_196 M τ) G = 0) → eval x G = 0) →
        eval x h ≠ 0 → ∃ τ, Siegel τ ∧ ∃ s : ℂ,
          x = Sum.elim (fun c => s * matrixDef_668 M τ c)
            (fun f => s ^ abelianHeightsDef_282 g * matrixDetMatrixDef_8 M τ f)

namespace MatrixLinearNs262

variable {g M : ℕ} {ε : Type}

def mvpolyPolyIdealDef_58 {σ : Type} (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    Ideal (MvPolynomial σ ℚ) :=
  RingHom.ker (aeval (R := ℚ) fun s (τ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ}) => F s τ.1)

def matrixMatrixDef_120 (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    CoreArithmeticNs3768 g M ⊕ (Frame g M ⊕ ε) → Matrix (Fin g) (Fin g) ℂ → ℂ :=
  Sum.elim (fun c τ => matrixDef_668 M τ c) (Sum.elim (fun f τ => matrixDetMatrixDef_8 M τ f) E)

def mvpolyPolyIdealDef_50 (g M : ℕ) (h_prime_spectrum_hyp_2 : ε → ℕ) : CoreArithmeticNs3768 g M ⊕ (Frame g M ⊕ ε) → ℕ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => abelianHeightsDef_282 g) h_prime_spectrum_hyp_2)

abbrev mvpolyPolyIdealDef_176 (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    Ideal (MvPolynomial (CoreArithmeticNs3768 g M ⊕ (Frame g M ⊕ ε)) ℚ) :=
  mvpolyPolyIdealDef_58 (matrixMatrixDef_120 M E)

abbrev MvpolyPolyMatrixStruct46 (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) : Type :=
  MvPolynomial (CoreArithmeticNs3768 g M ⊕ (Frame g M ⊕ ε)) ℚ ⧸ mvpolyPolyIdealDef_176 M E

def IsAnalyticMatrixEqPred (g M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) (h_prime_spectrum_hyp_2 : ε → ℕ) : Prop :=
  ∃ _ : (mvpolyPolyIdealDef_176 M E).IsPrime,
    (∀ P ∈ mvpolyPolyIdealDef_176 M E, ∀ m,
      weightedHomogeneousComponent (mvpolyPolyIdealDef_50 g M h_prime_spectrum_hyp_2) m P ∈ mvpolyPolyIdealDef_176 M E) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (CoreArithmeticNs3768 g M) ℚ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ mvpolyPolyIdealDef_176 M E) ∧
    (∀ s, ContinuousOn (matrixMatrixDef_120 M E s) {τ | Siegel τ}) ∧
    (∀ Q ∉ mvpolyPolyIdealDef_176 M E, ∀ τ, Siegel τ →
      τ ∈ closure {τ' | Siegel τ' ∧ aeval (fun s => matrixMatrixDef_120 M E s τ') Q ≠ 0}) ∧
    ∀ P Q : MvPolynomial (CoreArithmeticNs3768 g M ⊕ (Frame g M ⊕ ε)) ℚ,
      Q ∉ mvpolyPolyIdealDef_176 M E →
      IsIntegral (MvpolyPolyMatrixStruct46 M E)
        (algebraMap (MvpolyPolyMatrixStruct46 M E) (FractionRing (MvpolyPolyMatrixStruct46 M E))
            (Ideal.Quotient.mk _ P) /
          algebraMap (MvpolyPolyMatrixStruct46 M E) (FractionRing (MvpolyPolyMatrixStruct46 M E))
            (Ideal.Quotient.mk _ Q)) →
      ∃ v : Matrix (Fin g) (Fin g) ℂ → ℂ, ContinuousOn v {τ | Siegel τ} ∧ ∀ τ, Siegel τ →
        aeval (fun s => matrixMatrixDef_120 M E s τ) Q * v τ =
          aeval (fun s => matrixMatrixDef_120 M E s τ) P

def IsMvpolyPolyCoeffExistsPred42 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ f : Frame g M,
    ∃ q : Polynomial (MvPolynomial (CoreArithmeticNs3768 g M) ℚ), q.Monic ∧
      (∀ i, (q.coeff i).IsHomogeneous (abelianHeightsDef_282 g * (q.natDegree - i))) ∧
      ∀ τ, Siegel τ →
        (q.map (aeval (R := ℚ) (matrixDef_668 M τ)).toRingHom).eval (matrixDetMatrixDef_8 M τ f) = 0

def IsMatrixLinearExistsPred84 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    IsAnalyticMatrixEqPred g M (ε := Empty) Empty.elim Empty.elim

end MatrixLinearNs262

open MatrixLinearNs262

def IsMatrixLinearEqPred1692 : Prop := IsMvpolyPolyMatrixExistsPred82 → IsMvpolyPolySubmoduleEqZeroPred2

def IsMatrixLinearEqPred652 : Prop :=
  IsMvpolyPolyMatrixExistsPred82 → IsMatrixDetNormExistsPred10 → IsMatrixDetMemPred8 → IsMatrixExistsPred182 →
    IsMvpolyPolyMatrixExistsPred36 → IsMatrixMemPred12 → IsMvpolyPolyWeightedHomogExistsPred38

def IsMatrixLinearEqPred38 : Prop := IsMvpolyPolyWeightedHomogExistsPred38 → IsMvpolyPolyExistsPred196

def IsMatrixLinearEqPred208 : Prop :=
  IsMatrixNormExistsPred12 → IsMvpolyPolyExistsPred244 → NormSumStruct → IsMvpolyPolyEqZeroPred6 → IsMvpolyPolySubmoduleEqZeroPred2 →
    IsMatrixAbsEventuallyPred → IsContEqPred12 → IsMvpolyPolyContEqPred2 → IsMvpolyPolyCoeffExistsPred42

def IsMatrixLinearEqPred1512 : Prop :=
  IsMvpolyPolyCoeffExistsPred42 → IsMvpolyPolyEqZeroPred6 → IsMatrixAbsEventuallyPred → IsContEqPred12 →
    IsMvpolyPolyContEqPred2 → IsMvpolyPolyContExistsPred → IsMatrixLinearExistsPred84

end Arithmetic2.AbelianHeights
