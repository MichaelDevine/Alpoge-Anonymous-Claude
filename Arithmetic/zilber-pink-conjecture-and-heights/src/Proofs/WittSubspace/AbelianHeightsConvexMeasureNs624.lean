module
public import Proofs.MatrixLinear.AbelianHeightsMvpolyPolyMatrixPart4

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex MvPolynomial

def ConvexMeasureNs624 {g : ℕ} (T : matrixDef_580 g → ℤ) : Prop :=
  ∀ x : Fin g → ℝ, 0 ≤ ∑ p : matrixDef_580 g, (T p : ℝ) * x p.1.1 * x p.1.2

def sumDef_70 {g : ℕ} (T : matrixDef_580 g → ℤ) : ℤ :=
  ∑ j : Fin g, T ⟨(j, j), le_refl j⟩

def IsMatrixDetExistsPred68 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ζ : CoreArithmeticNs3768 g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) ∧
      (∀ T : Finset (CoreArithmeticNs3768 g M), IsMvpolyPolyAbsLtPred M T → IsMvpolyPolyAbsLtPred M (T.map σ.toEmbedding)) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
        ∃ h : ℂ, h ^ 2 = (matrixMatrixDef_46 γ τ).det ∧
          ∀ c, matrixDef_668 M (matrixMatrixDef_50 γ τ) c = h * ζ c * matrixDef_668 M τ (σ c)

def IsMatrixDetExistsPred46 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ζ : CoreArithmeticNs3768 g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) ∧
      (∀ T : Finset (CoreArithmeticNs3768 g M), IsMvpolyPolyAbsLtPred M T → IsMvpolyPolyAbsLtPred M (T.map σ.toEmbedding)) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
        ∃ h : ℂ, h ^ 2 = (matrixMatrixDef_46 γ τ).det ∧
          (∀ c, matrixDef_668 M (matrixMatrixDef_50 γ τ) c = h * ζ c * matrixDef_668 M τ (σ c)) ∧
          ∀ f : Frame g M, matrixDetMatrixDef_8 M (matrixMatrixDef_50 γ τ) f =
            h ^ abelianHeightsDef_282 g * (∏ s, ζ (f s)) * matrixDetMatrixDef_8 M τ (fun s => σ (f s))

def IsWittSubspaceEqPred840 : Prop :=
  IsMatrixDetExistsPred68 → IsMvpolyPolyDiffOnMemPred → IsMatrixMemPred12 → IsMatrixDetMemPred8 →
    IsMatrixExistsPred26 → IsMatrixDetExistsPred46

def IsMatrixDetNormMemPred : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      ((matrixMatrixDef_50 γ τ).map Complex.im).det =
        (τ.map Complex.im).det / ‖(matrixMatrixDef_46 γ τ).det‖ ^ 2

def IsCardExistsPred24 : Prop :=
  ∀ g : ℕ, ∃ C : ℝ, ∀ X : ℝ, 0 ≤ X → ∃ s : Finset (matrixDef_580 g → ℤ),
    (∀ T, ConvexMeasureNs624 T → (sumDef_70 T : ℝ) ≤ X → T ∈ s) ∧
      (s.card : ℝ) ≤ (C * X + 1) ^ (g * (g + 1) / 2)

def IsMvpolyPolyMatrixExistsPred54 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ L : ℕ, 0 < L → ∃ ρ : ℝ,
    ∀ (k : ℕ) (G : MvPolynomial (CoreArithmeticNs3768 g M) ℂ), 1 ≤ k → G.IsHomogeneous k →
    (∀ (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ζ : CoreArithmeticNs3768 g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) → ∃ a : (matrixDef_580 g → ℤ) → ℂ,
        (∀ T, a T ≠ 0 → ConvexMeasureNs624 T ∧ ρ * k ≤ sumDef_70 T) ∧
        ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
          HasSum (fun T : matrixDef_580 g → ℤ => a T *
              exp (2 * Real.pi * I * (∑ p : matrixDef_580 g, (T p : ℂ) * τ p.1.1 p.1.2) /
                (L : ℕ)))
            (eval (fun c => ζ c * matrixDef_668 M τ (σ c)) G)) →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → eval (matrixDef_668 M τ) G = 0

def IsMvpolyPolyWeightedHomogExistsPred26 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ L : ℕ, 0 < L → ∃ ρ : ℝ,
    ∀ (k : ℕ) (G : MvPolynomial (CoreArithmeticNs3768 g M ⊕ Frame g M) ℂ), 1 ≤ k →
    G.IsWeightedHomogeneous (polynomialRingsDef_156 g M) k →
    (∀ (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ζ : CoreArithmeticNs3768 g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) → ∃ a : (matrixDef_580 g → ℤ) → ℂ,
        (∀ T, a T ≠ 0 → ConvexMeasureNs624 T ∧ ρ * k ≤ sumDef_70 T) ∧
        ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
          HasSum (fun T : matrixDef_580 g → ℤ => a T *
              exp (2 * Real.pi * I * (∑ p : matrixDef_580 g, (T p : ℂ) * τ p.1.1 p.1.2) /
                (L : ℕ)))
            (aeval (Sum.elim (fun c => ζ c * matrixDef_668 M τ (σ c))
              (fun f => (∏ s, ζ (f s)) * matrixDetMatrixDef_8 M τ (fun s => σ (f s)))) G)) →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → aeval (matrixDef_196 M τ) G = 0

def IsMvpolyPolyLinIndepExistsPred2 : Prop :=
  ∀ g M : ℕ, ∃ K : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ s : Finset (MvPolynomial (CoreArithmeticNs3768 g M) ℂ),
    (∀ G ∈ s, G.IsHomogeneous k) →
    LinearIndependent ℂ (fun G : s => fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ} =>
      eval (matrixDef_668 M τ.1) G.1) →
    (s.card : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2)

def IsWittSubspaceEqPred1038 : Prop :=
  IsMatrixDetExistsPred56 → IsMatrixEqPred30 → IsMatrixDetEqPred4 → IsMatrixEqPred50 →
    IsMatrixDetAbsExistsPred → IsMatrixDetMemPred8 → IsMatrixDetExistsPred68

def IsWittSubspaceEqPred8 : Prop :=
  IsMatrixDetExistsPred46 → IsMatrixDetMemPred8 → IsMatrixDetNormMemPred → IsMatrixDetExistsPred42 →
    IsMatrixDetExistsPred20 → IsMatrixExistsPred182 → IsMvpolyPolyMatrixExistsPred36 → IsMvpolyPolyMatrixExistsPred70 → IsMatrixMemPred12 →
      IsMvpolyPolyWeightedHomogExistsPred26

def IsWittSubspaceEqPred876 : Prop := IsMvpolyPolyWeightedHomogExistsPred26 → IsMvpolyPolyMatrixExistsPred54

def IsWittSubspaceEqPred250 : Prop :=
  IsMvpolyPolyMatrixExistsPred82 → IsCardExistsPred24 → IsMvpolyPolyWeightedHomogExistsPred26 → IsMvpolyPolyWeightedHomogExistsPred38

def IsWittSubspaceEqPred1358 : Prop :=
  IsMvpolyPolyMatrixExistsPred82 → IsCardExistsPred24 → IsMvpolyPolyMatrixExistsPred54 → IsMvpolyPolyLinIndepExistsPred2

def IsWittSubspaceEqPred46 : Prop := IsMvpolyPolyLinIndepExistsPred2 → IsMvpolyPolyExistsPred196

theorem witt_subspace_prop_lem_732 (hF : IsMvpolyPolyMatrixExistsPred82) (hC : IsCardExistsPred24)
    (hV : IsMvpolyPolyWeightedHomogExistsPred26) (hN : IsWittSubspaceEqPred876) (hB : IsWittSubspaceEqPred1358)
    (h : IsWittSubspaceEqPred46) : IsMvpolyPolyExistsPred196 :=
  h (hB hF hC (hN hV))

theorem witt_subspace_prop_lem_512 (hF : IsMvpolyPolyMatrixExistsPred82) (hC : IsCardExistsPred24)
    (hV : IsMvpolyPolyWeightedHomogExistsPred26) (h : IsWittSubspaceEqPred250) : IsMvpolyPolyWeightedHomogExistsPred38 :=
  h hF hC hV

def matrixDef_870 {g M : ℕ} (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ζ : CoreArithmeticNs3768 g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    CoreArithmeticNs3768 g M ⊕ Frame g M → ℂ :=
  Sum.elim (fun c => ζ c * matrixDef_668 M τ (σ c))
    (fun f => (∏ s, ζ (f s)) * matrixDetMatrixDef_8 M τ (fun s => σ (f s)))

def IsMatrixHasSumSumExistsPred (g L : ℕ) (t : ℝ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop :=
  ∃ a : (matrixDef_580 g → ℤ) → ℂ, (∀ T, a T ≠ 0 → ConvexMeasureNs624 T ∧ t ≤ sumDef_70 T) ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      HasSum (fun T : matrixDef_580 g → ℤ => a T *
          exp (2 * Real.pi * I * (∑ p : matrixDef_580 g, (T p : ℂ) * τ p.1.1 p.1.2) / L)) (F τ)

def matrixDef_598 {g : ℕ} (k : ℕ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : ℝ :=
  ‖F τ‖ * (τ.map Complex.im).det ^ ((k : ℝ) / 4)

def IsMvpolyPolyMatrixExistsPred120 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∀ (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ζ : CoreArithmeticNs3768 g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
      ∃ (σ' : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ζ' : CoreArithmeticNs3768 g M → ℂ),
        (∀ c, ζ' c ^ (8 * M ^ 2) = 1) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
          ∃ h : ℂ, h ^ 2 = (matrixMatrixDef_46 γ τ).det ∧
            ∀ (k : ℕ) (G : MvPolynomial (CoreArithmeticNs3768 g M ⊕ Frame g M) ℂ),
              G.IsWeightedHomogeneous (polynomialRingsDef_156 g M) k →
              aeval (matrixDef_870 σ ζ (matrixMatrixDef_50 γ τ)) G =
                h ^ k * aeval (matrixDef_870 σ' ζ' τ) G

def IsMvpolyPolyContEqPred : Prop :=
  ∀ (g M : ℕ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ζ : CoreArithmeticNs3768 g M → ℂ)
    (G : MvPolynomial (CoreArithmeticNs3768 g M ⊕ Frame g M) ℂ),
    ContinuousOn (fun τ => aeval (matrixDef_870 σ ζ τ) G) {τ | Siegel τ}

def IsContMatrixNormExistsPred : Prop :=
  ∀ (g : ℕ) (c a : ℝ) (ι : Type) [Finite ι] [Nonempty ι]
    (F : ι → Matrix (Fin g) (Fin g) ℂ → ℂ), 0 < c → 0 ≤ a →
    (∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      ∃ γ ∈ symplecticGroup (Fin g) ℤ, IsMatrixAbsSumLePred c (matrixMatrixDef_50 γ τ)) →
    (∀ i, ContinuousOn (F i) {τ | Siegel τ}) →
    (∀ γ ∈ symplecticGroup (Fin g) ℤ, ∀ i, ∃ j, ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      ‖F i (matrixMatrixDef_50 γ τ)‖ * ((matrixMatrixDef_50 γ τ).map Complex.im).det ^ a =
        ‖F j τ‖ * (τ.map Complex.im).det ^ a) →
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ i (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
      IsMatrixAbsSumLePred c τ → R ≤ ∑ j, (τ j j).im → ‖F i τ‖ * (τ.map Complex.im).det ^ a ≤ ε) →
    ∃ i, ∃ τ₀ : Matrix (Fin g) (Fin g) ℂ, Siegel τ₀ ∧ IsMatrixAbsSumLePred c τ₀ ∧
      ∀ j (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
        ‖F j τ‖ * (τ.map Complex.im).det ^ a ≤ ‖F i τ₀‖ * (τ₀.map Complex.im).det ^ a

def IsMatrixExistsPred42 : Prop :=
  ∀ (g L : ℕ) (c : ℝ), 0 < L → 0 < c → ∃ ρ₀ : ℝ, ∀ (k : ℕ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ)
    (τ₀ : Matrix (Fin g) (Fin g) ℂ), 1 ≤ k → IsMatrixHasSumSumExistsPred g L (ρ₀ * k) F → Siegel τ₀ →
    IsMatrixAbsSumLePred c τ₀ →
    (∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → matrixDef_598 k F τ ≤ matrixDef_598 k F τ₀) →
    F τ₀ = 0

def IsMvpolyPolyMatrixEqZeroPred (g M L : ℕ) (ρ : ℝ) : Prop :=
  ∀ (k : ℕ) (G : MvPolynomial (CoreArithmeticNs3768 g M) ℂ), 1 ≤ k → G.IsHomogeneous k →
    (∀ (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ζ : CoreArithmeticNs3768 g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
      IsMatrixHasSumSumExistsPred g L (ρ * k) (fun τ => eval (fun c => ζ c * matrixDef_668 M τ (σ c)) G)) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → eval (matrixDef_668 M τ) G = 0

def IsMvpolyPolyWeightedHomogExistsPred10 : Prop :=
  ∀ g M L : ℕ, 2 ∣ M → 0 < M → 0 < L → ∀ ρ' : ℝ, IsMvpolyPolyMatrixEqZeroPred g M L ρ' →
    ∃ ρ : ℝ, ∀ c : ℝ, 0 < c → ∀ (k : ℕ) (G : MvPolynomial (CoreArithmeticNs3768 (g + 1) M ⊕
      Frame (g + 1) M) ℂ), 1 ≤ k → G.IsWeightedHomogeneous (polynomialRingsDef_156 (g + 1) M) k →
      (∀ (σ : CoreArithmeticNs3768 (g + 1) M ≃ CoreArithmeticNs3768 (g + 1) M)
        (ζ : CoreArithmeticNs3768 (g + 1) M → ℂ), (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
        IsMatrixHasSumSumExistsPred (g + 1) L (ρ * k) (fun τ => aeval (matrixDef_870 σ ζ τ) G)) →
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (σ : CoreArithmeticNs3768 (g + 1) M ≃ CoreArithmeticNs3768 (g + 1) M)
        (ζ : CoreArithmeticNs3768 (g + 1) M → ℂ), (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
        ∀ τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ, Siegel τ → IsMatrixAbsSumLePred c τ →
          R ≤ ∑ j, (τ j j).im → matrixDef_598 k (fun τ => aeval (matrixDef_870 σ ζ τ) G) τ ≤ ε

def IsWittSubspaceEqPred486 : Prop :=
  IsMvpolyPolyMatrixExistsPred120 → IsMvpolyPolyContEqPred → IsMatrixDetMemPred8 → IsMatrixDetNormMemPred → IsMatrixExistsPred182 →
    IsContMatrixNormExistsPred → IsMatrixExistsPred42 → IsMvpolyPolyWeightedHomogExistsPred10 → IsMvpolyPolyWeightedHomogExistsPred26

def IsWittSubspaceEqPred1418 : Prop := IsMatrixDetExistsPred46 → IsMvpolyPolyMatrixExistsPred120

def IsWittSubspaceEqPred672 : Prop := IsContEqPred12 → IsMvpolyPolyContEqPred2 → IsMvpolyPolyContEqPred

def IsWittSubspaceEqPred1150 : Prop :=
  IsMvpolyPolyMatrixExistsPred70 → IsMatrixMemPred12 → IsMvpolyPolyMatrixExistsPred36 → IsMvpolyPolyWeightedHomogExistsPred10

theorem witt_subspace_prop_lem_636 (matrix_eq_zero_lem_168 : IsMatrixDetExistsPred46) (hG : IsContEqPred12)
    (hP : IsMvpolyPolyContEqPred2) (hA : IsMatrixDetMemPred8) (hI : IsMatrixDetNormMemPred)
    (hR : IsMatrixExistsPred182)
    (hM : IsContMatrixNormExistsPred) (hL : IsMatrixExistsPred42) (hS : IsMvpolyPolyMatrixExistsPred70)
    (hD : IsMatrixMemPred12) (h_step_hyp_7180 : IsMvpolyPolyMatrixExistsPred36) (h_step_hyp_10942 : IsWittSubspaceEqPred1418)
    (h_lt_hyp_1882 : IsWittSubspaceEqPred672) (hC : IsWittSubspaceEqPred1150) (h : IsWittSubspaceEqPred486) :
    IsMvpolyPolyWeightedHomogExistsPred26 :=
  h (h_step_hyp_10942 matrix_eq_zero_lem_168) (h_lt_hyp_1882 hG hP) hA hI hR hM hL (hC hS hD h_step_hyp_7180)

end Arithmetic2.AbelianHeights
