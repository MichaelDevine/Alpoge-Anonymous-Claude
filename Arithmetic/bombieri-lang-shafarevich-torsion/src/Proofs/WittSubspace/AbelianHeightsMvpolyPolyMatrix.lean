module
public import Proofs.WittSubspace.AbelianHeightsMatrix230
public import Proofs.MatrixLinear.AbelianHeightsMvpolyPolyMatrixPart4

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial MeasureTheory

def mvpolyPolyMatrixDef_24 {g : ℕ} (M : ℕ) (f : (Fin g → ℂ) → ℂ) (m : Fin g → ℤ) : ℂ :=
  ∫ x in Set.univ.pi (fun _ : Fin g => Set.Icc (0 : ℝ) 1),
    f (fun i => (M : ℂ) * x i) *
      Complex.exp (-(2 * Real.pi * Complex.I) * ∑ i, (m i : ℂ) * x i)

def mvpolyPolyDef_564 (M : ℕ) {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (G : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ) : (Fin g → ℂ) → ℂ :=
  fun z => aeval (matrixDef_696 M τ z) G

def mvpolyPolyDef_1276 (M l : ℕ) {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (G : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ) :
    (Fin g → Fin (l * M ^ 2)) → ℂ :=
  fun a => mvpolyPolyMatrixDef_24 M (mvpolyPolyDef_564 M τ G) fun i => ((a i : ℕ) : ℤ)

def IsMvpolyPolyWeightedHomogEqZeroPred : Prop :=
  ∀ (g M j l : ℕ) (G : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ), 0 < M → 1 ≤ l →
    G.IsWeightedHomogeneous (matrixDef_230 g M) (j, l) → Siegel τ →
    mvpolyPolyDef_1276 M l τ G = 0 → mvpolyPolyDef_564 M τ G = 0

def IsMvpolyPolyWeightedHomogExistsPred28 : Prop :=
  ∀ g M : ℕ, ∃ K : ℝ, ∀ j l : ℕ, 1 ≤ l →
    ∀ s : Finset (MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ),
      (∀ G ∈ s, G.IsWeightedHomogeneous (matrixDef_230 g M) (j, l)) →
      LinearIndependent ℂ (fun G : s =>
        fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ} => mvpolyPolyDef_1276 M l τ.1 G.1) →
      (s.card : ℝ) ≤ K * ((j + l + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g)

def IsWittSubspaceEqPred1108 : Prop :=
  IsMvpolyPolyWeightedHomogExistsPred38 → IsMvpolyPolyWeightedHomogEqZeroPred → IsMvpolyPolyWeightedHomogExistsPred28 → IsMvpolyPolyWeightedHomogExistsPred6

end Arithmetic2.AbelianHeights
