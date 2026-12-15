module
public import Proofs.PolynomialRings.AbelianHeightsMatrix878

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

def matrixDef_230 (g M : ℕ) : CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → ℕ × ℕ :=
  Sum.elim (fun _ => (1, 0)) (fun _ => (0, 1))

def matrixDef_696 (M : ℕ) {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → ℂ :=
  Sum.elim (matrixDef_484 M τ) fun c => matrixDef_362 M τ z c

def IsMvpolyPolyWeightedHomogExistsPred6 : Prop :=
  ∀ g M : ℕ, ∃ K : ℝ, ∀ j l : ℕ,
    ∀ s : Finset (MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ),
      (∀ G ∈ s, G.IsWeightedHomogeneous (matrixDef_230 g M) (j, l)) →
      LinearIndependent ℂ (fun G : s =>
        fun p : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ} × (Fin g → ℂ) =>
          aeval (matrixDef_696 M p.1.1 p.2) G.1) →
      (s.card : ℝ) ≤ K * ((j + l + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g)

def IsWittSubspaceEqPred1266 : Prop :=
  IsMvpolyPolyWeightedHomogExistsPred6 → IsMvpolyPolyExistsPred272

end Arithmetic2.AbelianHeights
