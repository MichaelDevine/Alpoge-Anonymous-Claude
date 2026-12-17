module
public import Proofs.MvPolynomial.MvpolyMatrixLinIndep
public import Proofs.MvPolynomial.MvpolyPolyMatrix89

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial MeasureTheory

def integralComplexExpDef_2 {g : ℕ} (M : ℕ) (f : (Fin g → ℂ) → ℂ) (m : Fin g → ℤ) : ℂ :=
  ∫ x in Set.univ.pi (fun _ : Fin g => Set.Icc (0 : ℝ) 1),
    f (fun i => (M : ℂ) * x i) *
      Complex.exp (-(2 * Real.pi * Complex.I) * ∑ i, (m i : ℂ) * x i)

def mvpolyMatrixComplexDef_22 (M : ℕ) {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (G : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ) : (Fin g → ℂ) → ℂ :=
  fun z => aeval (matrixComplexDef_149 M τ z) G

def mvpolyMatrixComplexDef_47 (M l : ℕ) {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (G : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ) :
    (Fin g → Fin (l * M ^ 2)) → ℂ :=
  fun a => integralComplexExpDef_2 M (mvpolyMatrixComplexDef_22 M τ G) fun i => ((a i : ℕ) : ℤ)

def mvpolyMatrixComplexDef_13 : Prop :=
  ∀ (g M j l : ℕ) (G : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ), 0 < M → 1 ≤ l →
    G.IsWeightedHomogeneous (aux_sym_2530 g M) (j, l) → AuxNs1421 τ →
    mvpolyMatrixComplexDef_47 M l τ G = 0 → mvpolyMatrixComplexDef_22 M τ G = 0

def mvpolyMatrixLinIndepDef_2 : Prop :=
  ∀ g M : ℕ, ∃ K : ℝ, ∀ j l : ℕ, 1 ≤ l →
    ∀ s : Finset (MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ),
      (∀ G ∈ s, G.IsWeightedHomogeneous (aux_sym_2530 g M) (j, l)) →
      LinearIndependent ℂ (fun G : s =>
        fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // AuxNs1421 τ} => mvpolyMatrixComplexDef_47 M l τ.1 G.1) →
      (s.card : ℝ) ≤ K * ((j + l + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g)

def auxDef_9832 : Prop :=
  mvpolyMatrixLinIndepDef_3 → mvpolyMatrixComplexDef_13 → mvpolyMatrixLinIndepDef_2 → mvpolyMatrixLinIndepDef

end aux_sym_5167.aux_sym_6953
