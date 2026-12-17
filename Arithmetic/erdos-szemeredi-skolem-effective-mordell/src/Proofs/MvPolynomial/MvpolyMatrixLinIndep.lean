module
public import Proofs.MvPolynomial.MvpolyMatrixDet47

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

def aux_sym_2530 (g M : ℕ) : aux_sym_10374 g M ⊕ aux_sym_10374 g M → ℕ × ℕ :=
  Sum.elim (fun _ => (1, 0)) (fun _ => (0, 1))

def matrixComplexDef_149 (M : ℕ) {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    aux_sym_10374 g M ⊕ aux_sym_10374 g M → ℂ :=
  Sum.elim (aux_sym_5297 M τ) fun c => aux_sym_3667 M τ z c

def mvpolyMatrixLinIndepDef : Prop :=
  ∀ g M : ℕ, ∃ K : ℝ, ∀ j l : ℕ,
    ∀ s : Finset (MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ),
      (∀ G ∈ s, G.IsWeightedHomogeneous (aux_sym_2530 g M) (j, l)) →
      LinearIndependent ℂ (fun G : s =>
        fun p : {τ : Matrix (Fin g) (Fin g) ℂ // AuxNs1421 τ} × (Fin g → ℂ) =>
          aeval (matrixComplexDef_149 M p.1.1 p.2) G.1) →
      (s.card : ℝ) ≤ K * ((j + l + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g)

def auxDef_11299 : Prop :=
  mvpolyMatrixLinIndepDef → mvpolyComplexAevalDef_15

end aux_sym_5167.aux_sym_6953
