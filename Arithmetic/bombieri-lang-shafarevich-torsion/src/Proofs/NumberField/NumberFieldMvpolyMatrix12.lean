module
public import Proofs.NumberField.NumberFieldMvpolyMatrix23

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs2675
open MvPolynomial aux_sym_5167.V.aux_sym_7037 NumberField Height Module

def numberFieldMvpolyFinrankDef_17 : Prop := ∀ (K : Type) [Field K] [NumberField K] (ι κ : Type) [Fintype ι] [Fintype κ]
  (s m : ℕ) (ζ : K) (x : ι → K) (R : κ → MvPolynomial (Option ι) ℤ), 0 < m → ζ ^ m = 1 →
  (∀ q, aux_sym_388 s (R q) ∧ (R q).IsWeightedHomogeneous (fun o => o.elim 0 fun _ => 1) 3) →
  logHeight (fun q => aeval (fun o : Option ι => o.elim ζ x) (R q)) ≤ 3 * logHeight x + s * finrank ℚ K

def mvpolyMatrixComplexDef_36 : Prop := ∀ (g M s : ℕ) (R : aux_sym_10374 g M → auxDef_3815 g M →
    auxDef_3815 g M → aux_sym_10374 g M → MvPolynomial (Option (aux_sym_10374 g M)) ℤ),
  mvpolyOptionAevalDef_10 s R → ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∀ E₀ : Fin g → auxDef_3815 g M,
  matrixDetComplexDef_47 M τ (Subtype.val ∘ E₀) ≠ 0 → ∀ (a : aux_sym_10374 g M) (κ μ : ℂ)
  (B : Matrix (Fin g) (Fin g) ℂ), κ * matrixComplexDef_138 M τ a ≠ 0 → B.IsSymm →
  (∀ e e', ∑ c, aeval (fun o : Option (aux_sym_10374 g M) => o.elim (auxDef_11426 M) fun b =>
      κ * matrixComplexDef_138 M τ b) (R a e e' c) *
    (μ * (κ * matrixComplexDef_138 M τ c) + ∑ j, ∑ k, B j k * matrixComplexMultisetDef_6 {j, k} M τ 0 c) = 0) → B = 0

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs2675
