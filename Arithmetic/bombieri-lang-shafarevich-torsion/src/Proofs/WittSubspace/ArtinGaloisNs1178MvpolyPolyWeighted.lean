module
public import Proofs.WittSubspace.MatrixLinearNs2836MatrixStruct28

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.ArtinGaloisNs1178
open MvPolynomial Arithmetic2.V.EffectiveForm NumberField Height Module

def MvpolyPolyWeightedHomogStruct2 : Prop := ∀ (K : Type) [Field K] [NumberField K] (ι κ : Type) [Fintype ι] [Fintype κ]
  (s m : ℕ) (ζ : K) (x : ι → K) (R : κ → MvPolynomial (Option ι) ℤ), 0 < m → ζ ^ m = 1 →
  (∀ q, Bounded2 s (R q) ∧ (R q).IsWeightedHomogeneous (fun o => o.elim 0 fun _ => 1) 3) →
  logHeight (fun q => aeval (fun o : Option ι => o.elim ζ x) (R q)) ≤ 3 * logHeight x + s * finrank ℚ K

def IsMvpolyPolyMatrixNeZeroPred10 : Prop := ∀ (g M s : ℕ) (R : CoreArithmeticNs3768 g M → MatrixStruct28 g M →
    MatrixStruct28 g M → CoreArithmeticNs3768 g M → MvPolynomial (Option (CoreArithmeticNs3768 g M)) ℤ),
  IsMvpolyPolyPropPred154 s R → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ E₀ : Fin g → MatrixStruct28 g M,
  matrixDetMatrixDef_14 M τ (Subtype.val ∘ E₀) ≠ 0 → ∀ (a : CoreArithmeticNs3768 g M) (κ μ : ℂ)
  (B : Matrix (Fin g) (Fin g) ℂ), κ * matrixDef_668 M τ a ≠ 0 → B.IsSymm →
  (∀ e e', ∑ c, aeval (fun o : Option (CoreArithmeticNs3768 g M) => o.elim (matrixLinearDef_1310 M) fun b =>
      κ * matrixDef_668 M τ b) (R a e e' c) *
    (μ * (κ * matrixDef_668 M τ c) + ∑ j, ∑ k, B j k * matrixDef_900 {j, k} M τ 0 c) = 0) → B = 0

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.ArtinGaloisNs1178
