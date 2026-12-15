import Proofs.CoreArithmetic.GenusSmooth2

noncomputable section

namespace Arithmetic2.MilnorWood.Genus

variable {X : Type} {n g : ℕ}

def contSumDef_12 (C : X → CoreArithmeticNs2430 ℂ g) (P : Finset (ℕ × ℕ)) (W : ℕ) (x : X) : ℝ :=
  Real.log (cont_measurable_norm_eq_lem (fun (p : P) x => (C x).c p.1.1 p.1.2 ^ (W / p.1.2)) x)

structure CoreArithmeticStruct34 [TopologicalSpace X] (U : MatrixLinearNs626 X n) (C : X → CoreArithmeticNs2430 ℂ g) (G : Finset ℕ) (ψ : X → ℝ) :
    Prop where
  pos : 0 < g
  fibre : ∀ x, (C x).CoreArithmeticModelNs ∧ (C x).PolynomialRingsNs34 ∧ (C x).PolynomialRingsNs74 ∧ (C x).card_le_of_prime_lem_16 = G ∧ IsIntegrallyClosed (C x).ring
  matrix_linear_prop_of_norm_lem_16 : ∀ j w, U.MatrixLinearNs1264 fun x => (C x).c j w
  core_arithmetic_prop_of_prime_lem_8 : U.ConvexMeasureAlgebraNs ψ
  model : ∀ σ, U.IsMvpolyPolyCoeffEqZeroPred2 σ → ∃ N e C', IsModel (C ∘ σ) N e C' ∧ IsLogNormAbsEventuallyPred σ ψ (-e / N)

def IsCoreArithmeticExistsPred496 (U : MatrixLinearNs626 X n) (C : X → CoreArithmeticNs2430 ℂ g) (P : Finset (ℕ × ℕ)) (W : ℕ) : Prop :=
  0 < W ∧ (∀ p ∈ P, p.2 ∣ W) ∧ ∀ x ∈ U.Ω, ∃ p ∈ P, (C x).c p.1 p.2 ≠ 0

def IsSumMemPred14 : Prop := ∀ (n g W : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X (n + 1)) (C : X → CoreArithmeticNs2430 ℂ g)
  (G : Finset ℕ) (ψ : X → ℝ) (P : Finset (ℕ × ℕ)), U.IsMatrixLinearEqPred1430 → CoreArithmeticStruct34 U C G ψ → IsCoreArithmeticExistsPred496 U C P W →
    ∀ ε > (0 : ℝ), U.EffectiveForm (((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ) • ψ - contSumDef_12 C P W + ε • U.α)

def IsCoreArithmeticMemPred46 : Prop := ∀ (g : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X 1) (C : X → CoreArithmeticNs2430 ℂ g) (G : Finset ℕ)
  (ψ : X → ℝ), U.IsMatrixLinearEqPred1430 → CoreArithmeticStruct34 U C G ψ → U.Le ψ 0 → ∀ x ∈ U.Ω, ∀ x' ∈ U.Ω, C x = C x'

end Arithmetic2.MilnorWood.Genus
