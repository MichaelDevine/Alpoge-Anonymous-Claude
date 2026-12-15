module
public import Proofs.CoreArithmetic.PolynomialRingsNs28CoreArithmeticEqPart4
public import Proofs.CoreArithmetic.PolynomialRingsNs28PolyCoeffNat
public import Proofs.MatrixLinear.PolynomialRingsNs28IdealPrimeStruct18
public import Proofs.PolynomialRings.PolynomialRingsNs28InjStruct34
public import Proofs.CoreArithmetic.PolynomialRingsNs28CoreArithmeticStruct70

@[expose] public section

namespace Arithmetic2.AbelianHeights.PolynomialRingsNs28

open TensorProduct

theorem matrix_linear_prop_lem_1270 (h₁ : IsCoreArithmeticEqPred1484)
    (h₂ : IsCoreArithmeticEqPred580) : IsCoreArithmeticEqPred1398 := by
  intro k S K L _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact ⟨h₁ k S K L, h₂ k S K L (h₁ k S K L)⟩

theorem matrix_linear_prop_lem_436 (h₁ : IdealStruct2)
    (h₂ : IdealStruct52) : IdealStruct94 := by
  intro A _ ι φ σ θ W χ e ch hch hχ hint
  exact h₂ A θ W χ e ch hch hχ fun s a => h₁ A _ _ (hint s a)

theorem matrix_linear_prop_lem_2324 (h₁ : IdealPrimeStruct18)
    (h₂ : IsMatrixLinearEqPred380) : IdealPrimeStruct :=
  h₂ h₁

theorem matrix_linear_prop_lem_2260 (h₁ : IdealPrimeStruct)
    (h₂ : IsSubmodulePrimeExistsPred) (h₃ : SubmoduleStruct72) : IdealSubmodulePrimeStruct := by
  intro k A _ _ _ _ _ _ _ σ χ h_step_hyp_55714 h_step_hyp_6842 hch₁ coeff_ne_zero_of_val_lem
  have hV : ∀ P ∈ associatedPrimes A (A ⧸ Ideal.span {h_step_hyp_6842}),
      ¬ ((Submodule.span k (Set.range χ) : Submodule k A) : Set A) ⊆ P := by
    intro P hP h_dvd_hyp_170
    have hP1 : P.height = 1 := h₁ A h_step_hyp_6842 P coeff_ne_zero_of_val_lem hP
    have hprime : P.IsPrime := IsAssociatedPrime.isPrime hP
    have hle : Ideal.span (Set.range χ) ≤ P :=
      Ideal.span_le.mpr fun x hx => h_dvd_hyp_170 (Submodule.subset_span hx)
    have h2 := h_step_hyp_55714 P hprime hle
    rw [hP1] at h2
    exact absurd h2 (by decide)
  obtain ⟨F, hF, hreg⟩ := h₂ k A (A ⧸ Ideal.span {h_step_hyp_6842}) _ hV
  have hbot : Submodule.span k (Set.range χ) ≠ ⊥ := fun h =>
    coeff_ne_zero_of_val_lem ((Submodule.mem_bot k).mp (h ▸ hch₁))
  obtain ⟨c, h_mem_hyp_452, hc0, hcF⟩ := h₃ k A _ F hbot hF
  exact ⟨F, hF, hreg, c, h_mem_hyp_452, hc0, hreg c h_mem_hyp_452 hcF⟩

theorem matrix_linear_prop_lem_952 (h₁ : IdealStruct14)
    (h₂ : MatrixLinearStruct250) : IdealStruct60 := by
  intro A _ a b ha hb hab
  exact h₂ A a b ha hb (h₁ A a b ha hab)

theorem matrix_linear_prop_lem_1672 (h₁ : MvpolyPolyIdealStruct68)
    (h₂ : InjStruct34) (h₃ : IsPolynomialRingsEqPred612)
    (h₄ : IsPolynomialRingsEqPred1468) : IsIdealPrimeInjNePred :=
  h₄ (h₃ h₁ h₂) h₂

theorem matrix_linear_prop_lem_878 (h₁ : CoreArithmeticStruct70) (h₂ : CoreArithmeticStruct412)
    (h₃ : CoreArithmeticStruct114) (h : IsCoreArithmeticEqPred578) : IsIdealExistsPred46 :=
  h h₁ h₂ h₃

theorem matrix_linear_prop_lem_1402 (h₁ : IsIdealExistsPred46) (h₂ : IdealStruct60) :
    IsIdealExistsPred68 := by
  intro D K A _ _ _ _ _ _ _ _ _ _ a b ha hb hab
  obtain ⟨f, hf, hF⟩ := h₁ D K A a b ha hb hab
  refine ⟨f, hf, fun F _ _ hu => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hF F hu
  exact h₂ (F ⊗[D] A) _ _ h1 h2 h3

end Arithmetic2.AbelianHeights.PolynomialRingsNs28
