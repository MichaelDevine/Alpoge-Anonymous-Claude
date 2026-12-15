module
public import Proofs.WittSubspace.MatrixLinearNs2836MatrixStruct28
public import Proofs.CoreArithmetic.PolynomialRingsNs260CoreArithmetic1126

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836
open MvPolynomial Arithmetic2.V.EffectiveForm Matrix

namespace WittSubspaceLawsNs2
variable {𝒞 : Cone} {g : ℕ} (𝓗 : WittSubspaceLawsNs2 𝒞 g) {S : Type} [CommRing S]

def IsSumEqPred4 (x v : 𝒞.θ ⊕ 𝒞.η → S) : Prop :=
  ∀ a e e', 𝓗.derivDef_2 x a v e e' = 𝓗.derivDef_2 x a v e' e ∧
    (∀ b, x (.inl b) ^ 2 * 𝓗.derivDef_2 x a v e e' = x (.inl a) ^ 2 * 𝓗.derivDef_2 x b v e e') ∧
    ∀ E₀, aeval x (𝓗.D E₀) * 𝓗.derivDef_2 x a v e e' = ∑ j, 𝓗.wittSubspaceDef_16 x E₀ e j * 𝓗.derivDef_2 x a v (E₀ j) e'

end WittSubspaceLawsNs2

namespace PolynomialRingsNs730

def polynomialRingsDef_1118 (g : ℕ) (t : matrixDef_596 g) : Derivation ℂ (WittSubspaceStruct322 g) (WittSubspaceStruct322 g) :=
  Arithmetic2.PolynomialRingsNs260.Derivation.coreArithmeticDef_2034 (Arithmetic2.PolynomialRingsNs260.MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1))

def IsMatrixDetSumNePred : Prop := IsWittSubspaceExistsPred238 fun g _ _ T 𝓗 =>
  (∀ E₀ E : Fin g → 𝓗.E, 𝓗.D E₀ ^ g * 𝓗.D E -
      𝓗.D E₀ * (Matrix.of fun i j => 𝓗.D (Function.update E₀ j (E i))).det ∈ T.cone.I) ∧
  (∀ (E₀ : Fin g → 𝓗.E) i j, i ≠ j → 𝓗.D (Function.update E₀ j (E₀ i)) ∈ T.cone.I) ∧
  ∀ a e e', ∑ c, 𝓗.R a e e' c * X (.inl c) ∈ T.cone.I

def IsPolynomialRingsEqPred626 : Prop := IsWittSubspaceExistsPred238 fun g _ _ T 𝓗 => ∀ t : matrixDef_596 g,
  𝓗.IsSumEqPred4 (fun l => T.ρ (X l)) fun l => polynomialRingsDef_1118 g t (T.ρ (X l))

def WittSubspaceNs1022 : Prop := IsWittSubspaceExistsPred238 fun g _ _ T 𝓗 =>
  (∀ t : matrixDef_596 g, 𝓗.IsSumEqPred4 (fun l => T.ρ (X l)) fun l => polynomialRingsDef_1118 g t (T.ρ (X l))) →
  ∀ (F : Type) [Field F] [CharZero F] (x : T.cone.θ ⊕ T.cone.η → F), 𝓗.IsWittSubspaceExistsPred6 x →
    ∀ v, WittSubspaceLawsNs2.ConvexMeasureConeNs6 T.cone x v → 𝓗.IsSumEqPred4 x v

theorem schemes_curves_mem_lem_314 (h₁ : IsMatrixDetSumNePred) (h₂ : IsPolynomialRingsEqPred626) (h₃ : WittSubspaceNs1022) : PolynomialRingsNs730 := by
  intro g M s T R U hM hT hR hU
  obtain ⟨l₁, l₂, l₃⟩ := h₁ g M s T R U hM hT hR hU
  intro F _ _ x hx
  refine ⟨fun E₀ E => ?_, fun E₀ i j hij => ?_, fun a e e' => ?_, fun v core_arithmetic_eq_lem_15176 => ?_⟩
  · have h := hx.1 _ (l₁ E₀ E)
    rw [map_sub, sub_eq_zero, map_mul, map_pow, map_mul, AlgHom.map_det] at h
    exact h
  · exact hx.1 _ (l₂ E₀ i j hij)
  · have h := hx.1 _ (l₃ a e e')
    simpa [WittSubspaceLawsNs2.derivDef_2, map_sum] using h
  · exact h₃ g M s T R U hM hT hR hU (h₂ g M s T R U hM hT hR hU) F x hx v core_arithmetic_eq_lem_15176

end PolynomialRingsNs730
end Arithmetic2.AbelianHeights.MatrixLinearNs2836
