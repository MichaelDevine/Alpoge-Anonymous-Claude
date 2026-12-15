module
public import Proofs.WittSubspace.AbelianHeightsStateNsWittSubspaceStruct326

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsRootsNs.ExplicitInequalities.AbelianHeightsStateNs

open MvPolynomial NumberField Height Module Arithmetic2.AbelianHeightsRootsNs Arithmetic2.V.EffectiveForm

def PolynomialRingsNs1804 : Prop :=
  ∀ (k n s g : ℕ) (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ),
    (∀ b, Bounded2 s (E b)) → s ≤ g → 2 ≤ g →
      Fintype.card (SchemesCurvesNs6 k n T) ≤ (k + 3) * (n + 2) ∧ ∀ i, Bounded2 g (absMvpolyPolyDef_4 (n := n) T E i)

def IsMvpolyPolyExistsPred298 : Prop :=
  ∀ (k n : ℕ) (L : Type) [Field L] (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ)
    (ρ : Fin (k + 1) → L) (x : Fin n → L), IsMvpolyPolyPropPred238 T E ρ → ∃ v, Tangent2 (absMvpolyPolyDef_4 T E) (absAbsDef_10 T ρ x) v

def IsMvpolyPolyProdEqPred4 : Prop :=
  ∀ (k n : ℕ) (L : Type) [Field L] (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ)
    (ρ : Fin (k + 1) → L) (x : Fin n → L) (v : WittSubspaceStruct326 k n T → SchemesCurvesNs6 k n T → L), IsMvpolyPolyPropPred238 T E ρ →
    Tangent2 (absMvpolyPolyDef_4 T E) (absAbsDef_10 T ρ x) v → ∀ a : Fin n → Fin (k + 2),
      matrixDetDef_4 (absAbsDef_10 T ρ x) v (finPlaceAbsDef T a) = (∏ t : T, (ρ t)⁻¹) * ∏ i, (x i - InjMvpolyPolyStruct ρ (a i))⁻¹

def IsLogHeightFinrankSumLePred : Prop :=
  ∀ (k n : ℕ) (L : Type) [Field L] [NumberField L] (T : Finset (Fin (k + 1))) (ρ : Fin (k + 1) → L)
    (x : Fin n → L), ∑ l, logHeight₁ (absAbsDef_10 T ρ x l) ≤
      (k + 3) * (n + 1) * (∑ i, logHeight₁ (x i) + primeSpectrumLogHeightSumDef ρ) + n * (k + 2) * finrank ℚ L

end Arithmetic2.AbelianHeightsRootsNs.ExplicitInequalities.AbelianHeightsStateNs
