module
public import Proofs.WittSubspace.Subspace2InfPlaceFinPart6

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

def WittSubspaceStruct306 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n q : ℕ) (L : Fin q → Fin n → K) (x : Fin n → K), 0 ≤ finPlaceIdealNormIdealDef_6 L x

def WittSubspaceStruct118 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n q : ℕ) (L : Fin q → Fin n → K), 1 ≤ n → n ≤ q → IsLinIndepInjEqPred L →
    ∀ j, L j ≠ 0

def InfPlaceFinPlaceStruct6 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n q : ℕ) (L : Fin q → Fin n → K), 1 ≤ n → n < q → IsLinIndepInjEqPred L →
    ∀ x : Fin n → K, x ≠ 0 → (∀ j, L j ⬝ᵥ x ≠ 0) →
    ∃ (T : Finset (FinitePlace K)) (h_eq_hyp_2504 : InfinitePlace K → Fin n → Fin q) (IsArtinGaloisExistsPred252 : FinitePlace K → Fin n → Fin q),
      Frames2 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 ∧
      (q : ℝ) * affineHeight x ≤ infPlaceFinPlaceDef L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 x + finPlaceIdealNormIdealDef_6 L x -
        (n.choose 2 : ℝ) * (Real.log (finPlaceIdealNormIdealDef_4 T) / (Module.finrank ℚ K : ℝ)) + C n q * infPlaceFinPlaceDiscrDef L

def wittSubspaceDef_622 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (n q d t : ℕ) : ℕ :=
  max (A n q d (2 * t + 1)) (2 * (t + 1) * C n q + 1)

end Arithmetic2.Roth.Subspace2
