module
public import Proofs.WittSubspace.Subspace2InfPlaceFinPart3

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

def InfPlaceFinPlaceFinrankStruct16 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_eq_hyp_2504 : InfinitePlace K → Fin n → Fin R) (IsArtinGaloisExistsPred252 : FinitePlace K → Fin n → Fin R) (x : Fin n → K), x ≠ 0 →
    (∀ w i, L (h_eq_hyp_2504 w i) ⬝ᵥ x ≠ 0) → (∀ v ∈ T, ∀ i, L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x ≠ 0) →
      0 < lhs L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 x ∧
        Real.log (lhs L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 x) = -((Module.finrank ℚ K : ℝ) * infPlaceFinPlaceDef L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 x)

def WittSubspaceStruct278 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K), x ≠ 0 → 0 < relativeLogHeight x

def FinPlaceDiscrLogStruct : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K) (T : Finset (FinitePlace K)),
    0 ≤ listHeight L ∧ 0 ≤ Real.log |(discr K : ℝ)| ∧ 0 ≤ Real.log (finPlaceIdealNormIdealDef_4 T) ∧ ∀ r, affineHeight (L r) ≤ listHeight L

def InfPlaceFinPlaceFinrankStruct2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 2 ≤ n → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
    IsSumNeZeroPred34 x → ∃ (T : Finset (FinitePlace K)) (h_eq_hyp_2504 : InfinitePlace K → Fin n → Fin (n + 1))
      (IsArtinGaloisExistsPred252 : FinitePlace K → Fin n → Fin (n + 1)), Frames2 (wittSubspaceDef_928 n) T h_eq_hyp_2504 IsArtinGaloisExistsPred252 ∧
      Real.log (finPlaceIdealNormIdealDef_4 T) / (Module.finrank ℚ K : ℝ) = IsFinPlaceIdealNormIdealExistsPred4 x ∧
      ((n : ℝ) + 1) * affineHeight x - n * Real.log n ≤ infPlaceFinPlaceDef (wittSubspaceDef_928 n) T h_eq_hyp_2504 IsArtinGaloisExistsPred252 (fun j : Fin n => x j.succ)

def LogSumStruct2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
    IsSumNeZeroPred34 x →
      affineHeight (fun j : Fin n => x j.succ) ≤ affineHeight x ∧ affineHeight x ≤ affineHeight (fun j : Fin n => x j.succ) + Real.log n

def WittSubspaceStruct206 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), infPlaceFinPlaceDiscrDef (wittSubspaceDef_928 (K := K) n) = 1 + Real.log |(discr K : ℝ)|

def wittSubspaceDef_94 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  max (A n R d (2 * t + 1)) (2 * (t + 1) * n.choose 2 + 1)

def kappa40 (A : ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ :=
  A n d ((t + 1) * (n.choose 2 + 1)) + 2 * n * n

end Arithmetic2.Roth.Subspace2
