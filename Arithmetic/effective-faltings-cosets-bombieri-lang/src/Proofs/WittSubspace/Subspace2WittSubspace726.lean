module
public import Proofs.MatrixLinear.Subspace2FinrankExpNorm
public import Proofs.WittSubspace.Subspace2InfPlaceFinPart3

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def wittSubspaceDef_726 (a x : Fin n → K) : Fin (n + 1) → K := Fin.cons (-1) fun i => a i * x i

def FinPlaceFinrankLogStruct : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (T : Finset (FinitePlace K)) (a x : Fin n → K),
    (∀ i, IsFinPlaceFinPlaceNeZeroPred T (x i)) → ∑ i, a i * x i = 1 →
    (∀ I : Finset (Fin n), I.Nonempty → ∑ i ∈ I, a i * x i ≠ 0) →
      IsSumNeZeroPred34 (wittSubspaceDef_726 a x) ∧
      IsFinPlaceIdealNormIdealExistsPred4 (wittSubspaceDef_726 a x) ≤ Real.log (finPlaceIdealNormIdealDef_4 T) / (Module.finrank ℚ K : ℝ) + 2 * n * formHeight a ∧
      formHeight x ≤ affineHeight (wittSubspaceDef_726 a x) + n * formHeight a

def WittSubspaceStruct302 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a x : Fin 1 → K), a 0 * x 0 = 1 → formHeight x ≤ formHeight a

def IsLogAbsProdNeZeroPred : Prop :=
  ∀ (n : ℕ) (a : Fin (n + 1) → ℤ), Finset.univ.gcd a = 1 → (∀ i, a i ≠ 0) →
    affineHeight (fun i => (a i : ℚ)) = Real.log (absDef_380 a) ∧
    IsFinPlaceIdealNormIdealExistsPred4 (fun i => (a i : ℚ)) ≤ Real.log (prodDef_30 (∏ j, (a j).natAbs)) ∧
    (1 : ℝ) ≤ prodDef_30 (∏ j, (a j).natAbs) ∧ ∀ i, |(a i : ℝ)| ≤ absDef_380 a

def IsDiscrLogAbsEqZeroPred : Prop :=
  (∀ a : Fin 2 → ℤ, a 0 + a 1 = 0 → Finset.univ.gcd a = 1 → ∀ i, |a i| = 1) ∧
    Real.log |(discr ℚ : ℝ)| = 0

def wittSubspaceDef_566 (A : ℕ → ℕ → ℕ → ℕ) (n d : ℕ) : ℕ :=
  A n d 0 + (n.choose 2 + 1) * (2 * n + 1) + n + 1

def wittSubspaceDef_700 (A : ℕ → ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  2 * A n 1 0 + n.choose 2 + 1

end Arithmetic2.Roth.Subspace2
