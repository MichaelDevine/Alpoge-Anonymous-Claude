module
public import Mathlib

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def infiniteNorm (w : InfinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, w (x i)

def finiteNorm (v : FinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, v (x i)

def relativeLogHeight (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult) * ∏ᶠ v : FinitePlace K, finiteNorm v x

def affineHeight (x : Fin n → K) : ℝ := Real.log (relativeLogHeight x) / (Module.finrank ℚ K : ℝ)

def formHeight (l : Fin n → K) : ℝ := affineHeight (Fin.cons 1 l : Fin (n + 1) → K)

def listHeight {R : ℕ} (L : Fin R → Fin n → K) : ℝ := ⨆ r : Fin R, formHeight (L r)

def finPlaceIdealNormIdealDef_4 (T : Finset (FinitePlace K)) : ℝ :=
  ∏ v ∈ T, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

def complexAnalyticDef_2 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K)) : ℝ :=
  1 + listHeight L + Real.log |(discr K : ℝ)| + Real.log (finPlaceIdealNormIdealDef_4 T)

def lhs {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_eq_hyp_2504 : InfinitePlace K → Fin n → Fin R) (IsArtinGaloisExistsPred252 : FinitePlace K → Fin n → Fin R) (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, ∏ i : Fin n, (w (L (h_eq_hyp_2504 w i) ⬝ᵥ x) / infiniteNorm w x) ^ w.mult) *
    ∏ v ∈ T, ∏ i : Fin n, v (L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x) / finiteNorm v x

def Frames2 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_eq_hyp_2504 : InfinitePlace K → Fin n → Fin R) (IsArtinGaloisExistsPred252 : FinitePlace K → Fin n → Fin R) : Prop :=
  (∀ w, LinearIndependent K fun i => L (h_eq_hyp_2504 w i)) ∧ ∀ v ∈ T, LinearIndependent K fun i => L (IsArtinGaloisExistsPred252 v i)

def InfPlaceFinPlaceFinrankStruct8 (n R d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
      (h_eq_hyp_2504 : InfinitePlace K → Fin n → Fin R) (IsArtinGaloisExistsPred252 : FinitePlace K → Fin n → Fin R), Frames2 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 →
    ∀ x : Fin n → K, x ≠ 0 →
      lhs L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 x ≤ relativeLogHeight x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) → (A : ℝ) * complexAnalyticDef_2 L T < affineHeight x →
      ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affineHeight y ≤ A * complexAnalyticDef_2 L T

def IsWittSubspaceExistsPred310 : Prop := ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, InfPlaceFinPlaceFinrankStruct8 n R d t A

def IsWittSubspaceLePred138 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n R d t : ℕ, 2 ≤ n → InfPlaceFinPlaceFinrankStruct8 n R d t (A n R d t)

def IsComputableExistsPred50 : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ IsWittSubspaceLePred138 fun n R d t => A (n, R, d, t)

def InfPlaceFinPlaceFinrankStruct10 (n R d t A B : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
      (h_eq_hyp_2504 : InfinitePlace K → Fin n → Fin R) (IsArtinGaloisExistsPred252 : FinitePlace K → Fin n → Fin R), Frames2 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 →
    ∀ x : Fin n → K, x ≠ 0 →
      lhs L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 x ≤ relativeLogHeight x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) → (A : ℝ) * complexAnalyticDef_2 L T < affineHeight x →
      ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affineHeight y ≤ B * (1 + listHeight L)

def IsWittSubspaceExistsPred184 : Prop := ∃ B : ℕ → ℕ, ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, InfPlaceFinPlaceFinrankStruct10 n R d t A (B n)

def IsWittSubspaceLePred174 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ n R d t : ℕ, 2 ≤ n → InfPlaceFinPlaceFinrankStruct10 n R d t (A n R d t) (B n)

def IsComputableExistsPred98 : Prop :=
  ∃ (A : ℕ × ℕ × ℕ × ℕ → ℕ) (B : ℕ → ℕ), Computable A ∧ Computable B ∧
    IsWittSubspaceLePred174 (fun n R d t => A (n, R, d, t)) B

def absDef_380 (x : Fin n → ℤ) : ℝ := ⨆ i : Fin n, |(x i : ℝ)|

def discrLogAbsDef_8 {F : Type} [Field F] [NumberField F] {R : ℕ} (L : Fin R → Fin n → F) : ℝ :=
  1 + listHeight L + Real.log |(discr F : ℝ)|

def FinrankLinIndepLogStruct (n R d t A : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ (σ : F →+* ℂ)
    (L : Fin R → Fin n → F) (f : Fin n → Fin R), LinearIndependent F (fun i => L (f i)) →
    ∀ x : Fin n → ℤ, x ≠ 0 →
      ∏ i : Fin n, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ ≤ absDef_380 x ^ (-(1 / ((t : ℝ) + 1))) →
      (A : ℝ) * discrLogAbsDef_8 L < Real.log (absDef_380 x) →
      ∃ y : Fin n → ℤ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ Real.log (absDef_380 y) ≤ A * discrLogAbsDef_8 L

def IsWittSubspaceExistsPred266 : Prop := ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, FinrankLinIndepLogStruct n R d t A

def IsWittSubspaceLePred64 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n R d t : ℕ, 2 ≤ n → FinrankLinIndepLogStruct n R d t (A n R d t)

def IsComputableExistsPred176 : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ IsWittSubspaceLePred64 fun n R d t => A (n, R, d, t)

end Arithmetic2.Roth.Subspace2
