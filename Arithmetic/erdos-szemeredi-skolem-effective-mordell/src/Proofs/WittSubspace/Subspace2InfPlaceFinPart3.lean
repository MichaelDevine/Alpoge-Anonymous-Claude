module
public import Proofs.WittSubspace.Subspace2InfiniteNorm

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def infPlaceFinPlaceDiscrDef {R : ℕ} (L : Fin R → Fin n → K) : ℝ := 1 + listHeight L + Real.log |(discr K : ℝ)|

def infPlaceFinPlaceDef {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_eq_hyp_2504 : InfinitePlace K → Fin n → Fin R) (IsArtinGaloisExistsPred252 : FinitePlace K → Fin n → Fin R) (x : Fin n → K) : ℝ :=
  ((∑ w : InfinitePlace K, ∑ i : Fin n, (w.mult : ℝ) * Real.log (infiniteNorm w x / w (L (h_eq_hyp_2504 w i) ⬝ᵥ x))) +
    ∑ v ∈ T, ∑ i : Fin n, Real.log (finiteNorm v x / v (L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x))) / (Module.finrank ℚ K : ℝ)

def InfPlaceFinPlaceFinrankStruct4 (n R d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (x : Fin n → K), x ≠ 0 →
      (∀ y : Fin n → K, y ≠ 0 → affineHeight y ≤ A * infPlaceFinPlaceDiscrDef L → y ⬝ᵥ x ≠ 0) → (A : ℝ) * infPlaceFinPlaceDiscrDef L < affineHeight x →
      ∀ (T : Finset (FinitePlace K)) (h_eq_hyp_2504 : InfinitePlace K → Fin n → Fin R) (IsArtinGaloisExistsPred252 : FinitePlace K → Fin n → Fin R),
        Frames2 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 →
        infPlaceFinPlaceDef L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 x ≤ ((n : ℝ) + 1 / ((t : ℝ) + 1)) * affineHeight x +
          (n.choose 2 : ℝ) * (Real.log (finPlaceIdealNormIdealDef_4 T) / (Module.finrank ℚ K : ℝ))

def IsWittSubspaceExistsPred54 : Prop := ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, InfPlaceFinPlaceFinrankStruct4 n R d t A
def IsWittSubspaceLePred166 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n R d t : ℕ, 2 ≤ n → InfPlaceFinPlaceFinrankStruct4 n R d t (A n R d t)
def IsComputableExistsPred70 : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ IsWittSubspaceLePred166 fun n R d t => A (n, R, d, t)

def InfPlaceFinPlaceFinrankStruct18 (n R d t A B : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (x : Fin n → K), x ≠ 0 →
      (∀ y : Fin n → K, y ≠ 0 → affineHeight y ≤ B * (1 + listHeight L) → y ⬝ᵥ x ≠ 0) → (A : ℝ) * infPlaceFinPlaceDiscrDef L < affineHeight x →
      ∀ (T : Finset (FinitePlace K)) (h_eq_hyp_2504 : InfinitePlace K → Fin n → Fin R) (IsArtinGaloisExistsPred252 : FinitePlace K → Fin n → Fin R),
        Frames2 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 →
        infPlaceFinPlaceDef L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 x ≤ ((n : ℝ) + 1 / ((t : ℝ) + 1)) * affineHeight x +
          (n.choose 2 : ℝ) * (Real.log (finPlaceIdealNormIdealDef_4 T) / (Module.finrank ℚ K : ℝ))

def IsWittSubspaceExistsPred36 : Prop := ∃ B : ℕ → ℕ, ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, InfPlaceFinPlaceFinrankStruct18 n R d t A (B n)
def IsWittSubspaceLePred158 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ n R d t : ℕ, 2 ≤ n → InfPlaceFinPlaceFinrankStruct18 n R d t (A n R d t) (B n)
def IsComputableExistsPred142 : Prop :=
  ∃ (A : ℕ × ℕ × ℕ × ℕ → ℕ) (B : ℕ → ℕ), Computable A ∧ Computable B ∧
    IsWittSubspaceLePred158 (fun n R d t => A (n, R, d, t)) B

def IsFinPlaceIdealNormIdealExistsPred4 (x : Fin (n + 1) → K) : ℝ :=
  (∑ᶠ v : FinitePlace K, if ∃ i j, v (x i) ≠ v (x j) then
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) / (Module.finrank ℚ K : ℝ)

def IsSumNeZeroPred34 (x : Fin (n + 1) → K) : Prop :=
  ∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0

def wittSubspaceDef_928 (n : ℕ) : Fin (n + 1) → Fin n → K :=
  fun r j => if r = 0 ∨ r = j.succ then 1 else 0

def FinrankSumStruct14 (n d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 → IsSumNeZeroPred34 x →
      (A : ℝ) * infPlaceFinPlaceDiscrDef (wittSubspaceDef_928 (K := K) n) < affineHeight (fun j : Fin n => x j.succ) →
      ∀ (T : Finset (FinitePlace K)) (h_eq_hyp_2504 : InfinitePlace K → Fin n → Fin (n + 1))
        (IsArtinGaloisExistsPred252 : FinitePlace K → Fin n → Fin (n + 1)), Frames2 (wittSubspaceDef_928 n) T h_eq_hyp_2504 IsArtinGaloisExistsPred252 →
        infPlaceFinPlaceDef (wittSubspaceDef_928 n) T h_eq_hyp_2504 IsArtinGaloisExistsPred252 (fun j : Fin n => x j.succ) ≤
          ((n : ℝ) + 1 / ((t : ℝ) + 1)) * affineHeight (fun j : Fin n => x j.succ) +
            (n.choose 2 : ℝ) * (Real.log (finPlaceIdealNormIdealDef_4 T) / (Module.finrank ℚ K : ℝ))

def IsWittSubspaceExistsPred256 : Prop := ∀ n d t : ℕ, 2 ≤ n → ∃ A : ℕ, FinrankSumStruct14 n d t A
def IsWittSubspaceLePred142 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, 2 ≤ n → FinrankSumStruct14 n d t (A n d t)
def IsComputableExistsPred38 : Prop :=
  ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ IsWittSubspaceLePred142 fun n d t => A (n, d, t)

def IsLinIndepInjEqPred {q : ℕ} (L : Fin q → Fin n → K) : Prop :=
  ∀ s : Fin n → Fin q, Function.Injective s → LinearIndependent K fun i => L (s i)

def finPlaceIdealNormIdealDef_6 {q : ℕ} (L : Fin q → Fin n → K) (x : Fin n → K) : ℝ :=
  (∑ᶠ v : FinitePlace K, min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
      (∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)))) / (Module.finrank ℚ K : ℝ)

def FinrankStruct96 (n q d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ L : Fin q → Fin n → K, IsLinIndepInjEqPred L → ∀ x : Fin n → K, x ≠ 0 →
      (∀ y : Fin n → K, y ≠ 0 → affineHeight y ≤ A * infPlaceFinPlaceDiscrDef L → y ⬝ᵥ x ≠ 0) → (A : ℝ) * infPlaceFinPlaceDiscrDef L < affineHeight x →
      ((q : ℝ) - n - 1 / ((t : ℝ) + 1)) * affineHeight x ≤ finPlaceIdealNormIdealDef_6 L x

def IsWittSubspaceExistsPred282 : Prop := ∀ n q d t : ℕ, 2 ≤ n → ∃ A : ℕ, FinrankStruct96 n q d t A
def IsWittSubspaceLePred6 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n q d t : ℕ, 2 ≤ n → FinrankStruct96 n q d t (A n q d t)
def IsComputableExistsPred16 : Prop := ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ IsWittSubspaceLePred6 fun n q d t => A (n, q, d, t)

def DiscrFinrankLogStruct38 (n d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 → IsSumNeZeroPred34 x →
      affineHeight x ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) * IsFinPlaceIdealNormIdealExistsPred4 x + A * (1 + Real.log |(discr K : ℝ)|)

def IsWittSubspaceExistsPred150 : Prop := ∀ n d t : ℕ, 2 ≤ n → ∃ A : ℕ, DiscrFinrankLogStruct38 n d t A
def IsWittSubspaceLePred118 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, 2 ≤ n → DiscrFinrankLogStruct38 n d t (A n d t)
def IsComputableExistsPred88 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ IsWittSubspaceLePred118 fun n d t => A (n, d, t)

end Arithmetic2.Roth.Subspace2
