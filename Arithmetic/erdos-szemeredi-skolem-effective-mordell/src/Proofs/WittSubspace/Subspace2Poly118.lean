module
public import Proofs.WittSubspace.Subspace2DiscrLogAbs
public import Proofs.CoreArithmetic.Subspace2DiscrFinrankLog

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

def polyDef_118 {K : Type} [Field K] {n m : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K)
    (ι : Fin m → Fin n) (k : ℕ) : Fin m → K :=
  fun l => (P (ι l)).eval (k : K) * α (ι l) ^ k

def polyDef_74 {K : Type} [Field K] [NumberField K] {n : ℕ} (e : ℕ) (α : Fin n → K)
    (P : Fin n → Polynomial K) (k : ℕ) : ℝ :=
  coeffSumPolyDef e α P + e * Real.log ((k : ℝ) + 1) + Real.log ((e : ℝ) + 1)

def InfPlaceFinPlaceSumStruct : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), 2 ≤ m → ∀ y : Fin m → K, (∀ l, y l ≠ 0) →
    ∑ l, y l ≠ 0 → ∀ T : Finset (FinitePlace K),
      (∀ v : FinitePlace K, (∃ l l', v (y l) ≠ v (y l')) → v ∈ T) → ∀ w : InfinitePlace K,
        ∃ (h_eq_hyp_2504 : InfinitePlace K → Fin m → Fin (m + 1)) (IsArtinGaloisExistsPred252 : FinitePlace K → Fin m → Fin (m + 1)),
          Frames2 (wittSubspaceDef_928 m) T h_eq_hyp_2504 IsArtinGaloisExistsPred252 ∧
            (m : ℝ) * affineHeight y + (w.mult : ℝ) / (Module.finrank ℚ K : ℝ) * Real.log (infiniteNorm w y / w (∑ l, y l)) ≤
              infPlaceFinPlaceDef (wittSubspaceDef_928 m) T h_eq_hyp_2504 IsArtinGaloisExistsPred252 y

open Classical in
def InfPlaceFinPlaceSumStruct2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), 2 ≤ m → ∀ y : Fin m → K, (∀ l, y l ≠ 0) →
    ∑ l, y l ≠ 0 → ∀ T : Finset (FinitePlace K),
      (∀ v : FinitePlace K, (∃ l l', v (y l) ≠ v (y l')) → v ∈ T) → ∀ v : FinitePlace K,
        ∃ (h_eq_hyp_2504 : InfinitePlace K → Fin m → Fin (m + 1)) (IsArtinGaloisExistsPred252 : FinitePlace K → Fin m → Fin (m + 1)),
          Frames2 (wittSubspaceDef_928 m) (insert v T) h_eq_hyp_2504 IsArtinGaloisExistsPred252 ∧
            (m : ℝ) * affineHeight y + Real.log (finiteNorm v y / v (∑ l, y l)) / (Module.finrank ℚ K : ℝ) ≤
              infPlaceFinPlaceDef (wittSubspaceDef_928 m) (insert v T) h_eq_hyp_2504 IsArtinGaloisExistsPred252 y ∧
            Real.log (finPlaceIdealNormIdealDef_4 (insert v T)) ≤
              Real.log (finPlaceIdealNormIdealDef_4 T) + Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

def wittSubspaceDef_826 (R : ℕ → ℕ → ℕ → ℕ) (n e d : ℕ) : ℕ := (Finset.range (n + 1)).sup fun n' => R n' e d

def IsPolyDiscrFinrankExistsPred : Prop :=
  ∀ R : ℕ → ℕ → ℕ → ℕ, IsWittSubspaceEqPred1536 R →
    ∀ (K : Type) [Field K] [NumberField K] (n e d : ℕ), Module.finrank ℚ K = d →
      ∀ (α : Fin n → K) (P : Fin n → Polynomial K), IsWittSubspaceNeZeroPred44 α →
        (∀ i, (P i).natDegree ≤ e) → ∀ k : ℕ,
          ((wittSubspaceDef_826 R n e d : ℝ) + 1) * (1 + coeffSumPolyDef e α P + Real.log |(discr K : ℝ)|) ≤ k →
          (∃ i, (P i).eval (k : K) ≠ 0) →
          ∃ (m : ℕ) (ι : Fin m → Fin n), Function.Injective ι ∧ (∀ l, (P (ι l)).eval (k : K) ≠ 0) ∧
            (∀ i, (P i).eval (k : K) ≠ 0 → ∃ l, ι l = i) ∧
            ∑ i, (P i).eval (k : K) * α i ^ k = ∑ l, polyDef_118 α P ι k l ∧
            (∀ l, polyDef_118 α P ι k l ≠ 0) ∧ ∑ l, polyDef_118 α P ι k l ≠ 0 ∧
            IsSumNeZeroPred34 (Fin.cons (-(∑ l, polyDef_118 α P ι k l)) (polyDef_118 α P ι k) : Fin (m + 1) → K)

def IsPolyFinrankInjNeZeroPred : Prop :=
  ∀ artinGaloisDef_1328 : ℕ → ℕ, FinrankStruct6 artinGaloisDef_1328 →
    ∀ (K : Type) [Field K] [NumberField K] (n e d : ℕ), Module.finrank ℚ K = d → 2 ≤ n →
      ∀ (α : Fin n → K) (P : Fin n → Polynomial K), IsWittSubspaceNeZeroPred44 α →
        (∀ i, (P i).natDegree ≤ e) → ∀ (k m : ℕ) (ι : Fin m → Fin n), Function.Injective ι →
          (∀ l, (P (ι l)).eval (k : K) ≠ 0) →
          1 ≤ (artinGaloisDef_1328 d : ℝ) * affineHeight α ∧
          affineHeight (polyDef_118 α P ι k) ≤ k * affineHeight α + m * polyDef_74 e α P k ∧
          (2 ≤ m → (k : ℝ) ≤ artinGaloisDef_1328 d * (affineHeight (polyDef_118 α P ι k) + 2 * polyDef_74 e α P k)) ∧
          (∃ T : Finset (FinitePlace K),
            (∀ v : FinitePlace K, (∃ l l', v (polyDef_118 α P ι k l) ≠ v (polyDef_118 α P ι k l')) → v ∈ T) ∧
              Real.log (finPlaceIdealNormIdealDef_4 T) ≤ 4 * d * m * polyDef_74 e α P k) ∧
          (∀ (w : InfinitePlace K) (l : Fin m),
            Real.exp (-(d * polyDef_74 e α P k)) ≤ w ((P (ι l)).eval (k : K))) ∧
          (∀ (v : FinitePlace K) (l : Fin m),
            Real.exp (-(d * polyDef_74 e α P k)) ≤ v ((P (ι l)).eval (k : K))) ∧
          0 ≤ polyDef_74 e α P k ∧
          polyDef_74 e α P k ≤
            (1 + e) * (1 + coeffSumPolyDef e α P + Real.log |(discr K : ℝ)|) + e * Real.log ((k : ℝ) + 1)

def wittSubspaceDef_436 (s c n e d t : ℕ) : ℕ :=
  (2 * (6 * c * (t + 1) * d * n ^ 3 * (1 + e)) + (6 * c * (t + 1) * d * n ^ 3 * e) ^ 2 + 1) +
    (2 * (c * s + 2 * c * (1 + e)) + (2 * c * e) ^ 2 + 1)

def IsLogLePred58 : Prop :=
  ∀ (a s c n e d t m : ℕ) (k X E Y ha hy N : ℝ), wittSubspaceDef_436 s c n e d t ≤ a → (a : ℝ) * X ≤ k →
    1 ≤ d → 1 ≤ m → m ≤ n → 1 ≤ X → 0 ≤ E → 0 ≤ Y → E + Y ≤ (1 + e) * X + e * Real.log (k + 1) →
    1 ≤ (c : ℝ) * ha → hy ≤ k * ha + m * E → (2 ≤ m → k ≤ c * (hy + 2 * E)) → N ≤ 4 * d * m * (E + Y) →
      (2 ≤ m → (s : ℝ) * X < hy) ∧
        d * E + d * hy / (((4 * d * (t + 1) : ℕ) : ℝ) + 1) + (m.choose 2 : ℝ) * N ≤ 1 / ((t : ℝ) + 1) * k * ha

def wittSubspaceDef_530 (A : ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup fun m => A m d (4 * d * (t + 1))

def wittSubspaceDef_844 (A R : ℕ → ℕ → ℕ → ℕ) (artinGaloisDef_1328 : ℕ → ℕ) (n e d t : ℕ) : ℕ :=
  wittSubspaceDef_436 (wittSubspaceDef_530 A n d t) (artinGaloisDef_1328 d) n e d t + wittSubspaceDef_826 R n e d + 1

end Arithmetic2.Roth.Subspace2
