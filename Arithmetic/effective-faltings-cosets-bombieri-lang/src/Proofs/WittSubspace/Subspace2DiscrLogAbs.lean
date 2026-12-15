module
public import Proofs.WittSubspace.Subspace2InfiniteNorm
public import Proofs.WittSubspace.Subspace2InfPlaceFinPart3

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def discrLogAbsDef_12 (α : Fin n → K) : ℝ := 1 + formHeight α + Real.log |(discr K : ℝ)|

def AbelianHeightsStruct78 (n d t A : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ (σ : F →+* ℂ) (α : Fin n → F)
    (x : Fin n → ℤ), ∑ i, σ (α i) * (x i : ℂ) ≠ 0 →
      Real.exp (-((A : ℝ) * discrLogAbsDef_12 α)) * absDef_380 x ^ (-((n : ℝ) - 1 + 1 / ((t : ℝ) + 1))) ≤
        ‖∑ i, σ (α i) * (x i : ℂ)‖

def IsWittSubspaceExistsPred258 : Prop := ∀ n d t : ℕ, ∃ A : ℕ, AbelianHeightsStruct78 n d t A
def IsWittSubspaceEqPred998 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, AbelianHeightsStruct78 n d t (A n d t)
def IsComputableExistsPred : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ IsWittSubspaceEqPred998 fun n d t => A (n, d, t)

def absDef_110 (r : ℝ) : ℝ := |r - round r|

def FinrankLinIndepExpStruct (n d t A : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ (σ : F →+* ℝ) (α : Fin n → F),
    LinearIndependent ℚ (Fin.cons 1 α : Fin (n + 1) → F) → ∀ q : ℤ, q ≠ 0 →
      Real.exp (-((A : ℝ) * discrLogAbsDef_12 α)) ≤
        |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, absDef_110 (q * σ (α i))

def IsWittSubspaceExistsPred270 : Prop := ∀ n d t : ℕ, ∃ A : ℕ, FinrankLinIndepExpStruct n d t A
def IsWittSubspaceEqPred742 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, FinrankLinIndepExpStruct n d t (A n d t)
def IsComputableExistsPred46 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ IsWittSubspaceEqPred742 fun n d t => A (n, d, t)

def PolyFinrankExpStruct (k d t A : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ (σ : F →+* ℂ) (α : F)
    (P : Polynomial ℤ), P ≠ 0 → P.natDegree ≤ k → ∀ β : ℂ, Polynomial.aeval β P = 0 → β ≠ σ α →
      Real.exp (-((A : ℝ) * discrLogAbsDef_12 ![α])) *
          (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) ≤
        ‖σ α - β‖

def IsWittSubspaceExistsPred174 : Prop := ∀ k d t : ℕ, ∃ A : ℕ, PolyFinrankExpStruct k d t A
def IsWittSubspaceEqPred806 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ k d t : ℕ, PolyFinrankExpStruct k d t (A k d t)
def IsFinPlaceComputableExistsPred : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ IsWittSubspaceEqPred806 fun k d t => A (k, d, t)

def IsFinPlaceFinPlaceNeZeroPred (T : Finset (FinitePlace K)) (x : K) : Prop := x ≠ 0 ∧ ∀ v : FinitePlace K, v ∉ T → v x = 1

def FinPlaceDiscrFinrankStruct2 (n d A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ (T : Finset (FinitePlace K))
    (a x : Fin n → K), (∀ i, IsFinPlaceFinPlaceNeZeroPred T (x i)) → ∑ i, a i * x i = 1 →
      (∀ I : Finset (Fin n), I.Nonempty → ∑ i ∈ I, a i * x i ≠ 0) →
      formHeight x ≤ A * (1 + formHeight a + Real.log |(discr K : ℝ)| + Real.log (finPlaceIdealNormIdealDef_4 T))

def IsWittSubspaceExistsPred108 : Prop := ∀ n d : ℕ, ∃ A : ℕ, FinPlaceDiscrFinrankStruct2 n d A
def IsWittSubspaceEqPred934 (A : ℕ → ℕ → ℕ) : Prop := ∀ n d : ℕ, FinPlaceDiscrFinrankStruct2 n d (A n d)
def IsComputableExistsPred214 : Prop := ∃ A : ℕ × ℕ → ℕ, Computable A ∧ IsWittSubspaceEqPred934 fun n d => A (n, d)

def prodDef_30 (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def IsAbsSumProdNeZeroPred4 (n A : ℕ) : Prop :=
  ∀ a : Fin (n + 1) → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 →
    (∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, a i ≠ 0) →
      ∀ i, |(a i : ℝ)| ≤ (2 * (prodDef_30 (∏ j, (a j).natAbs) : ℝ)) ^ A

def IsWittSubspaceExistsPred56 : Prop := ∀ n : ℕ, ∃ A : ℕ, IsAbsSumProdNeZeroPred4 n A
def IsWittSubspaceEqPred1262 (A : ℕ → ℕ) : Prop := ∀ n : ℕ, IsAbsSumProdNeZeroPred4 n (A n)
def IsComputableExistsPred180 : Prop := ∃ A : ℕ → ℕ, Computable A ∧ IsWittSubspaceEqPred1262 A

def IsFinrankSubmoduleExistsPred {r : ℕ} (μ : Fin r → K) : Prop :=
  ∀ (L : IntermediateField ℚ K) (c : K), c ≠ 0 → (∀ l ∈ L, c * l ∈ Submodule.span ℚ (Set.range μ)) →
    L = ⊥ ∨ (Module.finrank ℚ L = 2 ∧ ∀ φ : L →+* ℂ, ∃ l : L, φ l ≠ starRingEnd ℂ (φ l))

def DiscrFinrankLinIndepStruct (r d A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ μ : Fin r → 𝓞 K,
    LinearIndependent ℚ (fun j => (μ j : K)) → IsFinrankSubmoduleExistsPred (fun j => (μ j : K)) →
    ∀ (z : Fin r → ℤ) (m : ℤ), m ≠ 0 → Algebra.norm ℚ (∑ j, (z j : K) * μ j) = m →
      Real.log (absDef_380 z) ≤
        A * (1 + formHeight (fun j => (μ j : K)) + Real.log |(discr K : ℝ)| + Real.log |(m : ℝ)|)

def IsWittSubspaceExistsPred178 : Prop := ∀ r d : ℕ, ∃ A : ℕ, DiscrFinrankLinIndepStruct r d A
def IsWittSubspaceEqPred282 (A : ℕ → ℕ → ℕ) : Prop := ∀ r d : ℕ, DiscrFinrankLinIndepStruct r d (A r d)
def IsPolyComputableExistsPred : Prop := ∃ A : ℕ × ℕ → ℕ, Computable A ∧ IsWittSubspaceEqPred282 fun r d => A (r, d)

def coeffSumPolyDef (e : ℕ) (α : Fin n → K) (P : Fin n → Polynomial K) : ℝ :=
  formHeight α + ∑ i, formHeight (fun j : Fin (e + 1) => (P i).coeff j)

def IsWittSubspaceNeZeroPred44 (α : Fin n → K) : Prop :=
  (∀ i, α i ≠ 0) ∧ ∀ i j, i ≠ j → ∀ m : ℕ, 0 < m → (α i / α j) ^ m ≠ 1

def PolyDiscrFinrankStruct (n e d A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ (α : Fin n → K) (P : Fin n → Polynomial K),
    IsWittSubspaceNeZeroPred44 α → (∀ i, (P i).natDegree ≤ e) → ∀ k : ℤ,
      ∑ i, (P i).eval (k : K) * α i ^ k = 0 → (∃ i, (P i).eval (k : K) ≠ 0) →
      (|k| : ℝ) ≤ A * (1 + coeffSumPolyDef e α P + Real.log |(discr K : ℝ)|)

def IsWittSubspaceExistsPred180 : Prop := ∀ n e d : ℕ, ∃ A : ℕ, PolyDiscrFinrankStruct n e d A
def IsWittSubspaceEqPred1536 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n e d : ℕ, PolyDiscrFinrankStruct n e d (A n e d)
def IsComputableExistsPred78 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ IsWittSubspaceEqPred1536 fun n e d => A (n, e, d)

def PolyInfPlaceDiscrStruct (n e d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ (α : Fin n → K) (P : Fin n → Polynomial K),
    IsWittSubspaceNeZeroPred44 α → (∀ i, (P i).natDegree ≤ e) → ∀ k : ℕ,
      (A : ℝ) * (1 + coeffSumPolyDef e α P + Real.log |(discr K : ℝ)|) ≤ k → ∀ (w : InfinitePlace K) (i : Fin n),
      (P i).eval (k : K) ≠ 0 →
      w (α i) ^ k * Real.exp (-(1 / ((t : ℝ) + 1)) * k * affineHeight α) ≤ w (∑ j, (P j).eval (k : K) * α j ^ k)

def IsWittSubspaceExistsPred26 : Prop := ∀ n e d t : ℕ, 2 ≤ n → ∃ A : ℕ, PolyInfPlaceDiscrStruct n e d t A
def IsWittSubspaceLePred78 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n e d t : ℕ, 2 ≤ n → PolyInfPlaceDiscrStruct n e d t (A n e d t)
def IsComputableExistsPred182 : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ IsWittSubspaceLePred78 fun n e d t => A (n, e, d, t)

def PolyFinPlaceIdealNormStruct (n e d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ (α : Fin n → K) (P : Fin n → Polynomial K),
    IsWittSubspaceNeZeroPred44 α → (∀ i, (P i).natDegree ≤ e) → ∀ (v : FinitePlace K) (k : ℕ),
      (A : ℝ) * (1 + coeffSumPolyDef e α P + Real.log |(discr K : ℝ)| +
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤ k → ∀ i : Fin n,
      (P i).eval (k : K) ≠ 0 →
      v (α i) ^ k * Real.exp (-(1 / ((t : ℝ) + 1)) * k * affineHeight α) ≤ v (∑ j, (P j).eval (k : K) * α j ^ k)

def IsWittSubspaceExistsPred308 : Prop := ∀ n e d t : ℕ, 2 ≤ n → ∃ A : ℕ, PolyFinPlaceIdealNormStruct n e d t A
def IsWittSubspaceLePred36 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n e d t : ℕ, 2 ≤ n → PolyFinPlaceIdealNormStruct n e d t (A n e d t)
def IsComputableExistsPred96 : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ IsWittSubspaceLePred36 fun n e d t => A (n, e, d, t)

def DiscrFinrankLogStruct8 (n d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ a x : Fin (n + 1) → K, (∀ i, a i ≠ 0) → ∑ i, a i * x i = 0 →
      IsSumNeZeroPred34 (fun i => a i * x i) →
      affineHeight x ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) * IsFinPlaceIdealNormIdealExistsPred4 (fun i => a i * x i) +
        A * (1 + Real.log |(discr K : ℝ)| + affineHeight a)

def IsWittSubspaceExistsPred126 : Prop := ∀ n d t : ℕ, 2 ≤ n → ∃ A : ℕ, DiscrFinrankLogStruct8 n d t A
def IsWittSubspaceLePred214 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, 2 ≤ n → DiscrFinrankLogStruct8 n d t (A n d t)
def IsComputableExistsPred104 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ IsWittSubspaceLePred214 fun n d t => A (n, d, t)

def DiscrFinrankLogStruct28 (n d C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ α : Fin n → F,
    IntermediateField.adjoin ℚ (Set.range α) = ⊤ → Real.log |(discr F : ℝ)| ≤ C * (1 + formHeight α)

def IsWittSubspaceExistsPred32 : Prop := ∀ n d : ℕ, ∃ C : ℕ, DiscrFinrankLogStruct28 n d C
def IsWittSubspaceEqPred1516 (C : ℕ → ℕ → ℕ) : Prop := ∀ n d : ℕ, DiscrFinrankLogStruct28 n d (C n d)
def IsComputableExistsPred144 : Prop := ∃ C : ℕ × ℕ → ℕ, Computable C ∧ IsWittSubspaceEqPred1516 fun n d => C (n, d)

end Arithmetic2.Roth.Subspace2
