module
public import Proofs.CoreArithmetic.Subspace2Sum510

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

def AbsStruct102 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r k : ℕ) (a : Fin r → K) (β : Fin r → Fin k → Kˣ),
    IsAbsExistsPred230 {n | multiTorusFourierSum a β n = 0}

def IsWittSubspaceEqPred1282 : Prop := IsWittSubspaceExistsPred108 → AbsStruct102

def IsPrimeAbsExistsPred12 (B : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (s L D H : ℕ) (q : Fin s → ℕ) (C : Fin L → Fin s → ℤ) (C' : Fin L → Fin D → ℤ)
    (b : Fin L → ℤ), (∀ i, (q i).Prime) → (∀ i, q i ≤ H) → (∀ r i, |C r i| ≤ H) →
    (∀ r d, |C' r d| ≤ H) → (∀ r, |b r| ≤ H) → ∀ (n : Fin s → ℕ) (z : Fin D → ℤ),
      IsCoreArithmeticPropPred70 q C C' b n z → ∃ (n' : Fin s → ℕ) (z' : Fin D → ℤ),
        IsCoreArithmeticPropPred70 q C C' b n' z' ∧ (∀ i, n' i ≤ B s L D H) ∧ ∀ d, |z' d| ≤ B s L D H

def IsWittSubspaceExistsPred188 : Prop := ∃ B : ℕ → ℕ → ℕ → ℕ → ℕ, IsPrimeAbsExistsPred12 B

def IsWittSubspaceEqPred1472 : Prop := IsWittSubspaceExistsPred56 → IsWittSubspaceExistsPred188

def IsWittSubspaceEqPred454 (A : ℕ → ℕ) : Prop := IsWittSubspaceEqPred1262 A → IsPrimeAbsExistsPred12 (matrixDef_480 A)

def IsPrimeComputableExistsPred2 : Prop :=
  ∀ s L D : ℕ, ComputablePred fun x : (Fin s → ℕ) × (Fin L → Fin s → ℤ) × (Fin L → Fin D → ℤ) ×
      (Fin L → ℤ) =>
    (∀ i, (x.1 i).Prime) ∧ ∃ (n : Fin s → ℕ) (z : Fin D → ℤ),
      IsCoreArithmeticPropPred70 x.1 x.2.1 x.2.2.1 x.2.2.2 n z

def IsWittSubspaceEqPred740 : Prop := IsComputableExistsPred180 → IsPrimeComputableExistsPred2

def MvpolyPolyMatrixStruct22 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N k m : ℕ) (B : Fin (k + 1) → Matrix (Fin N) (Fin N) K)
    (A : Fin k → (Matrix (Fin N) (Fin N) K)ˣ) (G : Fin m → MvPolynomial (Fin N × Fin N) K),
    (∀ i, IsMatrixMatrixExistsPred2 (A i : Matrix (Fin N) (Fin N) K)) →
      IsAbsExistsPred230 {n | ∀ l, MvPolynomial.eval (fun x => matrixMatrixDef_36 B A n x.1 x.2) (G l) = 0}

def IsWittSubspaceEqPred1452 : Prop := IsWittSubspaceExistsPred108 → MvpolyPolyMatrixStruct22

def AbsStruct8 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (B : ℝ), {x : Fin m → K | formHeight x ≤ B}.Finite

def FinPlaceProdStruct : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (γ : ι → Kˣ),
    ∃ T : Finset (FinitePlace K), ∀ e : ι → ℤ, IsFinPlaceFinPlaceNeZeroPred T ((∏ i, γ i ^ e i : Kˣ) : K)

def FinPlaceAbsStruct : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (T : Finset (FinitePlace K)) (r : ℕ) (a : Fin r → K)
    (I : Finset (Fin r)) (j₀ : Fin r), j₀ ∈ I →
      {x : Fin r → K | x j₀ = 1 ∧ (∀ j, j ∉ I → x j = 1) ∧ (∀ j ∈ I, IsFinPlaceFinPlaceNeZeroPred T (x j)) ∧
        IsCardSumNeZeroPred (fun j => a j * x j) I}.Finite

def IsWittSubspaceEqPred1006 : Prop := IsWittSubspaceExistsPred108 → AbsStruct8 → FinPlaceAbsStruct

def AbsStruct52 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r k : ℕ) (a : Fin r → K) (β : Fin r → Fin k → Kˣ)
    (I : Finset (Fin r)) (j₀ : Fin r), j₀ ∈ I →
      {ρ : Fin r → K | ∃ n : Fin k → ℤ,
        IsCardSumNeZeroPred (fun j => a j * (sumDef_510 (β j) n : K)) I ∧
          ρ = coreArithmeticDef_628 β I j₀ n}.Finite

def IsWittSubspaceEqPred1294 : Prop := FinPlaceProdStruct → FinPlaceAbsStruct → AbsStruct52

def DisjointSumStruct : Prop :=
  ∀ (R : Type) [AddCommGroup R] (ι : Type) [Fintype ι] [DecidableEq ι] (y : ι → R),
    ∑ i, y i = 0 → ∃ P : Finset (Finset ι), (∀ I ∈ P, IsCardSumNeZeroPred y I) ∧
      (∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J) ∧ ∀ i, y i ≠ 0 → ∃ I ∈ P, i ∈ I

def AbsProdStruct : Prop :=
  (∀ (G : Type) [CommGroup G] (k m : ℕ) (γ : Fin m → Fin k → G) (c : Fin m → G),
    IsAbsExistsPred230 {n : Fin k → ℤ | ∀ l, ∏ i, γ l i ^ n i = c l}) ∧
  (∀ (k : ℕ) (ι : Type) [Finite ι] (E : ι → Set (Fin k → ℤ)),
    (∀ i, IsAbsExistsPred230 (E i)) → IsAbsExistsPred230 (⋃ i, E i)) ∧
  ∀ (k : ℕ) (ι : Type) [Finite ι] (E : ι → Set (Fin k → ℤ)),
    (∀ i, IsAbsExistsPred230 (E i)) → IsAbsExistsPred230 (⋂ i, E i)

def IsWittSubspaceEqPred1286 : Prop :=
  DisjointSumStruct → AbsStruct52 → AbsProdStruct → AbsStruct102

def IsAbsSumExistsPred10 : Prop :=
  ∀ (L D H : ℕ) (C' : Fin L → Fin D → ℤ), (∀ r d, |C' r d| ≤ H) →
    ∃ M : ℤ, M ≠ 0 ∧ |M| ≤ coreArithmeticDef_2310 L H ∧
      ∀ (v : Fin L → ℤ) (V : ℕ), (∀ r, |v r| ≤ V) →
        (∃ t : Fin D → ℚ, ∀ r, (v r : ℚ) = ∑ d, (C' r d : ℚ) * t d) →
          ∃ y : Fin D → ℤ, (∀ r, ∑ d, C' r d * y d = M * v r) ∧
            ∀ d, |y d| ≤ L * coreArithmeticDef_2310 L H * V

def IsAbsSumIffPred : Prop :=
  ∀ (L D H : ℕ) (C' : Fin L → Fin D → ℤ), (∀ r d, |C' r d| ≤ H) →
    ∃ f : Fin L → Fin L → ℤ, (∀ l r, |f l r| ≤ coreArithmeticDef_2310 L H) ∧
      ∀ v : Fin L → ℤ, (∀ l, ∑ r, f l r * v r = 0) ↔
        ∃ t : Fin D → ℚ, ∀ r, (v r : ℚ) = ∑ d, (C' r d : ℚ) * t d

def IsAbsSumIffPred4 : Prop :=
  ∀ (L D H : ℕ) (C' : Fin L → Fin D → ℤ), (∀ r d, |C' r d| ≤ H) →
    ∃ (M : ℤ) (f : Fin L → Fin L → ℤ), M ≠ 0 ∧ |M| ≤ coreArithmeticDef_2310 L H ∧
      (∀ l r, |f l r| ≤ coreArithmeticDef_2310 L H) ∧
      (∀ w : Fin L → ℤ, (∃ z : Fin D → ℤ, ∀ r, ∑ d, C' r d * z d = w r) ↔
        (∀ l, ∑ r, f l r * w r = 0) ∧ ∃ z : Fin D → ℤ, ∀ r, M ∣ w r - ∑ d, C' r d * z d) ∧
      ∀ (w : Fin L → ℤ) (W : ℕ), (∀ r, |w r| ≤ W) →
        (∃ z : Fin D → ℤ, ∀ r, ∑ d, C' r d * z d = w r) →
          ∃ z : Fin D → ℤ, (∀ r, ∑ d, C' r d * z d = w r) ∧
            ∀ d, |z d| ≤ coreArithmeticDef_2310 L H +
              L * coreArithmeticDef_2310 L H * (W + D * (H + 1) * coreArithmeticDef_2310 L H)

def IsWittSubspaceEqPred880 : Prop := IsAbsSumExistsPred10 → IsAbsSumIffPred → IsAbsSumIffPred4

def IsAbsNeZeroPred14 : Prop :=
  ∀ (q M : ℤ) (F : ℕ), M ≠ 0 → |M| ≤ F → ∀ n t : ℕ, F ≤ n →
    M ∣ q ^ (n + t * F.factorial) - q ^ n

def IsPrimeCardAbsNePred (A : ℕ → ℕ) : Prop :=
  ∀ (s G P : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι ≤ s + 1 →
    ∀ (c : ι → ℤ) (p e : ι → ℕ) (I : Finset ι), (∀ i, |c i| ≤ G) →
      (∀ i, p i = 1 ∨ (p i).Prime) → (∀ i, p i ≤ P) →
      IsCardSumNeZeroPred (fun i => c i * (p i : ℤ) ^ e i) I →
        ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
          (p i ≠ p j → e i < coreArithmeticDef_540 A s G P) ∧ (p i = p j → e i < e j + coreArithmeticDef_540 A s G P)

def IsWittSubspaceEqPred262 (A : ℕ → ℕ) : Prop := IsWittSubspaceEqPred1262 A → IsPrimeCardAbsNePred A

def CardStruct64 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p e : ι → ℕ) (𝓑 : Finset (Finset ι)) (B m₀ P : ℕ),
    0 < P →
    (∀ I ∈ 𝓑, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
      (p i ≠ p j → e i < B) ∧ (p i = p j → e i < e j + B)) →
    ∃ e' : ι → ℕ, (∀ i, e' i ≤ e i ∧ P ∣ e i - e' i ∧ (e' i < e i → m₀ ≤ e' i ∧ p i ≠ 1)) ∧
      (∀ i, p i ≠ 1 → e' i ≤ m₀ + P + Fintype.card ι * B) ∧
      ∀ I ∈ 𝓑, ∃ δ : ℕ, ∀ i ∈ I, e i = e' i + δ ∧ (0 < δ → ∀ j ∈ I, p j = p i)

def IsPrimeAbsExistsPred8 (A : ℕ → ℕ) : Prop :=
  ∀ (s L D H : ℕ) (q : Fin s → ℕ) (C : Fin L → Fin s → ℤ) (C' : Fin L → Fin D → ℤ)
    (b : Fin L → ℤ), (∀ i, (q i).Prime) → (∀ i, q i ≤ H) → (∀ r i, |C r i| ≤ H) →
    (∀ r d, |C' r d| ≤ H) → (∀ r, |b r| ≤ H) → ∀ (n : Fin s → ℕ) (z : Fin D → ℤ),
      IsCoreArithmeticPropPred70 q C C' b n z → ∃ (n' : Fin s → ℕ) (z' : Fin D → ℤ),
        IsCoreArithmeticPropPred70 q C C' b n' z' ∧ ∀ i, n' i ≤ abs_eq_lem_1468 A s L H

def IsWittSubspaceEqPred306 (A : ℕ → ℕ) : Prop :=
  IsAbsSumIffPred4 → IsAbsNeZeroPred14 → DisjointSumStruct → IsPrimeCardAbsNePred A → CardStruct64 →
    IsPrimeAbsExistsPred8 A

def IsWittSubspaceEqPred528 (A : ℕ → ℕ) : Prop :=
  IsPrimeAbsExistsPred8 A → IsAbsSumIffPred4 → IsPrimeAbsExistsPred12 (matrixDef_480 A)

def IsComputableEqPred78 : Prop :=
  ∀ B : ℕ × ℕ × ℕ × ℕ → ℕ, Computable B →
    IsPrimeAbsExistsPred12 (fun s L D H => B (s, L, D, H)) → IsPrimeComputableExistsPred2

def IsComputableEqPred128 : Prop :=
  ∀ A : ℕ → ℕ, Computable A →
    Computable fun x : ℕ × ℕ × ℕ × ℕ => matrixDef_480 A x.1 x.2.1 x.2.2.1 x.2.2.2

def WittSubspaceStruct274 : Prop :=
  ∀ (K : Type) [Field K] (k : ℕ),
    (∀ c : K, IsCoreArithmeticExistsPred326 (fun _ : Fin k → ℤ => c)) ∧
    (∀ (i : Fin k) (μ : Kˣ), IsCoreArithmeticExistsPred326 (fun n : Fin k → ℤ => ((μ ^ n i : Kˣ) : K))) ∧
    (∀ f g : (Fin k → ℤ) → K, IsCoreArithmeticExistsPred326 f → IsCoreArithmeticExistsPred326 g → IsCoreArithmeticExistsPred326 (f + g)) ∧
    ∀ f g : (Fin k → ℤ) → K, IsCoreArithmeticExistsPred326 f → IsCoreArithmeticExistsPred326 g → IsCoreArithmeticExistsPred326 (f * g)

def MvpolyPolyMatrixStruct56 : Prop :=
  ∀ (K : Type) [Field K] (N k : ℕ) (B : Fin (k + 1) → Matrix (Fin N) (Fin N) K)
    (A : Fin k → (Matrix (Fin N) (Fin N) K)ˣ),
    (∀ i, IsMatrixMatrixExistsPred2 (A i : Matrix (Fin N) (Fin N) K)) →
      ∀ G : MvPolynomial (Fin N × Fin N) K,
        IsCoreArithmeticExistsPred326 fun n => MvPolynomial.eval (fun x => matrixMatrixDef_36 B A n x.1 x.2) G

def IsWittSubspaceEqPred470 : Prop := WittSubspaceStruct274 → MvpolyPolyMatrixStruct56


def FinPlaceFinrankDisjointStruct (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), Module.finrank ℚ K = d →
    ∀ (T : Finset (FinitePlace K)) (r k : ℕ) (a : Fin r → K) (β : Fin r → Fin k → Kˣ),
    (∀ j i, IsFinPlaceFinPlaceNeZeroPred T (β j i : K)) → ∀ n, multiTorusFourierSum a β n = 0 →
      ∃ P : Finset (Finset (Fin r)),
        (∀ I ∈ P, IsCardSumNeZeroPred (fun j => a j * (sumDef_510 (β j) n : K)) I) ∧
        (∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J) ∧ (∀ j, a j ≠ 0 → ∃ I ∈ P, j ∈ I) ∧
        ∀ I ∈ P, ∀ j₀ ∈ I, ∀ j ∈ I,
          formHeight ![((sumDef_510 (β j) n / sumDef_510 (β j₀) n : Kˣ) : K)] ≤
            A (I.card - 1) d * (1 + ∑ j' ∈ I, formHeight ![a j' / a j₀] +
              Real.log |(discr K : ℝ)| + Real.log (finPlaceIdealNormIdealDef_4 T))

def IsWittSubspaceEqPred1088 (A : ℕ → ℕ → ℕ) : Prop := IsWittSubspaceEqPred934 A → FinPlaceFinrankDisjointStruct A

def FinPlaceDiscrFinrankStruct6 (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), Module.finrank ℚ K = d →
    ∀ (T : Finset (FinitePlace K)) (r : ℕ) (a x : Fin r → K) (I : Finset (Fin r)) (j₀ : Fin r),
    j₀ ∈ I → x j₀ = 1 → (∀ j ∈ I, IsFinPlaceFinPlaceNeZeroPred T (x j)) →
    IsCardSumNeZeroPred (fun j => a j * x j) I → ∀ j ∈ I,
      formHeight ![x j] ≤ A (I.card - 1) d * (1 + ∑ j' ∈ I, formHeight ![a j' / a j₀] +
        Real.log |(discr K : ℝ)| + Real.log (finPlaceIdealNormIdealDef_4 T))

def IsWittSubspaceEqPred584 (A : ℕ → ℕ → ℕ) : Prop := IsWittSubspaceEqPred934 A → FinPlaceDiscrFinrankStruct6 A

def IsWittSubspaceEqPred428 (A : ℕ → ℕ → ℕ) : Prop :=
  DisjointSumStruct → FinPlaceDiscrFinrankStruct6 A → FinPlaceFinrankDisjointStruct A

end Arithmetic2.Roth.Subspace2
