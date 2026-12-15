module
public import Proofs.CoreArithmetic.Subspace2Sum112

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField Polynomial

def SkolemZerosPeriodic (P : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    0 < P N ∧ ZerosPeriodicFrom (recSeq N c u0) (P N) (B N M)

def IsArtinGaloisExistsPred276 : Prop := ∃ B : ℕ → ℕ → ℕ, SkolemBound B

def IsArtinGaloisEqPred1836 (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  IsWittSubspaceEqPred1536 A → IsWittSubspaceEqPred1516 C → SkolemZerosPeriodic skolemPeriod (sumDef_236 A C)

def IsArtinGaloisEqPred216 (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  IsWittSubspaceEqPred1536 A → IsWittSubspaceEqPred1516 C → SkolemBound (coreArithmeticDef_2100 A C)

def IsArtinGaloisEqPred1644 : Prop := IsComputableExistsPred78 → IsComputableExistsPred144 → IsComputableExistsPred6

def IsArtinGaloisEqPred1670 : Prop := IsComputableExistsPred78 → IsComputableExistsPred144 → SkolemDecidable

def IsArtinGaloisEqPred2260 : Prop := IsComputableExistsPred78 → IsComputableExistsPred144 → SkolemZeroSet

def InjNatDegSumStruct : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (N n : ℕ) (α : Fin n → F) (P : Fin n → F[X]),
    Function.Injective α → (∀ i, α i ≠ 0) → ∑ i, ((P i).natDegree + 1) ≤ N →
    (∀ k < N, expPolySum α P k = 0) → ∀ i, P i = 0

def ArtinGaloisStruct314 : Prop :=
  ∀ (F : Type) [Field F] (N : ℕ) (c : Fin N → ℤ) (a : F) (m : ℕ), a ≠ 0 →
    (X - C a) ^ m ∣ (sumDef_112 N c).map (Int.castRingHom F) →
    ∀ j < m, IsSumEqPred6 N c (fun k => (k : F) ^ j * a ^ k)

def IsArtinGaloisLtPred102 : Prop :=
  (∀ (N : ℕ) (c u0 : Fin N → ℤ),
      (∀ k : Fin N, recSeq N c u0 k = u0 k) ∧ IsSumEqPred6 N c (recSeq N c u0)) ∧
    ∀ (R : Type) [CommRing R] (N : ℕ) (c : Fin N → ℤ) (s t : ℕ → R),
      IsSumEqPred6 N c s → IsSumEqPred6 N c t → (∀ k < N, s k = t k) → s = t

def AbsStruct114 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N M : ℕ) (c : Fin N → ℤ), (∀ i, |c i| ≤ M) →
    ∀ x : K, aeval x (sumDef_112 N c) = 0 → IsNormLePred10 (M + 1) x

def InjCoeffDegStruct : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N M n : ℕ) (α : Fin n → K) (m : Fin n → ℕ)
    (b : Fin N → ℤ), Function.Injective α → (∀ i, α i ≠ 0) →
    (∀ i, IsNormLePred10 (M + 1) (α i)) → ∑ i, m i = N → (∀ k, |b k| ≤ M) →
    ∃ (D : K) (P : Fin n → K[X]), D ≠ 0 ∧ IsNormLePred10 (coreArithmeticDef_1886 N M) D ∧
      (∀ i, (P i).degree < m i) ∧
      (∀ i j, IsNormLePred10 (coreArithmeticDef_1886 N M) ((P i).coeff j)) ∧
      ∀ k : Fin N, D * (b k : K) = expPolySum α P k

def IsArtinGaloisEqPred1258 : Prop := InjNatDegSumStruct → InjCoeffDegStruct

def InjCardAbsStruct : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N M : ℕ) (c u0 : Fin (N + 1) → ℤ),
    c (Fin.last N) ≠ 0 → (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    Multiset.card ((sumDef_112 (N + 1) c).map (Int.castRingHom K)).roots = N + 1 →
    ∃ (n : ℕ) (α : Fin n → K) (D : K) (P : Fin n → K[X]), n ≤ N + 1 ∧ Function.Injective α ∧
      (∀ i, α i ≠ 0) ∧ (∀ i, IsNormLePred10 (M + 1) (α i)) ∧
      (∀ x : K, aeval x (sumDef_112 (N + 1) c) = 0 → ∃ i, α i = x) ∧ D ≠ 0 ∧
      IsNormLePred10 (coreArithmeticDef_1886 (N + 1) M) D ∧ (∀ i, (P i).natDegree < N + 1) ∧
      (∀ i j, IsNormLePred10 (coreArithmeticDef_1886 (N + 1) M) ((P i).coeff j)) ∧
      ∀ k, D * (recSeq (N + 1) c u0 k : K) = expPolySum α P k

def IsArtinGaloisEqPred2154 : Prop :=
  ArtinGaloisStruct314 → IsArtinGaloisLtPred102 → AbsStruct114 → InjCoeffDegStruct → InjCardAbsStruct

def CoeffAbsStruct : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (R : ℝ) (Q : K[X]), Q ≠ 0 → 1 ≤ R →
    (∀ j, IsNormLePred10 R (Q.coeff j)) → ∀ k : ℤ, Q.eval (k : K) = 0 → |(k : ℝ)| ≤ R + 1

def LogStruct12 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (R : ℝ) (x : Fin n → K), 1 ≤ R →
    (∀ j, IsNormLePred10 R (x j)) → formHeight x ≤ Real.log R

def InjCoeffNatDegStruct : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N M L R n : ℕ) (α : Fin n → K) (P : Fin n → K[X]),
    n ≤ N → Function.Injective α → (∀ i, α i ≠ 0) → (∀ i, IsNormLePred10 (M + 1) (α i)) →
    (∀ i, (P i).natDegree < N) → (∀ i j, IsNormLePred10 R ((P i).coeff j)) → 0 < L →
    (∀ ζ : K, (∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) → ζ ^ L = 1) → ∀ r < L,
    ∃ (n' : ℕ) (β : Fin n' → K) (Q : Fin n' → K[X]), n' ≤ n ∧ IsWittSubspaceNeZeroPred44 β ∧
      (∀ s, Q s ≠ 0) ∧ (∀ s, (Q s).natDegree < N) ∧
      (∀ s, IsNormLePred10 (((M + 1) ^ L : ℕ) : ℝ) (β s)) ∧
      (∀ s j, IsNormLePred10 (coreArithmeticDef_390 N M L R) ((Q s).coeff j)) ∧
      ∀ m, expPolySum α P (L * m + r) = expPolySum β Q m

def FinrankInjCoeffStruct (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N M n : ℕ) (α : Fin n → K) (P : Fin n → K[X]),
    Module.finrank ℚ K ≤ N.factorial → n ≤ N → Function.Injective α → (∀ i, α i ≠ 0) →
    (∀ i, IsNormLePred10 (M + 1) (α i)) → IntermediateField.adjoin ℚ (Set.range α) = ⊤ →
    (∀ i, (P i).natDegree < N) →
    (∀ i j, IsNormLePred10 (coreArithmeticDef_1886 N M) ((P i).coeff j)) →
    ∀ r m, r < skolemPeriod N → coreArithmeticDef_2426 A C N M < m →
      expPolySum α P (skolemPeriod N * m + r) = 0 →
      ∀ m', expPolySum α P (skolemPeriod N * m' + r) = 0

def IsArtinGaloisEqPred1938 : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ), CoeffAbsStruct → LogStruct12 →
    InjCoeffNatDegStruct → IsWittSubspaceEqPred1536 A → IsWittSubspaceEqPred1516 C → FinrankInjCoeffStruct A C

def IsAbsNeZeroPred4 (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin (N + 1) → ℤ), c (Fin.last N) ≠ 0 → (∀ i, |c i| ≤ M) →
    (∀ i, |u0 i| ≤ M) →
    ZerosPeriodicFrom (recSeq (N + 1) c u0) (skolemPeriod (N + 1))
      (skolemPeriod (N + 1) * (coreArithmeticDef_2426 A C (N + 1) M + 1))

def IsArtinGaloisEqPred1646 : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ), InjCardAbsStruct → FinrankInjCoeffStruct A C →
    IsAbsNeZeroPred4 A C

def IsArtinGaloisEqZeroPred8 : Prop :=
  ∀ (N : ℕ) (c u0 : Fin (N + 1) → ℤ), c (Fin.last N) = 0 → ∀ k,
    recSeq (N + 1) c u0 (k + 1) = recSeq N (fun i => c i.castSucc) (fun i => u0 i.succ) k

def IsArtinGaloisEqPred586 : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ), IsArtinGaloisEqZeroPred8 → IsAbsNeZeroPred4 A C →
    SkolemZerosPeriodic skolemPeriod (sumDef_236 A C)

def IsArtinGaloisEqPred436 : Prop :=
  ∀ (P : ℕ → ℕ) (B : ℕ → ℕ → ℕ), SkolemZerosPeriodic P B → SkolemBound fun N M => B N M + P N

def IsComputableEqPred102 : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ), Computable (fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) →
    Computable (fun q : ℕ × ℕ => C q.1 q.2) →
    Computable skolemPeriod ∧ Computable₂ (sumDef_236 A C) ∧
      Computable₂ (coreArithmeticDef_2100 A C)

def IsComputableEqPred16 : Prop :=
  Computable fun q : (List ℤ × List ℤ) × ℕ => recSeqList q.1.1 q.1.2 q.2

def IsComputableEqPred58 : Prop :=
  IsComputableEqPred16 → ∀ B : ℕ → ℕ → ℕ, Computable₂ B → SkolemBound B → SkolemDecidable

def IsComputableEqPred142 : Prop :=
  IsComputableEqPred16 → ∀ (P : ℕ → ℕ) (B : ℕ → ℕ → ℕ), Computable P → Computable₂ B →
    SkolemZerosPeriodic P B → SkolemZeroSet

end Arithmetic2.Roth.Subspace2
