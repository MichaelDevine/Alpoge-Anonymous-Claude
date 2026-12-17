module
public import Proofs.NumberField.NumberFieldPolyRingHom10

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField Polynomial

def SkolemZerosPeriodicInternal (P : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    0 < P N ∧ ZerosPeriodicFromInternal (recSeq_2 N c u0) (P N) (B N M)

def auxDef_7549 : Prop := ∃ B : ℕ → ℕ → ℕ, SkolemBoundInternal B

def auxDef_11647 (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  auxDef_13679 A → auxDef_13448 C → SkolemZerosPeriodicInternal skolemPeriod_2 (finsetSumDef_49 A C)

def auxDef_1607 (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  auxDef_13679 A → auxDef_13448 C → SkolemBoundInternal (auxDef_10030 A C)

def auxDef_10488 : Prop := computableDef_64 → computableDef_118 → computableDef_4

def auxDef_10704 : Prop := computableDef_64 → computableDef_118 → SkolemDecidableInternal

def auxDef_14274 : Prop := computableDef_64 → computableDef_118 → SkolemZeroSetInternal

def polySumDef_25 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (N n : ℕ) (α : Fin n → F) (P : Fin n → F[X]),
    Function.Injective α → (∀ i, α i ≠ 0) → ∑ i, ((P i).natDegree + 1) ≤ N →
    (∀ k < N, expPolySum_2 α P k = 0) → ∀ i, P i = 0

def auxDef_6753 : Prop :=
  ∀ (F : Type) [Field F] (N : ℕ) (c : Fin N → ℤ) (a : F) (m : ℕ), a ≠ 0 →
    (X - C a) ^ m ∣ (polySumDef_9 N c).map (Int.castRingHom F) →
    ∀ j < m, sumDef_21 N c (fun k => (k : F) ^ j * a ^ k)

def auxDef_14160 : Prop :=
  (∀ (N : ℕ) (c u0 : Fin N → ℤ),
      (∀ k : Fin N, recSeq_2 N c u0 k = u0 k) ∧ sumDef_21 N c (recSeq_2 N c u0)) ∧
    ∀ (R : Type) [CommRing R] (N : ℕ) (c : Fin N → ℤ) (s t : ℕ → R),
      sumDef_21 N c s → sumDef_21 N c t → (∀ k < N, s k = t k) → s = t

def numberFieldAevalDef_2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N M : ℕ) (c : Fin N → ℤ), (∀ i, |c i| ≤ M) →
    ∀ x : K, aeval x (polySumDef_9 N c) = 0 → ringHomComplexNormDef_2 (M + 1) x

def numberFieldPolyCoeffDef_10 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N M n : ℕ) (α : Fin n → K) (m : Fin n → ℕ)
    (b : Fin N → ℤ), Function.Injective α → (∀ i, α i ≠ 0) →
    (∀ i, ringHomComplexNormDef_2 (M + 1) (α i)) → ∑ i, m i = N → (∀ k, |b k| ≤ M) →
    ∃ (D : K) (P : Fin n → K[X]), D ≠ 0 ∧ ringHomComplexNormDef_2 (auxDef_9006 N M) D ∧
      (∀ i, (P i).degree < m i) ∧
      (∀ i j, ringHomComplexNormDef_2 (auxDef_9006 N M) ((P i).coeff j)) ∧
      ∀ k : Fin N, D * (b k : K) = expPolySum_2 α P k

def auxDef_8250 : Prop := polySumDef_25 → numberFieldPolyCoeffDef_10

def numberFieldPolyCardDef_5 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N M : ℕ) (c u0 : Fin (N + 1) → ℤ),
    c (Fin.last N) ≠ 0 → (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    Multiset.card ((polySumDef_9 (N + 1) c).map (Int.castRingHom K)).roots = N + 1 →
    ∃ (n : ℕ) (α : Fin n → K) (D : K) (P : Fin n → K[X]), n ≤ N + 1 ∧ Function.Injective α ∧
      (∀ i, α i ≠ 0) ∧ (∀ i, ringHomComplexNormDef_2 (M + 1) (α i)) ∧
      (∀ x : K, aeval x (polySumDef_9 (N + 1) c) = 0 → ∃ i, α i = x) ∧ D ≠ 0 ∧
      ringHomComplexNormDef_2 (auxDef_9006 (N + 1) M) D ∧ (∀ i, (P i).natDegree < N + 1) ∧
      (∀ i j, ringHomComplexNormDef_2 (auxDef_9006 (N + 1) M) ((P i).coeff j)) ∧
      ∀ k, D * (recSeq_2 (N + 1) c u0 k : K) = expPolySum_2 α P k

def auxDef_13589 : Prop :=
  auxDef_6753 → auxDef_14160 → numberFieldAevalDef_2 → numberFieldPolyCoeffDef_10 → numberFieldPolyCardDef_5

def numberFieldPolyCoeffDef_4 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (R : ℝ) (Q : K[X]), Q ≠ 0 → 1 ≤ R →
    (∀ j, ringHomComplexNormDef_2 R (Q.coeff j)) → ∀ k : ℤ, Q.eval (k : K) = 0 → |(k : ℝ)| ≤ R + 1

def numberFieldLogDef_8 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (R : ℝ) (x : Fin n → K), 1 ≤ R →
    (∀ j, ringHomComplexNormDef_2 R (x j)) → aux_sym_9179 x ≤ Real.log R

def numberFieldPolyCoeffDef_8 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N M L R n : ℕ) (α : Fin n → K) (P : Fin n → K[X]),
    n ≤ N → Function.Injective α → (∀ i, α i ≠ 0) → (∀ i, ringHomComplexNormDef_2 (M + 1) (α i)) →
    (∀ i, (P i).natDegree < N) → (∀ i j, ringHomComplexNormDef_2 R ((P i).coeff j)) → 0 < L →
    (∀ ζ : K, (∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) → ζ ^ L = 1) → ∀ r < L,
    ∃ (n' : ℕ) (β : Fin n' → K) (Q : Fin n' → K[X]), n' ≤ n ∧ auxDef_11405 β ∧
      (∀ s, Q s ≠ 0) ∧ (∀ s, (Q s).natDegree < N) ∧
      (∀ s, ringHomComplexNormDef_2 (((M + 1) ^ L : ℕ) : ℝ) (β s)) ∧
      (∀ s j, ringHomComplexNormDef_2 (auxDef_1790 N M L R) ((Q s).coeff j)) ∧
      ∀ m, expPolySum_2 α P (L * m + r) = expPolySum_2 β Q m

def intermediateFieldNumberFieldPolyDef_7 (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N M n : ℕ) (α : Fin n → K) (P : Fin n → K[X]),
    Module.finrank ℚ K ≤ N.factorial → n ≤ N → Function.Injective α → (∀ i, α i ≠ 0) →
    (∀ i, ringHomComplexNormDef_2 (M + 1) (α i)) → IntermediateField.adjoin ℚ (Set.range α) = ⊤ →
    (∀ i, (P i).natDegree < N) →
    (∀ i j, ringHomComplexNormDef_2 (auxDef_9006 N M) ((P i).coeff j)) →
    ∀ r m, r < skolemPeriod_2 N → auxDef_11828 A C N M < m →
      expPolySum_2 α P (skolemPeriod_2 N * m + r) = 0 →
      ∀ m', expPolySum_2 α P (skolemPeriod_2 N * m' + r) = 0

def auxDef_12256 : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ), numberFieldPolyCoeffDef_4 → numberFieldLogDef_8 →
    numberFieldPolyCoeffDef_8 → auxDef_13679 A → auxDef_13448 C → intermediateFieldNumberFieldPolyDef_7 A C

def auxDef_1308 (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin (N + 1) → ℤ), c (Fin.last N) ≠ 0 → (∀ i, |c i| ≤ M) →
    (∀ i, |u0 i| ≤ M) →
    ZerosPeriodicFromInternal (recSeq_2 (N + 1) c u0) (skolemPeriod_2 (N + 1))
      (skolemPeriod_2 (N + 1) * (auxDef_11828 A C (N + 1) M + 1))

def auxDef_10524 : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ), numberFieldPolyCardDef_5 → intermediateFieldNumberFieldPolyDef_7 A C →
    auxDef_1308 A C

def auxDef_4729 : Prop :=
  ∀ (N : ℕ) (c u0 : Fin (N + 1) → ℤ), c (Fin.last N) = 0 → ∀ k,
    recSeq_2 (N + 1) c u0 (k + 1) = recSeq_2 N (fun i => c i.castSucc) (fun i => u0 i.succ) k

def auxDef_3600 : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ), auxDef_4729 → auxDef_1308 A C →
    SkolemZerosPeriodicInternal skolemPeriod_2 (finsetSumDef_49 A C)

def auxDef_2802 : Prop :=
  ∀ (P : ℕ → ℕ) (B : ℕ → ℕ → ℕ), SkolemZerosPeriodicInternal P B → SkolemBoundInternal fun N M => B N M + P N

def computableDef_131 : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ), Computable (fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) →
    Computable (fun q : ℕ × ℕ => C q.1 q.2) →
    Computable skolemPeriod_2 ∧ Computable₂ (finsetSumDef_49 A C) ∧
      Computable₂ (auxDef_10030 A C)

def computableListDef_2 : Prop :=
  Computable fun q : (List ℤ × List ℤ) × ℕ => recSeqList_2 q.1.1 q.1.2 q.2

def computableDef_73 : Prop :=
  computableListDef_2 → ∀ B : ℕ → ℕ → ℕ, Computable₂ B → SkolemBoundInternal B → SkolemDecidableInternal

def computableDef_181 : Prop :=
  computableListDef_2 → ∀ (P : ℕ → ℕ) (B : ℕ → ℕ → ℕ), Computable P → Computable₂ B →
    SkolemZerosPeriodicInternal P B → SkolemZeroSetInternal

end aux_sym_5167.AuxNs191.AuxNs380
