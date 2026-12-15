module
public import Proofs.AbelianHeights.AbcStatementMvpolyPolyAbs
public import Proofs.AbelianHeights.AbelianHeightsNs460AbelianHeights2

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField Height IsDedekindDomain Real Module MvPolynomial AbcStatement

def absPolyDef {F : Type} [Field F] (m : ℕ) (f : Polynomial F) : Set (F × F) :=
  {p | p.2 ^ m = f.eval p.1}

def IsPolyFinrankNcardExistsPred : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ d : ℕ, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : Polynomial F, f.natDegree = n → Squarefree f → (absPolyDef 2 f).encard ≤ B

def PolyCardNcardStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], ∀ n : ℕ, 5 ≤ n → ∃ B : ℕ, ∀ f : Polynomial F, f.natDegree = n →
    Squarefree f → Multiset.card f.roots = n → (absPolyDef 2 f).encard ≤ B

def IsPolyFinrankNcardExistsPred2 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → (∃ N : ℕ, (N = n ∨ N = n + 1) ∧ m ∣ N ∧ N + 2 * m < m * N) → ∀ d : ℕ, ∃ B : ℕ,
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ f : Polynomial F, f.natDegree = n → Squarefree f → (absPolyDef m f).encard ≤ B

def IsNcardAbsExistsPred4 : Prop :=
  ∃ B : ℕ, ∀ a b : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (∃ k : ℕ, Int.gcd a b ∣ 6 ^ k) →
    {p : ℤ × ℤ | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b}.encard ≤ B

def IsAbelianHeightsEqPred976 : Prop := IsAbelianHeightsExistsPred258 → IsPolyFinrankNcardExistsPred

def IsAbelianHeightsEqPred30 : Prop := IsAbelianHeightsExistsPred142 → PolyCardNcardStruct

def IsAbelianHeightsEqPred430 : Prop := IsAbelianHeightsExistsPred258 → IsPolyFinrankNcardExistsPred2

def IsAbelianHeightsEqPred118 : Prop := IsAbelianHeightsExistsPred258 → IsNcardAbsExistsPred4

namespace ArtinGaloisNs490

section Defs

variable {L : Type} [Field L] [NumberField L]

def logHeightFinrankDef {ι : Type} (v : ι → L) : ℝ := logHeight v / finrank ℚ L

def sumDef_416 {N : ℕ} (e : Fin N → L) : ℝ := ∑ a, ht (e a)

def polyDef_40 {N : ℕ} (e : Fin N → L) (x : L) : L := ∏ a, (x - e a)

def abelianHeightsDef_388 {N : ℕ} (e : Fin N → L) (x : L) : Fin N → L := fun a => (x - e a)⁻¹

def mvpolyPolyNormDef {N : ℕ} (e : Fin N → L) (x : L) : ℝ :=
  logHeightFinrankDef fun p : Fin N × Fin N => abelianHeightsDef_388 e x p.1 - abelianHeightsDef_388 e x p.2

def IsPrimeSpectrumInjNeZeroPred {N : ℕ} (e : Fin N → L) : Prop := Function.Injective e ∧ ∀ a, e a ≠ 0

def CoreArithmeticNs1506 {N : ℕ} (e : Fin N → L) (v : HeightOneSpectrum (𝓞 L)) : Prop :=
  ∀ a, v.valuation L (e a) = 1 ∧ ∀ b, a ≠ b → v.valuation L (e a - e b) = 1

def IsPrimeSpectrumIdealNormIdealExistsPred10 {N : ℕ} (e : Fin N → L) (x : L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : CoreArithmeticNs1506 e v ∧
      (1 < v.valuation L x ∨ ∃ a, v.valuation L (x - e a) < 1)), log (Ideal.absNorm v.asIdeal)) / finrank ℚ L

def primeSpectrumIdealNormIdealDef_16 {N : ℕ} (e : Fin N → L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : ¬ CoreArithmeticNs1506 e v), log (Ideal.absNorm v.asIdeal)) / finrank ℚ L

def IsAbsNePred16 {N : ℕ} (e : Fin N → L) : Set L := {x | (∀ a, x ≠ e a) ∧ IsSquare (polyDef_40 e x)}

def abelianHeightsDef_38 (x : L) : Fin 2 → L := ![x, 1]

def abelianHeightsDef_424 (S : Set L) : Set (Fin 2 → L) := insert ![1, 0] (abelianHeightsDef_38 '' S)

def abelianHeightsDef_314 {N : ℕ} (e : Fin N → L) (p q r : Fin 2 → L) : Fin N → L :=
  fun a => Arithmetic2.AbelianHeightsNs460.abelianHeightsDef_500 p q r (abelianHeightsDef_38 (e a))

def IsAbelianHeightsLePred18 {N : ℕ} (e : Fin N → L) (S : Set L) : Prop :=
  IsPrimeSpectrumInjNeZeroPred e ∧ S ⊆ IsAbsNePred16 e ∧ 0 ∈ S ∧ 1 ∈ S ∧
    ∀ p ∈ abelianHeightsDef_424 S, ∀ q ∈ abelianHeightsDef_424 S, ∀ r ∈ abelianHeightsDef_424 S, Arithmetic2.AbelianHeightsNs460.IsAbelianHeightsNeZeroPred70 ![p, q, r] →
      sumDef_416 e ≤ sumDef_416 (abelianHeightsDef_314 e p q r)

def IsPrimeSpectrumIdealNormIdealExistsPred {N k : ℕ} (e : Fin N → L) (x : Fin k → L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : (∃ a, v.valuation L (e a) ≠ 1) ∨ (∃ i, 1 < v.valuation L (x i)) ∨
      (∃ a b, a ≠ b ∧ v.valuation L (e a - e b) < 1) ∨ ∃ i a, v.valuation L (x i - e a) < 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ L

end Defs

def sumDef_458 {K : Type} [Field K] {N k : ℕ} (e : Fin N → K) (x : Fin k → K) : Fin (N + k + 1) → K :=
  Fin.cons (α := fun _ => K) 1 (Fin.append e x)

def IsWittMvpolyPolyEqZeroPred2 {K : Type} [Field K] [CharZero K] {N : ℕ} (P : Ideal (MvPolynomial (Fin N) ℚ)) (e : Fin N → K) : Prop :=
  ∀ p ∈ P, aeval e p = 0

def IsMvpolyPolyPrimeNePred {N : ℕ} (P : Ideal (MvPolynomial (Fin N) ℚ)) : Prop :=
  P.IsPrime ∧ (∀ a, X a ∉ P) ∧ ∀ a b, a ≠ b → X a - X b ∉ P

def abelianHeightsDef_36 {K : Type} [Field K] [CharZero K] {N k : ℕ} (G : MvPolynomial (Fin k) (MvPolynomial (Fin N) ℚ))
    (e : Fin N → K) (x : Fin k → K) : K :=
  eval₂ (aeval e : MvPolynomial (Fin N) ℚ →ₐ[ℚ] K).toRingHom x G

def abelianHeightsDef_684 (d : ℕ) (C t : ℝ) : ℝ := t / d + C

def abelianHeightsDef_802 (_d : ℕ) (C t : ℝ) : ℝ := C * (1 + t)

def IsFinrankNcardExistsPred2 : Prop :=
  ∀ N D : ℕ, 6 ≤ N → Even N → ∃ B : ℕ, ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = D →
    ∀ (e : Fin N → L) (S : Set L), IsAbelianHeightsLePred18 e S → S.Finite → S.encard ≤ B

def NcardStruct12 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], ∀ N : ℕ, 6 ≤ N → Even N → ∃ B : ℕ,
    ∀ (e : Fin N → L) (S : Set L), IsAbelianHeightsLePred18 e S → S.Finite → S.encard ≤ B

def Frame : Prop := IsFinrankNcardExistsPred2 → IsPolyFinrankNcardExistsPred

def IsAbelianHeightsEqPred120 : Prop := NcardStruct12 → PolyCardNcardStruct

def IsMvpolyPolyFinPlaceExistsPred2 {L : Type} [Field L] [NumberField L] {N : ℕ} (e : Fin N → L) (x : L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : CoreArithmeticNs1506 e v ∧ 1 < v.valuation L x), log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ L

def abelianHeightsDef_184 {L : Type} [Field L] [NumberField L] {N : ℕ} (e : Fin N → L) (x : L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : CoreArithmeticNs1506 e v ∧ ∃ a, v.valuation L (x - e a) < 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ L

def IsAbelianHeightsNePred6 : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : L), IsPrimeSpectrumInjNeZeroPred e → (∀ a, x ≠ e a) →
    mvpolyPolyNormDef e x - log 2 ≤ logHeightFinrankDef (abelianHeightsDef_388 e x) - IsMvpolyPolyFinPlaceExistsPred2 e x

def IsAbelianHeightsNePred4 : Prop :=
  ∀ N : ℕ, 6 ≤ N → Even N → ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : L),
    IsPrimeSpectrumInjNeZeroPred e → (∀ a, x ≠ e a) → IsSquare (polyDef_40 e x) → abelianHeightsDef_184 e x ≤ 3 / 4 * mvpolyPolyNormDef e x

def Local2 : Prop :=
  ∀ N : ℕ, 6 ≤ N → Even N → ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : L),
    IsPrimeSpectrumInjNeZeroPred e → (∀ a, x ≠ e a) → IsSquare (polyDef_40 e x) →
      mvpolyPolyNormDef e x / 4 - log 2 ≤ logHeightFinrankDef (abelianHeightsDef_388 e x) - IsPrimeSpectrumIdealNormIdealExistsPred10 e x

def IsCoreArithmeticEqPred126 : Prop := IsAbelianHeightsNePred6 → IsAbelianHeightsNePred4 → Local2

def IsAbelianHeightsExistsPred274 : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L),
    IsPrimeSpectrumInjNeZeroPred e → primeSpectrumIdealNormIdealDef_16 e ≤ C * (sumDef_416 e + 1)

def IsAbelianHeightsExistsPred56 : Prop :=
  ∀ N : ℕ, 3 ≤ N → ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : L),
    IsPrimeSpectrumInjNeZeroPred e → (∀ a, x ≠ e a) → ht x ≤ mvpolyPolyNormDef e x + C * (sumDef_416 e + 1)

def IsAbelianHeightsExistsPred158 : Prop :=
  ∀ N : ℕ, 3 ≤ N → ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (η : ℝ) (p q r : L),
    IsPrimeSpectrumInjNeZeroPred e → p ≠ q → q ≠ r → p ≠ r → (∀ a, p ≠ e a ∧ q ≠ e a ∧ r ≠ e a) →
    mvpolyPolyNormDef e p ≤ η * (sumDef_416 e + 1) → mvpolyPolyNormDef e q ≤ η * (sumDef_416 e + 1) →
    mvpolyPolyNormDef e r ≤ η * (sumDef_416 e + 1) →
      sumDef_416 (abelianHeightsDef_314 e (abelianHeightsDef_38 p) (abelianHeightsDef_38 q) (abelianHeightsDef_38 r)) ≤ C * η * (sumDef_416 e + 1) + C

def CoreArithmeticNs48 : Prop :=
  ∀ N D : ℕ, 6 ≤ N → Even N → ∃ c > (0 : ℝ), ∀ T : ℝ, ∃ B : ℕ,
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = D → ∀ (e : Fin N → L) (S : Set L), IsAbelianHeightsLePred18 e S →
      {x ∈ S | ¬ (c * (ht x + sumDef_416 e + 1) ≤ mvpolyPolyNormDef e x ∧ T ≤ ht x + sumDef_416 e + 1)}.encard ≤ B

def IsMatrixLinearEqPred1892 : Prop := IsAbelianHeightsExistsPred56 → IsAbelianHeightsExistsPred158 → Arithmetic2.AbelianHeightsNs460.IsLogHeightFinrankNcardExistsPred → CoreArithmeticNs48

def IsDiscrFinrankMonoExistsPred : Prop :=
  ∀ N D : ℕ, ∃ C : ℝ, ∀ R : ℕ, ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = D →
    ∀ (e : Fin N → L) (z y : ℕ → L), Monotone (fun j => ht (z j)) → (∀ j, y j ^ 2 = polyDef_40 e (z j)) →
      ∃ i, i + R ≤ (Nat.log 2 D + 1) * R ∧ ∃ K : IntermediateField ℚ L, (∀ a, e a ∈ K) ∧
        (∀ j, i ≤ j → j < i + R → z j ∈ K ∧ y j ∈ K) ∧
          log |(discr K : ℝ)| ≤ C * (sumDef_416 e + 1 + ht (z i))

def IsMvpolyPolyIdealExistsPred134 (err : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (N k d : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)), IsMvpolyPolyPrimeNePred P → ∀ ε > (0 : ℝ),
    ∃ (G : MvPolynomial (Fin k) (MvPolynomial (Fin N) ℚ)) (C : ℝ), (∃ μ, G.coeff μ ∉ P) ∧
      ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = d → ∀ (e : Fin N → L) (x : Fin k → L),
        IsWittMvpolyPolyEqZeroPred2 P e → IsPrimeSpectrumInjNeZeroPred e → (∀ i a, x i ≠ e a) → abelianHeightsDef_36 G e x ≠ 0 →
          ∑ i, logHeightFinrankDef (abelianHeightsDef_388 e (x i)) ≤
            IsPrimeSpectrumIdealNormIdealExistsPred e x + ε * logHeightFinrankDef (sumDef_458 e x) + err d C (log |(discr L : ℝ)|)

def mvpolyPolyAbsDef_14 {N k : ℕ} (a : Fin N) : Fin (N + k + 1) := (Fin.castAdd k a).succ

def mvpolyPolyDef_384 {N k : ℕ} (i : Fin k) : Fin (N + k + 1) := (Fin.natAdd N i).succ

def zmodZmodDef_22 (N k : ℕ) : MvPolynomial (Fin (N + k + 1)) ℤ :=
  X 0 * (∏ a : Fin N, X (mvpolyPolyAbsDef_14 (k := k) a)) *
    (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
      (X (mvpolyPolyAbsDef_14 (k := k) p.1) - X (mvpolyPolyAbsDef_14 (k := k) p.2))) *
    ∏ q : Fin k × Fin N, (X (mvpolyPolyDef_384 (N := N) q.1) - X (mvpolyPolyAbsDef_14 (k := k) q.2))

def IsMvpolyPolyPropPred46 {N k m : ℕ} (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K)
    (Y : Fin k → Q.K) (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k) : Prop :=
  Q.x ∘ Fin.cast (congrArg (· + 1) hM).symm = sumDef_458 E Y ∧
    RingHom.ker (aeval E : MvPolynomial (Fin N) ℚ →ₐ[ℚ] Q.K) = P ∧
    IsTranscendenceBasis ℚ (Fin.append (E ∘ I) Y) ∧
    (∀ a, IsAlgebraic (Algebra.adjoin ℚ (Set.range (E ∘ I))) (E a)) ∧
    (∀ j l : Fin (m + k), Q.deriv_sum_eq_of_coeff_lem (Fin.cast hn.symm j) (Fin.append (E ∘ I) Y l) = if j = l then 1 else 0) ∧
    ∀ j, Q.g j = rename (Fin.cast (congrArg (· + 1) hM).symm) (zmodZmodDef_22 N k)

def IsMvpolyPolyIdealExistsPred104 : Prop :=
  ∀ (N k : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)), IsMvpolyPolyPrimeNePred P →
    ∃ (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K) (m : ℕ) (I : Fin m → Fin N) (hM : Q.M = N + k)
      (hn : Q.n = m + k), IsMvpolyPolyPropPred46 P Q E Y I hM hn

def IsMvpolyPolyIdealEqPred6 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K)
    (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k), IsMvpolyPolyPrimeNePred P → IsMvpolyPolyPropPred46 P Q E Y I hM hn →
      ∀ b q, (∀ a, Q.IsPrimeExistsPred4 b q (E a)) ∧ ∀ i a, Q.IsPrimeExistsPred4 b q (Y i - E a)

def IsMvpolyPolyIdealEqPred4 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K)
    (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k), IsMvpolyPolyPrimeNePred P → IsMvpolyPolyPropPred46 P Q E Y I hM hn →
      ∀ α : Fin k → Fin N, Q.matrixDetDef_90 (Fin.append (E ∘ I) (fun i => Y i - E (α i)) ∘ Fin.cast hn) =
        (∏ j, E (I j))⁻¹ * ∏ i, (Y i - E (α i))⁻¹

def LogHeightFinrankStruct20 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (k N : ℕ) (c : L) (w : Fin k → Fin N → L), c ≠ 0 → (∀ i, w i ≠ 0) →
    logHeight (fun α : Fin k → Fin N => c * ∏ i, w i (α i)) = ∑ i, logHeight (w i)

def IsLogSumProdNeZeroPred2 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K)
    (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k), IsMvpolyPolyPrimeNePred P → IsMvpolyPolyPropPred46 P Q E Y I hM hn →
      ∀ (M' : ℕ) (f : Fin M' → Q.K) (U : Q.PolynomialRingsNs1768 f) (L : Type) [Field L] [NumberField L]
        (φ : U.A →ₐ[ℚ] L) (e : Fin N → L) (x : Fin k → L),
        (∀ i, φ ⟨Q.x (Fin.cast (congrArg (· + 1) hM).symm i), U.matrix_linear_mem_lem_1556 _⟩ = sumDef_458 e x i) →
        IsPrimeSpectrumInjNeZeroPred e → (∀ i a, x i ≠ e a) → Q.IsPrimeSpectrumIdealNormIdealLtPred4 (fun i => φ ⟨Q.x i, U.matrix_linear_mem_lem_1556 i⟩) ≤ IsPrimeSpectrumIdealNormIdealExistsPred e x

def IsMvpolyPolyIdealExistsPred172 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K)
    (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k), IsMvpolyPolyPrimeNePred P → IsMvpolyPolyPropPred46 P Q E Y I hM hn →
      ∀ (M' : ℕ) (f : Fin M' → Q.K) (U : Q.PolynomialRingsNs1768 f),
        ∃ G : MvPolynomial (Fin k) (MvPolynomial (Fin N) ℚ), (∃ μ, G.coeff μ ∉ P) ∧
          ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : Fin k → L), IsWittMvpolyPolyEqZeroPred2 P e →
            abelianHeightsDef_36 G e x ≠ 0 → ∃ φ : U.A →ₐ[ℚ] L,
              ∀ i, φ ⟨Q.x (Fin.cast (congrArg (· + 1) hM).symm i), U.matrix_linear_mem_lem_1556 _⟩ = sumDef_458 e x i

def IsAbelianHeightsEqPred108 : Prop :=
  IsMvpolyPolyIdealExistsPred104 → IsMvpolyPolyIdealEqPred6 → IsMvpolyPolyIdealEqPred4 → LogHeightFinrankStruct20 → IsLogSumProdNeZeroPred2 → IsMvpolyPolyIdealExistsPred172 →
    (IsAbelianHeightsExistsPred258 → IsMvpolyPolyIdealExistsPred134 abelianHeightsDef_684) ∧ (IsAbelianHeightsExistsPred142 → IsMvpolyPolyIdealExistsPred134 abelianHeightsDef_802)

def AbelianHeightsStruct26 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (K : IntermediateField ℚ L),
    (∀ (ι : Type) [Fintype ι] (v : ι → K), logHeightFinrankDef (fun i => (v i : L)) = logHeightFinrankDef v) ∧
      ∀ t : K, ht (t : L) = ht t

def IsAbelianHeightsEqPred418 : Prop := Arithmetic2.AbelianHeightsNs460.CombinatoricsGraphNs18 → AbelianHeightsStruct26 → IsDiscrFinrankMonoExistsPred

def IsMvpolyPolyIdealExistsPred198 : Prop :=
  ∀ (N D : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)), 6 ≤ N → Even N → IsMvpolyPolyPrimeNePred P → ∃ B : ℕ,
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = D → ∀ (e : Fin N → L) (S : Set L),
      IsAbelianHeightsLePred18 e S → S.Finite → IsWittMvpolyPolyEqZeroPred2 P e → S.encard ≤ B

def MvpolyPolyIdealStruct124 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)), 6 ≤ N → Even N →
    IsMvpolyPolyPrimeNePred P → ∃ B : ℕ, ∀ (e : Fin N → L) (S : Set L),
      IsAbelianHeightsLePred18 e S → S.Finite → IsWittMvpolyPolyEqZeroPred2 P e → S.encard ≤ B

def WittSubspaceNs1038 : Prop := IsMvpolyPolyIdealExistsPred134 abelianHeightsDef_684 → Local2 → IsAbelianHeightsExistsPred274 → CoreArithmeticNs48 → IsDiscrFinrankMonoExistsPred → AbelianHeightsStruct26 → IsMvpolyPolyIdealExistsPred198

def IsAbelianHeightsEqPred722 : Prop := IsMvpolyPolyIdealExistsPred134 abelianHeightsDef_802 → Local2 → IsAbelianHeightsExistsPred274 → CoreArithmeticNs48 → MvpolyPolyIdealStruct124

def IsAbelianHeightsEqPred310 : Prop := (IsMvpolyPolyIdealExistsPred198 → IsFinrankNcardExistsPred2) ∧ (MvpolyPolyIdealStruct124 → NcardStruct12)

def ArtinGaloisNs760 : Prop :=
  Frame → IsAbelianHeightsNePred6 → IsAbelianHeightsNePred4 → IsCoreArithmeticEqPred126 → IsAbelianHeightsExistsPred274 → IsAbelianHeightsExistsPred56 → IsAbelianHeightsExistsPred158 →
    Arithmetic2.AbelianHeightsNs460.IsLogHeightFinrankNcardExistsPred → IsMatrixLinearEqPred1892 → Arithmetic2.AbelianHeightsNs460.CombinatoricsGraphNs18 → IsAbelianHeightsEqPred418 →
    IsMvpolyPolyIdealExistsPred104 → IsMvpolyPolyIdealEqPred6 → IsMvpolyPolyIdealEqPred4 → LogHeightFinrankStruct20 → IsLogSumProdNeZeroPred2 → IsMvpolyPolyIdealExistsPred172 →
    IsAbelianHeightsEqPred108 → AbelianHeightsStruct26 → WittSubspaceNs1038 → IsAbelianHeightsEqPred310 → IsAbelianHeightsEqPred976

def IsAbelianHeightsEqPred98 : Prop :=
  IsAbelianHeightsEqPred120 → IsAbelianHeightsNePred6 → IsAbelianHeightsNePred4 → IsCoreArithmeticEqPred126 → IsAbelianHeightsExistsPred274 → IsAbelianHeightsExistsPred56 → IsAbelianHeightsExistsPred158 →
    Arithmetic2.AbelianHeightsNs460.IsLogHeightFinrankNcardExistsPred → IsMatrixLinearEqPred1892 →
    IsMvpolyPolyIdealExistsPred104 → IsMvpolyPolyIdealEqPred6 → IsMvpolyPolyIdealEqPred4 → LogHeightFinrankStruct20 → IsLogSumProdNeZeroPred2 → IsMvpolyPolyIdealExistsPred172 →
    IsAbelianHeightsEqPred108 → IsAbelianHeightsEqPred722 → IsAbelianHeightsEqPred310 → IsAbelianHeightsEqPred30

end ArtinGaloisNs490

end Corollaries
