module
public import Proofs.AbelianHeights.CorollariesDefsAbsPoly
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumIdeal

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField Height IsDedekindDomain Real Module MvPolynomial AbcStatement

def logHeightLogDef (x : ℚ) : ℕ := max x.num.natAbs x.den

def polyDef_96 (f : Polynomial ℤ) : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := (f.coeff 2 : ℚ)
  a₃ := 0
  a₄ := (f.coeff 1 : ℚ)
  a₆ := (f.coeff 0 : ℚ)

def matrixLinearDef_1008 {W : WeierstrassCurve ℚ} : W.toAffine.Point → ℚ
  | .zero => 0
  | .some x _ _ => x

def derivAbsDef_12 (φ : Polynomial ℤ) : ℕ → Polynomial ℤ
  | 0 => Polynomial.X
  | i + 1 => φ.comp (derivAbsDef_12 φ i)

def IsPolyDerivPolyEqZeroPred (φ : Polynomial ℤ) (α : ℤ) : Prop :=
  ∀ c : ℂ, Polynomial.aeval c (Polynomial.derivative φ) = 0 → ∀ k : ℕ, 1 ≤ k →
    Polynomial.aeval c (derivAbsDef_12 φ k) ≠ (α : ℂ)

def IsMvpolyPolyCoprimeExistsPred2 : Prop :=
  ∀ f g : Polynomial ℤ, (f.map (Int.castRingHom ℚ)).Separable →
    (g.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → 1 ≤ g.natDegree →
    ∀ ε > (0 : ℝ), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ ∃ c > (0 : ℝ),
      ∀ a b a' b' : ℤ, IsCoprime a b → IsCoprime a' b' → b ≠ 0 → b' ≠ 0 →
        coeffNatDegSumDef_18 f a b ≠ 0 → coeffNatDegSumDef_18 g a' b' ≠ 0 → eval ![(a / b : ℚ), (a' / b' : ℚ)] G ≠ 0 →
          c * max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - ε) *
              max |(a' : ℝ)| |(b' : ℝ)| ^ ((g.natDegree : ℝ) - 1 - ε) ≤
            (naturalRadical (b * coeffNatDegSumDef_18 f a b * (b' * coeffNatDegSumDef_18 g a' b')).natAbs : ℝ)

def IsMvpolyPolySeparableExistsPred : Prop :=
  ∀ f g : Polynomial ℤ, f.Monic → g.Monic → f.natDegree = 3 → g.natDegree = 3 →
    (f.map (Int.castRingHom ℚ)).Separable → (g.map (Int.castRingHom ℚ)).Separable →
    ∀ ε > (0 : ℝ), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ ∃ C : ℝ, ∀ x y x' y' : ℚ,
      y ^ 2 = Polynomial.aeval x f → y' ^ 2 = Polynomial.aeval x' g → eval ![x, x'] G ≠ 0 →
        (Nat.gcd x.den x'.den : ℝ) ≤ C * ((logHeightLogDef x : ℝ) * logHeightLogDef x') ^ ε

def IsMvpolyPolySeparableExistsPred2 : Prop :=
  ∀ f g : Polynomial ℤ, f.Monic → g.Monic → f.natDegree = 3 → g.natDegree = 3 →
    (f.map (Int.castRingHom ℚ)).Separable → (g.map (Int.castRingHom ℚ)).Separable →
    ∀ (P : (polyDef_96 f).toAffine.Point) (Q : (polyDef_96 g).toAffine.Point),
      (∀ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 →
        {n : ℕ | n • P ≠ 0 ∧ n • Q ≠ 0 ∧ eval ![matrixLinearDef_1008 (n • P), matrixLinearDef_1008 (n • Q)] G = 0}.Finite) →
      ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, n • P ≠ 0 → n • Q ≠ 0 →
        log (Nat.gcd (matrixLinearDef_1008 (n • P)).den (matrixLinearDef_1008 (n • Q)).den : ℝ) ≤ ε * (n : ℝ) ^ 2

def IsMvpolyPolySeparableExistsPred6 : Prop :=
  ∀ f : Polynomial ℤ, f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable →
    ∀ S : Finset ℕ, ∀ ε > (0 : ℝ), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ ∃ C : ℝ, ∀ x y u : ℚ,
      y ^ 2 = Polynomial.aeval x f → u ≠ 0 → (u.num * u.den).natAbs.primeFactors ⊆ S →
        eval ![x, u] G ≠ 0 →
          (Int.gcd x.den (u.num - u.den) : ℝ) ≤ C * ((logHeightLogDef x : ℝ) * logHeightLogDef u) ^ ε

def IsMvpolyPolyExistsPred88 : Prop :=
  ∀ ε > (0 : ℝ), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ ∃ C : ℝ, ∀ x x' : ℚ, eval ![x, x'] G ≠ 0 →
    (Int.gcd (x.num - x.den) (x'.num - x'.den) : ℝ) ≤
      C * naturalRadical (x.num * x.den * (x'.num * x'.den)).natAbs * ((logHeightLogDef x : ℝ) * logHeightLogDef x') ^ ε

def IsMvpolyPolyNatDegExistsPred14 : Prop :=
  ∀ (φ ψ : Polynomial ℤ) (d : ℕ), 2 ≤ d → φ.natDegree = d → ψ.natDegree = d →
    ∀ α β x₀ x₀' : ℤ, IsPolyDerivPolyEqZeroPred φ α → IsPolyDerivPolyEqZeroPred ψ β →
    (∀ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 →
      {n : ℕ | eval ![(((derivAbsDef_12 φ n).eval x₀ : ℤ) : ℚ), (((derivAbsDef_12 ψ n).eval x₀' : ℤ) : ℚ)] G = 0}.Finite) →
    ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀,
      log (Int.gcd ((derivAbsDef_12 φ n).eval x₀ - α) ((derivAbsDef_12 ψ n).eval x₀' - β) : ℝ) ≤ ε * (d : ℝ) ^ n

def IsMvpolyPolySeparableExistsPred4 : Prop :=
  ∀ f g : Polynomial ℤ, (f.map (Int.castRingHom ℚ)).Separable →
    (g.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → 1 ≤ g.natDegree →
    ∀ ε > (0 : ℝ), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ ∃ C : ℝ, ∀ a a' : ℤ,
      eval ![(a : ℚ), (a' : ℚ)] G ≠ 0 →
        (Int.gcd (f.eval a) (g.eval a') : ℝ) ≤ C * (max |(a : ℝ)| 1 * max |(a' : ℝ)| 1) ^ (1 + ε) ∧
          |((f.eval a * g.eval a' : ℤ) : ℝ)| ≤
            C * (max |(a : ℝ)| 1 * max |(a' : ℝ)| 1) ^ (1 + ε) *
              naturalRadical (f.eval a * g.eval a').natAbs

def IsAbelianHeightsEqPred816 : Prop := IsAbelianHeightsExistsPred142 → IsMvpolyPolyCoprimeExistsPred2

def IsAbelianHeightsEqPred134 : Prop := IsAbelianHeightsExistsPred142 → IsMvpolyPolySeparableExistsPred

def IsAbelianHeightsEqPred1162 : Prop := IsAbelianHeightsExistsPred142 → IsMvpolyPolySeparableExistsPred2

def IsAbelianHeightsEqPred990 : Prop := IsAbelianHeightsExistsPred142 → IsMvpolyPolySeparableExistsPred6

def IsAbelianHeightsEqPred24 : Prop := IsAbelianHeightsExistsPred142 → IsMvpolyPolyExistsPred88

def IsAbelianHeightsEqPred180 : Prop := IsAbelianHeightsExistsPred142 → IsMvpolyPolyNatDegExistsPred14

def IsMvpolyPolyEqPred116 : Prop := IsAbelianHeightsExistsPred142 → IsMvpolyPolySeparableExistsPred4

namespace AbelianHeightsDefsNs

open ArtinGaloisNs490

section Defs

def mvpolyPolyProdDef_16 (N k : ℕ) (S : Fin k → Finset (Fin N)) : MvPolynomial (Fin (N + k + 1)) ℤ :=
  X 0 * (∏ a : Fin N, X (mvpolyPolyAbsDef_14 (k := k) a)) *
    (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
      (X (mvpolyPolyAbsDef_14 (k := k) p.1) - X (mvpolyPolyAbsDef_14 (k := k) p.2))) *
    ∏ i : Fin k, ∏ a ∈ S i, (X (mvpolyPolyDef_384 (N := N) i) - X (mvpolyPolyAbsDef_14 (k := k) a))

variable {L : Type} [Field L]

def abelianHeightsDef_600 {N : ℕ} (A : Finset (Fin N)) (e : Fin N → L) (x : L) : Fin N → L :=
  fun a => if a ∈ A then (x - e a)⁻¹ else 0

def abelianHeightsDef_610 [NumberField L] {N k : ℕ} (S : Fin k → Finset (Fin N)) (e : Fin N → L)
    (x : Fin k → L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : (∃ a, v.valuation L (e a) ≠ 1) ∨
      (∃ i, 1 < v.valuation L (x i)) ∨ (∃ a b, a ≠ b ∧ v.valuation L (e a - e b) < 1) ∨
      ∃ i, ∃ a ∈ S i, v.valuation L (x i - e a) < 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ L

end Defs

def IsMvpolyPolyPropPred174 {N k m : ℕ} (F : MvPolynomial (Fin (N + k + 1)) ℤ)
    (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K)
    (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k) : Prop :=
  Q.x ∘ Fin.cast (congrArg (· + 1) hM).symm = sumDef_458 E Y ∧
    RingHom.ker (aeval E : MvPolynomial (Fin N) ℚ →ₐ[ℚ] Q.K) = P ∧
    IsTranscendenceBasis ℚ (Fin.append (E ∘ I) Y) ∧
    (∀ a, IsAlgebraic (Algebra.adjoin ℚ (Set.range (E ∘ I))) (E a)) ∧
    (∀ j l : Fin (m + k),
      Q.deriv_sum_eq_of_coeff_lem (Fin.cast hn.symm j) (Fin.append (E ∘ I) Y l) = if j = l then 1 else 0) ∧
    ∀ j, Q.g j = rename (Fin.cast (congrArg (· + 1) hM).symm) F

def IsMvpolyPolyIdealNeZeroPred2 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (K : Type) [Field K] [CharZero K]
    (E : Fin N → K) (Y : Fin k → K) (I : Fin m → Fin N), IsMvpolyPolyPrimeNePred P →
    RingHom.ker (aeval E : MvPolynomial (Fin N) ℚ →ₐ[ℚ] K) = P →
    AlgebraicIndependent ℚ (Fin.append (E ∘ I) Y) →
    (∀ a, IsAlgebraic (Algebra.adjoin ℚ (Set.range (E ∘ I))) (E a)) →
      aeval (sumDef_458 E Y) (zmodZmodDef_22 N k) ≠ 0 ∧
        ∀ S : Fin k → Finset (Fin N), aeval (sumDef_458 E Y) (mvpolyPolyProdDef_16 N k S) ≠ 0

def IsMvpolyPolyIdealExistsPred88 : Prop :=
  ∀ (N k : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (S : Fin k → Finset (Fin N)), IsMvpolyPolyPrimeNePred P →
    ∃ (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K) (m : ℕ) (I : Fin m → Fin N)
      (hM : Q.M = N + k) (hn : Q.n = m + k), IsMvpolyPolyPropPred174 (mvpolyPolyProdDef_16 N k S) P Q E Y I hM hn

def IsAbelianHeightsEqPred1080 : Prop := IsMvpolyPolyIdealExistsPred104 → IsMvpolyPolyIdealNeZeroPred2 → IsMvpolyPolyIdealExistsPred88

def IsMvpolyPolyIdealMemPred : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (S : Fin k → Finset (Fin N)) (Q : Pair)
    (E : Fin N → Q.K) (Y : Fin k → Q.K) (I : Fin m → Fin N) (hM : Q.M = N + k)
    (hn : Q.n = m + k), IsMvpolyPolyPrimeNePred P → IsMvpolyPolyPropPred174 (mvpolyPolyProdDef_16 N k S) P Q E Y I hM hn →
      ∀ b q, (∀ a, Q.IsPrimeExistsPred4 b q (E a)) ∧ ∀ i, ∀ a ∈ S i, Q.IsPrimeExistsPred4 b q (Y i - E a)

def IsMvpolyPolyIdealEqPred24 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (F : MvPolynomial (Fin (N + k + 1)) ℤ)
    (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K) (I : Fin m → Fin N) (hM : Q.M = N + k)
    (hn : Q.n = m + k), IsMvpolyPolyPrimeNePred P → IsMvpolyPolyPropPred174 F P Q E Y I hM hn →
      ∀ α : Fin k → Fin N,
        Q.matrixDetDef_90 (Fin.append (E ∘ I) (fun i => Y i - E (α i)) ∘ Fin.cast hn) =
          (∏ j, E (I j))⁻¹ * ∏ i, (Y i - E (α i))⁻¹

def IsAbelianHeightsEqPred850 : Prop := IsMvpolyPolyIdealEqPred4 → IsMvpolyPolyIdealNeZeroPred2 → IsMvpolyPolyIdealEqPred24

def IsMvpolyPolyIdealExistsPred126 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (F : MvPolynomial (Fin (N + k + 1)) ℤ)
    (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K) (I : Fin m → Fin N) (hM : Q.M = N + k)
    (hn : Q.n = m + k), IsMvpolyPolyPrimeNePred P → IsMvpolyPolyPropPred174 F P Q E Y I hM hn →
      ∀ (M' : ℕ) (f : Fin M' → Q.K) (U : Q.PolynomialRingsNs1768 f),
        ∃ G : MvPolynomial (Fin k) (MvPolynomial (Fin N) ℚ), (∃ μ, G.coeff μ ∉ P) ∧
          ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : Fin k → L), IsWittMvpolyPolyEqZeroPred2 P e →
            abelianHeightsDef_36 G e x ≠ 0 → ∃ φ : U.A →ₐ[ℚ] L,
              ∀ i, φ ⟨Q.x (Fin.cast (congrArg (· + 1) hM).symm i), U.matrix_linear_mem_lem_1556 _⟩ = sumDef_458 e x i

def IsAbelianHeightsEqPred472 : Prop := IsMvpolyPolyIdealExistsPred172 → IsMvpolyPolyIdealNeZeroPred2 → IsMvpolyPolyIdealExistsPred126

def IsMvpolyPolyIdealEqPred14 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (S : Fin k → Finset (Fin N)) (Q : Pair)
    (E : Fin N → Q.K) (Y : Fin k → Q.K) (I : Fin m → Fin N) (hM : Q.M = N + k)
    (hn : Q.n = m + k), IsMvpolyPolyPrimeNePred P → IsMvpolyPolyPropPred174 (mvpolyPolyProdDef_16 N k S) P Q E Y I hM hn →
      ∀ (M' : ℕ) (f : Fin M' → Q.K) (U : Q.PolynomialRingsNs1768 f) (L : Type) [Field L] [NumberField L]
        (φ : U.A →ₐ[ℚ] L) (e : Fin N → L) (x : Fin k → L),
        (∀ i, φ ⟨Q.x (Fin.cast (congrArg (· + 1) hM).symm i), U.matrix_linear_mem_lem_1556 _⟩ = sumDef_458 e x i) →
        IsPrimeSpectrumInjNeZeroPred e → (∀ i, ∀ a ∈ S i, x i ≠ e a) →
          Q.IsPrimeSpectrumIdealNormIdealLtPred4 (fun i => φ ⟨Q.x i, U.matrix_linear_mem_lem_1556 i⟩) ≤ abelianHeightsDef_610 S e x

def IsMvpolyPolyIdealExistsPred48 (err : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (N k d : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)), IsMvpolyPolyPrimeNePred P →
    ∀ S : Fin k → Finset (Fin N), (∀ i, (S i).Nonempty) → ∀ ε > (0 : ℝ),
    ∃ (G : MvPolynomial (Fin k) (MvPolynomial (Fin N) ℚ)) (C : ℝ), (∃ μ, G.coeff μ ∉ P) ∧
      ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = d →
        ∀ (e : Fin N → L) (x : Fin k → L), IsWittMvpolyPolyEqZeroPred2 P e → IsPrimeSpectrumInjNeZeroPred e →
          (∀ i, ∀ a ∈ S i, x i ≠ e a) → abelianHeightsDef_36 G e x ≠ 0 →
            ∑ i, logHeightFinrankDef (abelianHeightsDef_600 (S i) e (x i)) ≤
              abelianHeightsDef_610 S e x + ε * logHeightFinrankDef (sumDef_458 e x) + err d C (log |(discr L : ℝ)|)

def IsAbelianHeightsEqPred452 : Prop :=
  IsMvpolyPolyIdealExistsPred88 → IsMvpolyPolyIdealMemPred → IsMvpolyPolyIdealEqPred24 → LogHeightFinrankStruct20 → IsMvpolyPolyIdealEqPred14 →
    IsMvpolyPolyIdealExistsPred126 →
      (IsAbelianHeightsExistsPred258 → IsMvpolyPolyIdealExistsPred48 abelianHeightsDef_684) ∧ (IsAbelianHeightsExistsPred142 → IsMvpolyPolyIdealExistsPred48 abelianHeightsDef_802)

def CardStruct42 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N : ℕ) (e : Fin N → L) (A : Finset (Fin N)),
    Set.InjOn e A → ∃ C : ℝ, ∀ x : L, (∀ a ∈ A, x ≠ e a) →
      ((A.card : ℝ) - 1) * ht x - C ≤ logHeightFinrankDef (abelianHeightsDef_600 A e x)

def SumStruct124 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (e : Fin N → L), ∃ C : ℝ,
    ∀ x : Fin k → L, logHeightFinrankDef (sumDef_458 e x) ≤ ∑ i, ht (x i) + C

def PolyCoprimeStruct : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (e : Fin N → L) (S : Fin k → Finset (Fin N))
    (F : Fin k → Polynomial ℤ), IsPrimeSpectrumInjNeZeroPred e → (∀ i, F i ≠ 0) →
    (∀ i, ∀ a ∈ S i, Polynomial.aeval (e a) (F i) = 0) → ∃ C : ℝ,
      ∀ a b : Fin k → ℤ, (∀ i, b i ≠ 0) → (∀ i, IsCoprime (a i) (b i)) →
        (∀ i, coeffNatDegSumDef_18 (F i) (a i) (b i) ≠ 0) →
          abelianHeightsDef_610 S e (fun i => (a i : L) / b i) ≤
            log (naturalRadical (∏ i, b i * coeffNatDegSumDef_18 (F i) (a i) (b i)).natAbs) + C

def MvpolyPolyStruct314 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (k : ℕ) (G : MvPolynomial (Fin k) L), G ≠ 0 →
    ∃ G' : MvPolynomial (Fin k) ℚ, G' ≠ 0 ∧
      ∀ x : Fin k → ℚ, eval x G' ≠ 0 → eval (fun i => (x i : L)) G ≠ 0

def SumStruct46 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (x : ℚ), ht (x : L) = log (logHeightLogDef x : ℝ)

def IsPolySeparableCardExistsPred : Prop :=
  ∀ f g : Polynomial ℤ, (f.map (Int.castRingHom ℚ)).Separable →
    (g.map (Int.castRingHom ℚ)).Separable →
    ∃ (c : ℤ) (L : Type) (_ : Field L) (_ : NumberField L) (N : ℕ) (e : Fin N → L)
      (A B : Finset (Fin N)), IsPrimeSpectrumInjNeZeroPred e ∧ A.card = f.natDegree ∧ B.card = g.natDegree ∧
      (∀ a ∈ A, Polynomial.aeval (e a) (f.comp (Polynomial.X - Polynomial.C c)) = 0) ∧
      (∀ a ∈ B, Polynomial.aeval (e a) (g.comp (Polynomial.X - Polynomial.C c)) = 0) ∧
      ∀ a b : ℤ, coeffNatDegSumDef_18 (f.comp (Polynomial.X - Polynomial.C c)) (a + c * b) b = coeffNatDegSumDef_18 f a b ∧
        coeffNatDegSumDef_18 (g.comp (Polynomial.X - Polynomial.C c)) (a + c * b) b = coeffNatDegSumDef_18 g a b

def IsAbelianHeightsEqPred964 : Prop :=
  IsMvpolyPolyIdealExistsPred48 abelianHeightsDef_802 → CardStruct42 → SumStruct124 → PolyCoprimeStruct →
    MvpolyPolyStruct314 → SumStruct46 → IsPolySeparableCardExistsPred → IsMvpolyPolyCoprimeExistsPred2

def IsAbelianHeightsNeZeroPred78 : Prop :=
  ∀ u v : ℤ, u ≠ 0 → v ≠ 0 →
    naturalRadical (u * v).natAbs * Int.gcd u v ≤ (u * v).natAbs ∧
      naturalRadical (u * v).natAbs ≤ naturalRadical u.natAbs * naturalRadical v.natAbs ∧
      naturalRadical (u ^ 2).natAbs = naturalRadical u.natAbs ∧ naturalRadical u.natAbs ≤ u.natAbs

def IsPolyNatDegAbsExistsPred4 : Prop :=
  ∀ f : Polynomial ℤ, f.Monic → f.natDegree = 3 → ∃ C : ℝ, ∀ x y : ℚ,
    y ^ 2 = Polynomial.aeval x f → ∃ b w : ℤ, (x.den : ℤ) = b ^ 2 ∧
      coeffNatDegSumDef_18 f x.num x.den = w ^ 2 ∧ |((b * w : ℤ) : ℝ)| ≤ C * (logHeightLogDef x : ℝ) ^ 2

def IsAbelianHeightsEqPred532 : Prop :=
  IsMvpolyPolyCoprimeExistsPred2 → IsAbelianHeightsNeZeroPred78 → IsPolyNatDegAbsExistsPred4 → IsMvpolyPolySeparableExistsPred

def IsPolySeparableNatDegExistsPred4 : Prop :=
  ∀ f : Polynomial ℤ, f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable →
    ∀ P : (polyDef_96 f).toAffine.Point, ∃ C : ℝ, ∀ n : ℕ,
      log (logHeightLogDef (matrixLinearDef_1008 (n • P)) : ℝ) ≤ C * ((n : ℝ) ^ 2 + 1)

def IsAbelianHeightsEqPred762 : Prop :=
  IsMvpolyPolySeparableExistsPred → IsPolySeparableNatDegExistsPred4 → IsMvpolyPolySeparableExistsPred2

def IsAbelianHeightsEqPred456 : Prop :=
  IsMvpolyPolyCoprimeExistsPred2 → IsAbelianHeightsNeZeroPred78 → IsPolyNatDegAbsExistsPred4 → IsMvpolyPolySeparableExistsPred6

def IsAbelianHeightsEqPred248 : Prop := IsMvpolyPolyCoprimeExistsPred2 → IsAbelianHeightsNeZeroPred78 → IsMvpolyPolyExistsPred88

def IsPolySeparableNatDegLePred : Prop :=
  ∀ (φ : Polynomial ℤ) (d : ℕ), 2 ≤ d → φ.natDegree = d → ∀ α : ℤ, IsPolyDerivPolyEqZeroPred φ α →
    ∀ i : ℕ, 1 ≤ i →
      ((derivAbsDef_12 φ i - Polynomial.C α).map (Int.castRingHom ℚ)).Separable ∧
        (derivAbsDef_12 φ i - Polynomial.C α).natDegree = d ^ i

def IsPolyNatDegAbsExistsPred2 : Prop :=
  ∀ (φ : Polynomial ℤ) (d : ℕ), 2 ≤ d → φ.natDegree = d → ∀ x₀ : ℤ, ∃ C : ℝ, ∀ n : ℕ,
    log (max |(((derivAbsDef_12 φ n).eval x₀ : ℤ) : ℝ)| 1) ≤ C * (d : ℝ) ^ n

def IsAbelianHeightsEqPred672 : Prop :=
  IsMvpolyPolyCoprimeExistsPred2 → IsAbelianHeightsNeZeroPred78 → IsPolySeparableNatDegLePred → IsPolyNatDegAbsExistsPred2 → IsMvpolyPolyNatDegExistsPred14

def IsAbelianHeightsEqPred572 : Prop := IsMvpolyPolyCoprimeExistsPred2 → IsAbelianHeightsNeZeroPred78 → IsMvpolyPolySeparableExistsPred4

end AbelianHeightsDefsNs

end Corollaries
