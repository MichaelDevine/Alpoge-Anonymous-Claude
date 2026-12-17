module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly99
public import Proofs.NumberField.NumberFieldPolyFinrank3

@[expose] public section

noncomputable section

namespace AuxNs3019

open NumberField Height IsDedekindDomain Real Module MvPolynomial aux_sym_4157

def auxDef_11740 (x : ℚ) : ℕ := max x.num.natAbs x.den

def weierstrassPolyCoeffDef (f : Polynomial ℤ) : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := (f.coeff 2 : ℚ)
  a₃ := 0
  a₄ := (f.coeff 1 : ℚ)
  a₆ := (f.coeff 0 : ℚ)

def aux_sym_6969 {W : WeierstrassCurve ℚ} : W.toAffine.Point → ℚ
  | .zero => 0
  | .some x _ _ => x

def polyDef_70 (φ : Polynomial ℤ) : ℕ → Polynomial ℤ
  | 0 => Polynomial.X
  | i + 1 => φ.comp (polyDef_70 φ i)

def polyComplexAevalDef_6 (φ : Polynomial ℤ) (α : ℤ) : Prop :=
  ∀ c : ℂ, Polynomial.aeval c (Polynomial.derivative φ) = 0 → ∀ k : ℕ, 1 ≤ k →
    Polynomial.aeval c (polyDef_70 φ k) ≠ (α : ℂ)

def mvpolyPolyEvalDef_5 : Prop :=
  ∀ f g : Polynomial ℤ, (f.map (Int.castRingHom ℚ)).Separable →
    (g.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → 1 ≤ g.natDegree →
    ∀ ε > (0 : ℝ), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ ∃ c > (0 : ℝ),
      ∀ a b a' b' : ℤ, IsCoprime a b → IsCoprime a' b' → b ≠ 0 → b' ≠ 0 →
        aux_decl_911 f a b ≠ 0 → aux_decl_911 g a' b' ≠ 0 → eval ![(a / b : ℚ), (a' / b' : ℚ)] G ≠ 0 →
          c * max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - ε) *
              max |(a' : ℝ)| |(b' : ℝ)| ^ ((g.natDegree : ℝ) - 1 - ε) ≤
            (aux_sym_9553 (b * aux_decl_911 f a b * (b' * aux_decl_911 g a' b')).natAbs : ℝ)

def mvpolyPolyAevalDef_3 : Prop :=
  ∀ f g : Polynomial ℤ, f.Monic → g.Monic → f.natDegree = 3 → g.natDegree = 3 →
    (f.map (Int.castRingHom ℚ)).Separable → (g.map (Int.castRingHom ℚ)).Separable →
    ∀ ε > (0 : ℝ), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ ∃ C : ℝ, ∀ x y x' y' : ℚ,
      y ^ 2 = Polynomial.aeval x f → y' ^ 2 = Polynomial.aeval x' g → eval ![x, x'] G ≠ 0 →
        (Nat.gcd x.den x'.den : ℝ) ≤ C * ((auxDef_11740 x : ℝ) * auxDef_11740 x') ^ ε

def mvpolyPolyLogDef : Prop :=
  ∀ f g : Polynomial ℤ, f.Monic → g.Monic → f.natDegree = 3 → g.natDegree = 3 →
    (f.map (Int.castRingHom ℚ)).Separable → (g.map (Int.castRingHom ℚ)).Separable →
    ∀ (P : (weierstrassPolyCoeffDef f).toAffine.Point) (Q : (weierstrassPolyCoeffDef g).toAffine.Point),
      (∀ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 →
        {n : ℕ | n • P ≠ 0 ∧ n • Q ≠ 0 ∧ eval ![aux_sym_6969 (n • P), aux_sym_6969 (n • Q)] G = 0}.Finite) →
      ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, n • P ≠ 0 → n • Q ≠ 0 →
        log (Nat.gcd (aux_sym_6969 (n • P)).den (aux_sym_6969 (n • Q)).den : ℝ) ≤ ε * (n : ℝ) ^ 2

def mvpolyPolyFinsetDef_22 : Prop :=
  ∀ f : Polynomial ℤ, f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable →
    ∀ S : Finset ℕ, ∀ ε > (0 : ℝ), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ ∃ C : ℝ, ∀ x y u : ℚ,
      y ^ 2 = Polynomial.aeval x f → u ≠ 0 → (u.num * u.den).natAbs.primeFactors ⊆ S →
        eval ![x, u] G ≠ 0 →
          (Int.gcd x.den (u.num - u.den) : ℝ) ≤ C * ((auxDef_11740 x : ℝ) * auxDef_11740 u) ^ ε

def mvpolyEvalDef_14 : Prop :=
  ∀ ε > (0 : ℝ), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ ∃ C : ℝ, ∀ x x' : ℚ, eval ![x, x'] G ≠ 0 →
    (Int.gcd (x.num - x.den) (x'.num - x'.den) : ℝ) ≤
      C * aux_sym_9553 (x.num * x.den * (x'.num * x'.den)).natAbs * ((auxDef_11740 x : ℝ) * auxDef_11740 x') ^ ε

def mvpolyPolyLogDef_2 : Prop :=
  ∀ (φ ψ : Polynomial ℤ) (d : ℕ), 2 ≤ d → φ.natDegree = d → ψ.natDegree = d →
    ∀ α β x₀ x₀' : ℤ, polyComplexAevalDef_6 φ α → polyComplexAevalDef_6 ψ β →
    (∀ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 →
      {n : ℕ | eval ![(((polyDef_70 φ n).eval x₀ : ℤ) : ℚ), (((polyDef_70 ψ n).eval x₀' : ℤ) : ℚ)] G = 0}.Finite) →
    ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀,
      log (Int.gcd ((polyDef_70 φ n).eval x₀ - α) ((polyDef_70 ψ n).eval x₀' - β) : ℝ) ≤ ε * (d : ℝ) ^ n

def mvpolyPolyEvalDef_6 : Prop :=
  ∀ f g : Polynomial ℤ, (f.map (Int.castRingHom ℚ)).Separable →
    (g.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → 1 ≤ g.natDegree →
    ∀ ε > (0 : ℝ), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ ∃ C : ℝ, ∀ a a' : ℤ,
      eval ![(a : ℚ), (a' : ℚ)] G ≠ 0 →
        (Int.gcd (f.eval a) (g.eval a') : ℝ) ≤ C * (max |(a : ℝ)| 1 * max |(a' : ℝ)| 1) ^ (1 + ε) ∧
          |((f.eval a * g.eval a' : ℤ) : ℝ)| ≤
            C * (max |(a : ℝ)| 1 * max |(a' : ℝ)| 1) ^ (1 + ε) *
              aux_sym_9553 (f.eval a * g.eval a').natAbs

def auxDef_9943 : Prop := auxDef_7018 → mvpolyPolyEvalDef_5

def auxDef_1696 : Prop := auxDef_7018 → mvpolyPolyAevalDef_3

def auxDef_13797 : Prop := auxDef_7018 → mvpolyPolyLogDef

def auxDef_12069 : Prop := auxDef_7018 → mvpolyPolyFinsetDef_22

def auxDef_550 : Prop := auxDef_7018 → mvpolyEvalDef_14

def auxDef_2338 : Prop := auxDef_7018 → mvpolyPolyLogDef_2

def auxDef_11436 : Prop := auxDef_7018 → mvpolyPolyEvalDef_6

namespace WeierstrassNumberFieldNs

open AuxNs1254

section Defs

def mvpolyFinsetProdDef_6 (N k : ℕ) (S : Fin k → Finset (Fin N)) : MvPolynomial (Fin (N + k + 1)) ℤ :=
  X 0 * (∏ a : Fin N, X (auxDef_3248 (k := k) a)) *
    (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
      (X (auxDef_3248 (k := k) p.1) - X (auxDef_3248 (k := k) p.2))) *
    ∏ i : Fin k, ∏ a ∈ S i, (X (auxDef_3548 (N := N) i) - X (auxDef_3248 (k := k) a))

variable {L : Type} [Field L]

def finsetDef_316 {N : ℕ} (A : Finset (Fin N)) (e : Fin N → L) (x : L) : Fin N → L :=
  fun a => if a ∈ A then (x - e a)⁻¹ else 0

def numberFieldFinrankIdealDef_32 [NumberField L] {N k : ℕ} (S : Fin k → Finset (Fin N)) (e : Fin N → L)
    (x : Fin k → L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : (∃ a, v.valuation L (e a) ≠ 1) ∨
      (∃ i, 1 < v.valuation L (x i)) ∨ (∃ a b, a ≠ b ∧ v.valuation L (e a - e b) < 1) ∨
      ∃ i, ∃ a ∈ S i, v.valuation L (x i - e a) < 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ L

end Defs

def mvpolyIdealRingHomDef_30 {N k m : ℕ} (F : MvPolynomial (Fin (N + k + 1)) ℤ)
    (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K)
    (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k) : Prop :=
  Q.x ∘ Fin.cast (congrArg (· + 1) hM).symm = aux_sym_7399 E Y ∧
    RingHom.ker (aeval E : MvPolynomial (Fin N) ℚ →ₐ[ℚ] Q.K) = P ∧
    IsTranscendenceBasis ℚ (Fin.append (E ∘ I) Y) ∧
    (∀ a, IsAlgebraic (Algebra.adjoin ℚ (Set.range (E ∘ I))) (E a)) ∧
    (∀ j l : Fin (m + k),
      Q.aux_sym_1508 (Fin.cast hn.symm j) (Fin.append (E ∘ I) Y l) = if j = l then 1 else 0) ∧
    ∀ j, Q.g j = rename (Fin.cast (congrArg (· + 1) hM).symm) F

def mvpolyIdealRingHomDef_10 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (K : Type) [Field K] [CharZero K]
    (E : Fin N → K) (Y : Fin k → K) (I : Fin m → Fin N), mvpolyIdealDef_20 P →
    RingHom.ker (aeval E : MvPolynomial (Fin N) ℚ →ₐ[ℚ] K) = P →
    AlgebraicIndependent ℚ (Fin.append (E ∘ I) Y) →
    (∀ a, IsAlgebraic (Algebra.adjoin ℚ (Set.range (E ∘ I))) (E a)) →
      aeval (aux_sym_7399 E Y) (auxDef_618 N k) ≠ 0 ∧
        ∀ S : Fin k → Finset (Fin N), aeval (aux_sym_7399 E Y) (mvpolyFinsetProdDef_6 N k S) ≠ 0

def mvpolyIdealFinsetDef_7 : Prop :=
  ∀ (N k : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (S : Fin k → Finset (Fin N)), mvpolyIdealDef_20 P →
    ∃ (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K) (m : ℕ) (I : Fin m → Fin N)
      (hM : Q.M = N + k) (hn : Q.n = m + k), mvpolyIdealRingHomDef_30 (mvpolyFinsetProdDef_6 N k S) P Q E Y I hM hn

def auxDef_13000 : Prop := mvpolyIdealDef_29 → mvpolyIdealRingHomDef_10 → mvpolyIdealFinsetDef_7

def mvpolyIdealFinsetDef_4 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (S : Fin k → Finset (Fin N)) (Q : Pair)
    (E : Fin N → Q.K) (Y : Fin k → Q.K) (I : Fin m → Fin N) (hM : Q.M = N + k)
    (hn : Q.n = m + k), mvpolyIdealDef_20 P → mvpolyIdealRingHomDef_30 (mvpolyFinsetProdDef_6 N k S) P Q E Y I hM hn →
      ∀ b q, (∀ a, Q.aevalDef_2 b q (E a)) ∧ ∀ i, ∀ a ∈ S i, Q.aevalDef_2 b q (Y i - E a)

def mvpolyIdealProdDef_2 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (F : MvPolynomial (Fin (N + k + 1)) ℤ)
    (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K) (I : Fin m → Fin N) (hM : Q.M = N + k)
    (hn : Q.n = m + k), mvpolyIdealDef_20 P → mvpolyIdealRingHomDef_30 F P Q E Y I hM hn →
      ∀ α : Fin k → Fin N,
        Q.aux_sym_10671 (Fin.append (E ∘ I) (fun i => Y i - E (α i)) ∘ Fin.cast hn) =
          (∏ j, E (I j))⁻¹ * ∏ i, (Y i - E (α i))⁻¹

def auxDef_10401 : Prop := mvpolyIdealProdDef → mvpolyIdealRingHomDef_10 → mvpolyIdealProdDef_2

def numberFieldMvpolyIdealDef_9 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (F : MvPolynomial (Fin (N + k + 1)) ℤ)
    (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K) (I : Fin m → Fin N) (hM : Q.M = N + k)
    (hn : Q.n = m + k), mvpolyIdealDef_20 P → mvpolyIdealRingHomDef_30 F P Q E Y I hM hn →
      ∀ (M' : ℕ) (f : Fin M' → Q.K) (U : Q.AuxNs5284 f),
        ∃ G : MvPolynomial (Fin k) (MvPolynomial (Fin N) ℚ), (∃ μ, G.coeff μ ∉ P) ∧
          ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : Fin k → L), mvpolyAevalDef_105 P e →
            aux_sym_636 G e x ≠ 0 → ∃ φ : U.A →ₐ[ℚ] L,
              ∀ i, φ ⟨Q.x (Fin.cast (congrArg (· + 1) hM).symm i), U.aux_sym_6316 _⟩ = aux_sym_7399 e x i

def auxDef_5475 : Prop := numberFieldMvpolyIdealDef_13 → mvpolyIdealRingHomDef_10 → numberFieldMvpolyIdealDef_9

def numberFieldMvpolyIdealDef_4 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (S : Fin k → Finset (Fin N)) (Q : Pair)
    (E : Fin N → Q.K) (Y : Fin k → Q.K) (I : Fin m → Fin N) (hM : Q.M = N + k)
    (hn : Q.n = m + k), mvpolyIdealDef_20 P → mvpolyIdealRingHomDef_30 (mvpolyFinsetProdDef_6 N k S) P Q E Y I hM hn →
      ∀ (M' : ℕ) (f : Fin M' → Q.K) (U : Q.AuxNs5284 f) (L : Type) [Field L] [NumberField L]
        (φ : U.A →ₐ[ℚ] L) (e : Fin N → L) (x : Fin k → L),
        (∀ i, φ ⟨Q.x (Fin.cast (congrArg (· + 1) hM).symm i), U.aux_sym_6316 _⟩ = aux_sym_7399 e x i) →
        auxDef_10889 e → (∀ i, ∀ a ∈ S i, x i ≠ e a) →
          Q.logSumDef_13 (fun i => φ ⟨Q.x i, U.aux_sym_6316 i⟩) ≤ numberFieldFinrankIdealDef_32 S e x

def numberFieldMvpolyFinrankDef_38 (err : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (N k d : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)), mvpolyIdealDef_20 P →
    ∀ S : Fin k → Finset (Fin N), (∀ i, (S i).Nonempty) → ∀ ε > (0 : ℝ),
    ∃ (G : MvPolynomial (Fin k) (MvPolynomial (Fin N) ℚ)) (C : ℝ), (∃ μ, G.coeff μ ∉ P) ∧
      ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = d →
        ∀ (e : Fin N → L) (x : Fin k → L), mvpolyAevalDef_105 P e → auxDef_10889 e →
          (∀ i, ∀ a ∈ S i, x i ≠ e a) → aux_sym_636 G e x ≠ 0 →
            ∑ i, finrankDef_6 (finsetDef_316 (S i) e (x i)) ≤
              numberFieldFinrankIdealDef_32 S e x + ε * finrankDef_6 (aux_sym_7399 e x) + err d C (log |(discr L : ℝ)|)

def auxDef_5335 : Prop :=
  mvpolyIdealFinsetDef_7 → mvpolyIdealFinsetDef_4 → mvpolyIdealProdDef_2 → numberFieldDef_150 → numberFieldMvpolyIdealDef_4 →
    numberFieldMvpolyIdealDef_9 →
      (auxDef_11775 → numberFieldMvpolyFinrankDef_38 auxDef_11253) ∧ (auxDef_7018 → numberFieldMvpolyFinrankDef_38 auxDef_13274)

def numberFieldFinsetCardDef_3 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N : ℕ) (e : Fin N → L) (A : Finset (Fin N)),
    Set.InjOn e A → ∃ C : ℝ, ∀ x : L, (∀ a ∈ A, x ≠ e a) →
      ((A.card : ℝ) - 1) * ht x - C ≤ finrankDef_6 (finsetDef_316 A e x)

def numberFieldSumDef_11 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (e : Fin N → L), ∃ C : ℝ,
    ∀ x : Fin k → L, finrankDef_6 (aux_sym_7399 e x) ≤ ∑ i, ht (x i) + C

def numberFieldPolyLogDef_2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (e : Fin N → L) (S : Fin k → Finset (Fin N))
    (F : Fin k → Polynomial ℤ), auxDef_10889 e → (∀ i, F i ≠ 0) →
    (∀ i, ∀ a ∈ S i, Polynomial.aeval (e a) (F i) = 0) → ∃ C : ℝ,
      ∀ a b : Fin k → ℤ, (∀ i, b i ≠ 0) → (∀ i, IsCoprime (a i) (b i)) →
        (∀ i, aux_decl_911 (F i) (a i) (b i) ≠ 0) →
          numberFieldFinrankIdealDef_32 S e (fun i => (a i : L) / b i) ≤
            log (aux_sym_9553 (∏ i, b i * aux_decl_911 (F i) (a i) (b i)).natAbs) + C

def numberFieldMvpolyEvalDef_9 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (k : ℕ) (G : MvPolynomial (Fin k) L), G ≠ 0 →
    ∃ G' : MvPolynomial (Fin k) ℚ, G' ≠ 0 ∧
      ∀ x : Fin k → ℚ, eval x G' ≠ 0 → eval (fun i => (x i : L)) G ≠ 0

def numberFieldDef_66 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (x : ℚ), ht (x : L) = log (auxDef_11740 x : ℝ)

def numberFieldPolyFinsetDef_5 : Prop :=
  ∀ f g : Polynomial ℤ, (f.map (Int.castRingHom ℚ)).Separable →
    (g.map (Int.castRingHom ℚ)).Separable →
    ∃ (c : ℤ) (L : Type) (_ : Field L) (_ : NumberField L) (N : ℕ) (e : Fin N → L)
      (A B : Finset (Fin N)), auxDef_10889 e ∧ A.card = f.natDegree ∧ B.card = g.natDegree ∧
      (∀ a ∈ A, Polynomial.aeval (e a) (f.comp (Polynomial.X - Polynomial.C c)) = 0) ∧
      (∀ a ∈ B, Polynomial.aeval (e a) (g.comp (Polynomial.X - Polynomial.C c)) = 0) ∧
      ∀ a b : ℤ, aux_decl_911 (f.comp (Polynomial.X - Polynomial.C c)) (a + c * b) b = aux_decl_911 f a b ∧
        aux_decl_911 (g.comp (Polynomial.X - Polynomial.C c)) (a + c * b) b = aux_decl_911 g a b

def auxDef_11724 : Prop :=
  numberFieldMvpolyFinrankDef_38 auxDef_13274 → numberFieldFinsetCardDef_3 → numberFieldSumDef_11 → numberFieldPolyLogDef_2 →
    numberFieldMvpolyEvalDef_9 → numberFieldDef_66 → numberFieldPolyFinsetDef_5 → mvpolyPolyEvalDef_5

def auxDef_11498 : Prop :=
  ∀ u v : ℤ, u ≠ 0 → v ≠ 0 →
    aux_sym_9553 (u * v).natAbs * Int.gcd u v ≤ (u * v).natAbs ∧
      aux_sym_9553 (u * v).natAbs ≤ aux_sym_9553 u.natAbs * aux_sym_9553 v.natAbs ∧
      aux_sym_9553 (u ^ 2).natAbs = aux_sym_9553 u.natAbs ∧ aux_sym_9553 u.natAbs ≤ u.natAbs

def polyAevalDef_24 : Prop :=
  ∀ f : Polynomial ℤ, f.Monic → f.natDegree = 3 → ∃ C : ℝ, ∀ x y : ℚ,
    y ^ 2 = Polynomial.aeval x f → ∃ b w : ℤ, (x.den : ℤ) = b ^ 2 ∧
      aux_decl_911 f x.num x.den = w ^ 2 ∧ |((b * w : ℤ) : ℝ)| ≤ C * (auxDef_11740 x : ℝ) ^ 2

def auxDef_6205 : Prop :=
  mvpolyPolyEvalDef_5 → auxDef_11498 → polyAevalDef_24 → mvpolyPolyAevalDef_3

def polyLogDef_2 : Prop :=
  ∀ f : Polynomial ℤ, f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable →
    ∀ P : (weierstrassPolyCoeffDef f).toAffine.Point, ∃ C : ℝ, ∀ n : ℕ,
      log (auxDef_11740 (aux_sym_6969 (n • P)) : ℝ) ≤ C * ((n : ℝ) ^ 2 + 1)

def auxDef_9165 : Prop :=
  mvpolyPolyAevalDef_3 → polyLogDef_2 → mvpolyPolyLogDef

def auxDef_5378 : Prop :=
  mvpolyPolyEvalDef_5 → auxDef_11498 → polyAevalDef_24 → mvpolyPolyFinsetDef_22

def auxDef_3246 : Prop := mvpolyPolyEvalDef_5 → auxDef_11498 → mvpolyEvalDef_14

def polyDef_40 : Prop :=
  ∀ (φ : Polynomial ℤ) (d : ℕ), 2 ≤ d → φ.natDegree = d → ∀ α : ℤ, polyComplexAevalDef_6 φ α →
    ∀ i : ℕ, 1 ≤ i →
      ((polyDef_70 φ i - Polynomial.C α).map (Int.castRingHom ℚ)).Separable ∧
        (polyDef_70 φ i - Polynomial.C α).natDegree = d ^ i

def polyLogEvalDef_2 : Prop :=
  ∀ (φ : Polynomial ℤ) (d : ℕ), 2 ≤ d → φ.natDegree = d → ∀ x₀ : ℤ, ∃ C : ℝ, ∀ n : ℕ,
    log (max |(((polyDef_70 φ n).eval x₀ : ℤ) : ℝ)| 1) ≤ C * (d : ℝ) ^ n

def auxDef_7924 : Prop :=
  mvpolyPolyEvalDef_5 → auxDef_11498 → polyDef_40 → polyLogEvalDef_2 → mvpolyPolyLogDef_2

def auxDef_6743 : Prop := mvpolyPolyEvalDef_5 → auxDef_11498 → mvpolyPolyEvalDef_6

end WeierstrassNumberFieldNs

end AuxNs3019
