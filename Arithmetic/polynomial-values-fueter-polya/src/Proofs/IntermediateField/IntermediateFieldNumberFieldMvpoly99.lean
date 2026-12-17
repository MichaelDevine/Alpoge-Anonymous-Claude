module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation22
public import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField8

@[expose] public section

noncomputable section

namespace AuxNs3019

open NumberField Height IsDedekindDomain Real Module MvPolynomial aux_sym_4157

def polyEvalDef_22 {F : Type} [Field F] (m : ℕ) (f : Polynomial F) : Set (F × F) :=
  {p | p.2 ^ m = f.eval p.1}

def numberFieldPolyFinrankDef_16 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ d : ℕ, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : Polynomial F, f.natDegree = n → Squarefree f → (polyEvalDef_22 2 f).encard ≤ B

def numberFieldPolyCardDef_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], ∀ n : ℕ, 5 ≤ n → ∃ B : ℕ, ∀ f : Polynomial F, f.natDegree = n →
    Squarefree f → Multiset.card f.roots = n → (polyEvalDef_22 2 f).encard ≤ B

def numberFieldPolyFinrankDef_37 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → (∃ N : ℕ, (N = n ∨ N = n + 1) ∧ m ∣ N ∧ N + 2 * m < m * N) → ∀ d : ℕ, ∃ B : ℕ,
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ f : Polynomial F, f.natDegree = n → Squarefree f → (polyEvalDef_22 m f).encard ≤ B

def auxDef_2047 : Prop :=
  ∃ B : ℕ, ∀ a b : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (∃ k : ℕ, Int.gcd a b ∣ 6 ^ k) →
    {p : ℤ × ℤ | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b}.encard ≤ B

def auxDef_11817 : Prop := auxDef_11775 → numberFieldPolyFinrankDef_16

def auxDef_655 : Prop := auxDef_7018 → numberFieldPolyCardDef_2

def auxDef_5145 : Prop := auxDef_11775 → numberFieldPolyFinrankDef_37

def auxDef_1511 : Prop := auxDef_11775 → auxDef_2047

namespace AuxNs1254

section Defs

variable {L : Type} [Field L] [NumberField L]

def finrankDef_6 {ι : Type} (v : ι → L) : ℝ := logHeight v / finrank ℚ L

def aux_sym_7000 {N : ℕ} (e : Fin N → L) : ℝ := ∑ a, ht (e a)

def auxDef_4239 {N : ℕ} (e : Fin N → L) (x : L) : L := ∏ a, (x - e a)

def auxDef_5872 {N : ℕ} (e : Fin N → L) (x : L) : Fin N → L := fun a => (x - e a)⁻¹

def aux_sym_20 {N : ℕ} (e : Fin N → L) (x : L) : ℝ :=
  finrankDef_6 fun p : Fin N × Fin N => auxDef_5872 e x p.1 - auxDef_5872 e x p.2

def auxDef_10889 {N : ℕ} (e : Fin N → L) : Prop := Function.Injective e ∧ ∀ a, e a ≠ 0

def AuxNs2605 {N : ℕ} (e : Fin N → L) (v : HeightOneSpectrum (𝓞 L)) : Prop :=
  ∀ a, v.valuation L (e a) = 1 ∧ ∀ b, a ≠ b → v.valuation L (e a - e b) = 1

def finrankIdealLogDef_3 {N : ℕ} (e : Fin N → L) (x : L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : AuxNs2605 e v ∧
      (1 < v.valuation L x ∨ ∃ a, v.valuation L (x - e a) < 1)), log (Ideal.absNorm v.asIdeal)) / finrank ℚ L

def finrankIdealLogDef_10 {N : ℕ} (e : Fin N → L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : ¬ AuxNs2605 e v), log (Ideal.absNorm v.asIdeal)) / finrank ℚ L

def auxDef_6567 {N : ℕ} (e : Fin N → L) : Set L := {x | (∀ a, x ≠ e a) ∧ IsSquare (auxDef_4239 e x)}

def auxDef_615 (x : L) : Fin 2 → L := ![x, 1]

def auxDef_6571 (S : Set L) : Set (Fin 2 → L) := insert ![1, 0] (auxDef_615 '' S)

def aux_sym_3786 {N : ℕ} (e : Fin N → L) (p q r : Fin 2 → L) : Fin N → L :=
  fun a => aux_sym_5167.AuxNs5392.auxDef_7984 p q r (auxDef_615 (e a))

def auxDef_2027 {N : ℕ} (e : Fin N → L) (S : Set L) : Prop :=
  auxDef_10889 e ∧ S ⊆ auxDef_6567 e ∧ 0 ∈ S ∧ 1 ∈ S ∧
    ∀ p ∈ auxDef_6571 S, ∀ q ∈ auxDef_6571 S, ∀ r ∈ auxDef_6571 S, aux_sym_5167.AuxNs5392.auxDef_10038 ![p, q, r] →
      aux_sym_7000 e ≤ aux_sym_7000 (aux_sym_3786 e p q r)

def finrankIdealLogDef {N k : ℕ} (e : Fin N → L) (x : Fin k → L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : (∃ a, v.valuation L (e a) ≠ 1) ∨ (∃ i, 1 < v.valuation L (x i)) ∨
      (∃ a b, a ≠ b ∧ v.valuation L (e a - e b) < 1) ∨ ∃ i a, v.valuation L (x i - e a) < 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ L

end Defs

def aux_sym_7399 {K : Type} [Field K] {N k : ℕ} (e : Fin N → K) (x : Fin k → K) : Fin (N + k + 1) → K :=
  Fin.cons (α := fun _ => K) 1 (Fin.append e x)

def mvpolyAevalDef_105 {K : Type} [Field K] [CharZero K] {N : ℕ} (P : Ideal (MvPolynomial (Fin N) ℚ)) (e : Fin N → K) : Prop :=
  ∀ p ∈ P, aeval e p = 0

def mvpolyIdealDef_20 {N : ℕ} (P : Ideal (MvPolynomial (Fin N) ℚ)) : Prop :=
  P.IsPrime ∧ (∀ a, X a ∉ P) ∧ ∀ a b, a ≠ b → X a - X b ∉ P

def aux_sym_636 {K : Type} [Field K] [CharZero K] {N k : ℕ} (G : MvPolynomial (Fin k) (MvPolynomial (Fin N) ℚ))
    (e : Fin N → K) (x : Fin k → K) : K :=
  eval₂ (aeval e : MvPolynomial (Fin N) ℚ →ₐ[ℚ] K).toRingHom x G

def auxDef_11253 (d : ℕ) (C t : ℝ) : ℝ := t / d + C

def auxDef_13274 (_d : ℕ) (C t : ℝ) : ℝ := C * (1 + t)

def numberFieldFinrankDef_42 : Prop :=
  ∀ N D : ℕ, 6 ≤ N → Even N → ∃ B : ℕ, ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = D →
    ∀ (e : Fin N → L) (S : Set L), auxDef_2027 e S → S.Finite → S.encard ≤ B

def numberFieldDef_209 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], ∀ N : ℕ, 6 ≤ N → Even N → ∃ B : ℕ,
    ∀ (e : Fin N → L) (S : Set L), auxDef_2027 e S → S.Finite → S.encard ≤ B

def Frame : Prop := numberFieldFinrankDef_42 → numberFieldPolyFinrankDef_16

def auxDef_1557 : Prop := numberFieldDef_209 → numberFieldPolyCardDef_2

def numberFieldIdealLogDef_6 {L : Type} [Field L] [NumberField L] {N : ℕ} (e : Fin N → L) (x : L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : AuxNs2605 e v ∧ 1 < v.valuation L x), log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ L

def sumDef_48 {L : Type} [Field L] [NumberField L] {N : ℕ} (e : Fin N → L) (x : L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : AuxNs2605 e v ∧ ∃ a, v.valuation L (x - e a) < 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ L

def auxDef_8817 : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : L), auxDef_10889 e → (∀ a, x ≠ e a) →
    aux_sym_20 e x - log 2 ≤ finrankDef_6 (auxDef_5872 e x) - numberFieldIdealLogDef_6 e x

def numberFieldDef_90 : Prop :=
  ∀ N : ℕ, 6 ≤ N → Even N → ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : L),
    auxDef_10889 e → (∀ a, x ≠ e a) → IsSquare (auxDef_4239 e x) → sumDef_48 e x ≤ 3 / 4 * aux_sym_20 e x

def aux_sym_141 : Prop :=
  ∀ N : ℕ, 6 ≤ N → Even N → ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : L),
    auxDef_10889 e → (∀ a, x ≠ e a) → IsSquare (auxDef_4239 e x) →
      aux_sym_20 e x / 4 - log 2 ≤ finrankDef_6 (auxDef_5872 e x) - finrankIdealLogDef_3 e x

def auxDef_789 : Prop := auxDef_8817 → numberFieldDef_90 → aux_sym_141

def numberFieldDef_205 : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L),
    auxDef_10889 e → finrankIdealLogDef_10 e ≤ C * (aux_sym_7000 e + 1)

def auxDef_3102 : Prop :=
  ∀ N : ℕ, 3 ≤ N → ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : L),
    auxDef_10889 e → (∀ a, x ≠ e a) → ht x ≤ aux_sym_20 e x + C * (aux_sym_7000 e + 1)

def numberFieldDef_122 : Prop :=
  ∀ N : ℕ, 3 ≤ N → ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (η : ℝ) (p q r : L),
    auxDef_10889 e → p ≠ q → q ≠ r → p ≠ r → (∀ a, p ≠ e a ∧ q ≠ e a ∧ r ≠ e a) →
    aux_sym_20 e p ≤ η * (aux_sym_7000 e + 1) → aux_sym_20 e q ≤ η * (aux_sym_7000 e + 1) →
    aux_sym_20 e r ≤ η * (aux_sym_7000 e + 1) →
      aux_sym_7000 (aux_sym_3786 e (auxDef_615 p) (auxDef_615 q) (auxDef_615 r)) ≤ C * η * (aux_sym_7000 e + 1) + C

def AuxNs96 : Prop :=
  ∀ N D : ℕ, 6 ≤ N → Even N → ∃ c > (0 : ℝ), ∀ T : ℝ, ∃ B : ℕ,
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = D → ∀ (e : Fin N → L) (S : Set L), auxDef_2027 e S →
      {x ∈ S | ¬ (c * (ht x + aux_sym_7000 e + 1) ≤ aux_sym_20 e x ∧ T ≤ ht x + aux_sym_7000 e + 1)}.encard ≤ B

def auxDef_13391 : Prop := auxDef_3102 → numberFieldDef_122 → aux_sym_5167.AuxNs5392.numberFieldDef_3 → AuxNs96

def intermediateFieldNumberFieldFinrankDef_47 : Prop :=
  ∀ N D : ℕ, ∃ C : ℝ, ∀ R : ℕ, ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = D →
    ∀ (e : Fin N → L) (z y : ℕ → L), Monotone (fun j => ht (z j)) → (∀ j, y j ^ 2 = auxDef_4239 e (z j)) →
      ∃ i, i + R ≤ (Nat.log 2 D + 1) * R ∧ ∃ K : IntermediateField ℚ L, (∀ a, e a ∈ K) ∧
        (∀ j, i ≤ j → j < i + R → z j ∈ K ∧ y j ∈ K) ∧
          log |(discr K : ℝ)| ≤ C * (aux_sym_7000 e + 1 + ht (z i))

def numberFieldMvpolyFinrankDef_82 (err : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (N k d : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)), mvpolyIdealDef_20 P → ∀ ε > (0 : ℝ),
    ∃ (G : MvPolynomial (Fin k) (MvPolynomial (Fin N) ℚ)) (C : ℝ), (∃ μ, G.coeff μ ∉ P) ∧
      ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = d → ∀ (e : Fin N → L) (x : Fin k → L),
        mvpolyAevalDef_105 P e → auxDef_10889 e → (∀ i a, x i ≠ e a) → aux_sym_636 G e x ≠ 0 →
          ∑ i, finrankDef_6 (auxDef_5872 e (x i)) ≤
            finrankIdealLogDef e x + ε * finrankDef_6 (aux_sym_7399 e x) + err d C (log |(discr L : ℝ)|)

def auxDef_3248 {N k : ℕ} (a : Fin N) : Fin (N + k + 1) := (Fin.castAdd k a).succ

def auxDef_3548 {N k : ℕ} (i : Fin k) : Fin (N + k + 1) := (Fin.natAdd N i).succ

def auxDef_618 (N k : ℕ) : MvPolynomial (Fin (N + k + 1)) ℤ :=
  X 0 * (∏ a : Fin N, X (auxDef_3248 (k := k) a)) *
    (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
      (X (auxDef_3248 (k := k) p.1) - X (auxDef_3248 (k := k) p.2))) *
    ∏ q : Fin k × Fin N, (X (auxDef_3548 (N := N) q.1) - X (auxDef_3248 (k := k) q.2))

def mvpolyIdealRingHomDef_7 {N k m : ℕ} (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K)
    (Y : Fin k → Q.K) (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k) : Prop :=
  Q.x ∘ Fin.cast (congrArg (· + 1) hM).symm = aux_sym_7399 E Y ∧
    RingHom.ker (aeval E : MvPolynomial (Fin N) ℚ →ₐ[ℚ] Q.K) = P ∧
    IsTranscendenceBasis ℚ (Fin.append (E ∘ I) Y) ∧
    (∀ a, IsAlgebraic (Algebra.adjoin ℚ (Set.range (E ∘ I))) (E a)) ∧
    (∀ j l : Fin (m + k), Q.aux_sym_1508 (Fin.cast hn.symm j) (Fin.append (E ∘ I) Y l) = if j = l then 1 else 0) ∧
    ∀ j, Q.g j = rename (Fin.cast (congrArg (· + 1) hM).symm) (auxDef_618 N k)

def mvpolyIdealDef_29 : Prop :=
  ∀ (N k : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)), mvpolyIdealDef_20 P →
    ∃ (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K) (m : ℕ) (I : Fin m → Fin N) (hM : Q.M = N + k)
      (hn : Q.n = m + k), mvpolyIdealRingHomDef_7 P Q E Y I hM hn

def mvpolyIdealDef_12 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K)
    (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k), mvpolyIdealDef_20 P → mvpolyIdealRingHomDef_7 P Q E Y I hM hn →
      ∀ b q, (∀ a, Q.aevalDef_2 b q (E a)) ∧ ∀ i a, Q.aevalDef_2 b q (Y i - E a)

def mvpolyIdealProdDef : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K)
    (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k), mvpolyIdealDef_20 P → mvpolyIdealRingHomDef_7 P Q E Y I hM hn →
      ∀ α : Fin k → Fin N, Q.aux_sym_10671 (Fin.append (E ∘ I) (fun i => Y i - E (α i)) ∘ Fin.cast hn) =
        (∏ j, E (I j))⁻¹ * ∏ i, (Y i - E (α i))⁻¹

def numberFieldDef_150 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (k N : ℕ) (c : L) (w : Fin k → Fin N → L), c ≠ 0 → (∀ i, w i ≠ 0) →
    logHeight (fun α : Fin k → Fin N => c * ∏ i, w i (α i)) = ∑ i, logHeight (w i)

def auxDef_1700 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K)
    (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k), mvpolyIdealDef_20 P → mvpolyIdealRingHomDef_7 P Q E Y I hM hn →
      ∀ (M' : ℕ) (f : Fin M' → Q.K) (U : Q.AuxNs5284 f) (L : Type) [Field L] [NumberField L]
        (φ : U.A →ₐ[ℚ] L) (e : Fin N → L) (x : Fin k → L),
        (∀ i, φ ⟨Q.x (Fin.cast (congrArg (· + 1) hM).symm i), U.aux_sym_6316 _⟩ = aux_sym_7399 e x i) →
        auxDef_10889 e → (∀ i a, x i ≠ e a) → Q.logSumDef_13 (fun i => φ ⟨Q.x i, U.aux_sym_6316 i⟩) ≤ finrankIdealLogDef e x

def numberFieldMvpolyIdealDef_13 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K)
    (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k), mvpolyIdealDef_20 P → mvpolyIdealRingHomDef_7 P Q E Y I hM hn →
      ∀ (M' : ℕ) (f : Fin M' → Q.K) (U : Q.AuxNs5284 f),
        ∃ G : MvPolynomial (Fin k) (MvPolynomial (Fin N) ℚ), (∃ μ, G.coeff μ ∉ P) ∧
          ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : Fin k → L), mvpolyAevalDef_105 P e →
            aux_sym_636 G e x ≠ 0 → ∃ φ : U.A →ₐ[ℚ] L,
              ∀ i, φ ⟨Q.x (Fin.cast (congrArg (· + 1) hM).symm i), U.aux_sym_6316 _⟩ = aux_sym_7399 e x i

def auxDef_1364 : Prop :=
  mvpolyIdealDef_29 → mvpolyIdealDef_12 → mvpolyIdealProdDef → numberFieldDef_150 → auxDef_1700 → numberFieldMvpolyIdealDef_13 →
    (auxDef_11775 → numberFieldMvpolyFinrankDef_82 auxDef_11253) ∧ (auxDef_7018 → numberFieldMvpolyFinrankDef_82 auxDef_13274)

def intermediateFieldNumberFieldDef : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (K : IntermediateField ℚ L),
    (∀ (ι : Type) [Fintype ι] (v : ι → K), finrankDef_6 (fun i => (v i : L)) = finrankDef_6 v) ∧
      ∀ t : K, ht (t : L) = ht t

def auxDef_4951 : Prop := aux_sym_5167.AuxNs5392.AuxNs287 → intermediateFieldNumberFieldDef → intermediateFieldNumberFieldFinrankDef_47

def numberFieldMvpolyFinrankDef_124 : Prop :=
  ∀ (N D : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)), 6 ≤ N → Even N → mvpolyIdealDef_20 P → ∃ B : ℕ,
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = D → ∀ (e : Fin N → L) (S : Set L),
      auxDef_2027 e S → S.Finite → mvpolyAevalDef_105 P e → S.encard ≤ B

def numberFieldMvpolyIdealDef_11 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)), 6 ≤ N → Even N →
    mvpolyIdealDef_20 P → ∃ B : ℕ, ∀ (e : Fin N → L) (S : Set L),
      auxDef_2027 e S → S.Finite → mvpolyAevalDef_105 P e → S.encard ≤ B

def AuxNs5878 : Prop := numberFieldMvpolyFinrankDef_82 auxDef_11253 → aux_sym_141 → numberFieldDef_205 → AuxNs96 → intermediateFieldNumberFieldFinrankDef_47 → intermediateFieldNumberFieldDef → numberFieldMvpolyFinrankDef_124

def auxDef_8526 : Prop := numberFieldMvpolyFinrankDef_82 auxDef_13274 → aux_sym_141 → numberFieldDef_205 → AuxNs96 → numberFieldMvpolyIdealDef_11

def auxDef_3740 : Prop := (numberFieldMvpolyFinrankDef_124 → numberFieldFinrankDef_42) ∧ (numberFieldMvpolyIdealDef_11 → numberFieldDef_209)

def AuxNs1830 : Prop :=
  Frame → auxDef_8817 → numberFieldDef_90 → auxDef_789 → numberFieldDef_205 → auxDef_3102 → numberFieldDef_122 →
    aux_sym_5167.AuxNs5392.numberFieldDef_3 → auxDef_13391 → aux_sym_5167.AuxNs5392.AuxNs287 → auxDef_4951 →
    mvpolyIdealDef_29 → mvpolyIdealDef_12 → mvpolyIdealProdDef → numberFieldDef_150 → auxDef_1700 → numberFieldMvpolyIdealDef_13 →
    auxDef_1364 → intermediateFieldNumberFieldDef → AuxNs5878 → auxDef_3740 → auxDef_11817

def auxDef_1274 : Prop :=
  auxDef_1557 → auxDef_8817 → numberFieldDef_90 → auxDef_789 → numberFieldDef_205 → auxDef_3102 → numberFieldDef_122 →
    aux_sym_5167.AuxNs5392.numberFieldDef_3 → auxDef_13391 →
    mvpolyIdealDef_29 → mvpolyIdealDef_12 → mvpolyIdealProdDef → numberFieldDef_150 → auxDef_1700 → numberFieldMvpolyIdealDef_13 →
    auxDef_1364 → auxDef_8526 → auxDef_3740 → auxDef_655

end AuxNs1254

end AuxNs3019
