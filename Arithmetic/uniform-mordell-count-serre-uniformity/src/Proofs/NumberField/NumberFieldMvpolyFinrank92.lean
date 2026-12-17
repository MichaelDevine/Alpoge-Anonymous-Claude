module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly105

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs4487

open NumberField IsDedekindDomain Module Real aux_sym_4157
open AuxNs3019.AuxNs1254 AuxNs3019.AuxNs2440

def auxDef_2321 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a b c z : K), a ≠ b → a ≠ c → b ≠ c → z ≠ c →
    ht z ≤ ht (aux_sym_243 a b c z) + 4 * (1 + ht a + ht b + ht c)

def numberFieldAlgHomDef_17 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K) (a b c : K),
    a ≠ b → a ≠ c → b ≠ c → Set.InjOn (aux_sym_243 a b c) {c}ᶜ ∧
      (∀ a' b' c' z, a' ≠ c → b' ≠ c → c' ≠ c → z ≠ c →
        aux_sym_243 (aux_sym_243 a b c a') (aux_sym_243 a b c b') (aux_sym_243 a b c c') (aux_sym_243 a b c z) =
          aux_sym_243 a' b' c' z) ∧
      (a ∈ S → b ∈ S → c ∈ S → algHomDef_186 σ S → algHomDef_186 σ (aux_sym_243 a b c '' (S \ {c}))) ∧
      ∀ B, algHomDef_250 σ S B → algHomDef_250 σ (aux_sym_243 a b c '' (S \ {c})) B

def numberFieldDef_134 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x : K), house x ≤ Height.mulHeight₁ x ∧
    ∃ D : ℕ, 0 < D ∧ IsIntegral ℤ ((D : K) * x) ∧ (D : ℝ) ≤ Height.mulHeight₁ x

def numberFieldMvpolyLogDef_4 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (P : MvPolynomial (Fin 2) ℤ) (a : ℕ) (L : ℝ) (z w : K),
    1 ≤ L → (∀ i, P.degreeOf i ≤ a) → (∀ μ, |(P.coeff μ : ℝ)| ≤ L) →
      ht (MvPolynomial.aeval ![z, w] P) ≤ a * (ht z + ht w) + log (((a : ℝ) + 1) ^ 2 * L)

def numberFieldMvpolyFinrankDef_54 : Prop :=
  ∀ a M : ℕ, 4 * M ≤ (a + 1) ^ 2 → ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K)
    (e : Fin M → K) (J : ℝ), finrank ℚ K = 2 → 0 ≤ J → (∀ i, ht (e i) ≤ J) →
      ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ (∀ i, P.degreeOf i ≤ a) ∧
        (∀ i, MvPolynomial.aeval ![e i, σ (e i)] P = 0) ∧
        ∀ z : K, ht (MvPolynomial.aeval ![z, σ z] P) ≤ 12 * a * (ht z + J) + (4 * a + 1)

def auxDef_14155 : Prop := numberFieldDef_134 → numberFieldMvpolyLogDef_4 → numberFieldMvpolyFinrankDef_54

def numberFieldFinrankLogDef_58 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x : K), finrank ℚ K = 2 → (∀ q : ℚ, x ≠ q) →
    log |(discr K : ℝ)| ≤ 8 * ht x + 2

def auxDef_10080 : Prop := numberFieldDef_134 → numberFieldFinrankLogDef_58

def auxDef_7811 (j : ℕ) : ℕ := 30 * 9 ^ (7 * j)

def numberFieldFinrankDef_92 : Prop :=
  ∀ (j : ℕ) (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 →
    {z : K | ht z ≤ j}.encard ≤ auxDef_7811 j

def auxDef_6243 : Prop := numberFieldDef_134 → numberFieldFinrankDef_92

def numberFieldMvpolyFinrankDef_113 (N k d t n C : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = d → ∀ e : Fin N → L, auxDef_10889 e →
    ∃ G : MvPolynomial (Fin k) L, G ≠ 0 ∧ G.totalDegree ≤ n ∧ ∀ x : Fin k → L,
      (∀ i a, x i ≠ e a) → MvPolynomial.eval x G ≠ 0 →
        ∑ i, finrankDef_6 (auxDef_5872 e (x i)) ≤ finrankIdealLogDef e x +
          1 / ((t : ℝ) + 1) * finrankDef_6 (aux_sym_7399 e x) + (log |(discr L : ℝ)| / d + C)

def auxDef_6081 : Prop :=
  numberFieldMvpolyFinrankDef_82 auxDef_11253 → ∀ N k d t : ℕ, ∃ n C : ℕ, numberFieldMvpolyFinrankDef_113 N k d t n C

def numberFieldSumDef_18 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (e e' : Fin N → L) (x : Fin k → L),
    auxDef_10889 e → auxDef_10889 e' → (∀ i a, x i ≠ e a) →
      finrankIdealLogDef e x ≤ finrankIdealLogDef_10 e + finrankIdealLogDef_10 e' +
          ∑ i, (finrankDef_6 (auxDef_5872 e (x i)) - aux_sym_5624 e e' (x i)) ∧
        finrankDef_6 (aux_sym_7399 e x) ≤ aux_sym_7000 e + ∑ i, ht (x i)

def numberFieldDef_112 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N : ℕ) (e : Fin N → L), auxDef_10889 e →
    finrankIdealLogDef_10 e ≤ (4 * N + 2) * aux_sym_7000 e + 2 * N ^ 2

def numberFieldFinrankLogDef_108 (M d t R C : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (e e' : Fin M → K) (T : Set K), finrank ℚ K = d →
    auxDef_10889 e → auxDef_10889 e' → R < T.encard → ∃ x ∈ T, (∀ a, x ≠ e a) ∧
      aux_sym_5624 e e' x ≤ 1 / ((t : ℝ) + 1) *
        (ht x + aux_sym_7000 e + aux_sym_7000 e' + log |(discr K : ℝ)|) + C

def auxDef_11290 : Prop :=
  numberFieldSumDef_18 → numberFieldDef_112 → ∀ M d t n C : ℕ,
    numberFieldMvpolyFinrankDef_113 M ((4 * M + 3) * (t + 1)) d t n C →
      numberFieldFinrankLogDef_108 M d t (n + M) (4 * M ^ 2 + C)

def numberFieldMvpolyFinrankDef_19 (B M n R C : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K) (e : Fin M → K) (J : ℝ),
    finrank ℚ K = 2 → algHomDef_186 σ S → algHomDef_250 σ S B → auxDef_10889 e → (∀ i, e i ∈ S) →
      1 ≤ J → (∀ i, ht (e i) ≤ J) →
        ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ (∀ i, P.degreeOf i ≤ n) ∧
          {z ∈ S | MvPolynomial.aeval ![z, σ z] P ≠ 0 ∧ ¬ ((∀ i, z ≠ e i) ∧
            ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
              ht (aux_sym_243 (e a) (e b) (e c) z) ≤ (ht z + J) / 68 + C)}.encard ≤ R

def auxDef_960 : Prop :=
  numberFieldMvpolyFinrankDef_54 → numberFieldMvpolyAlgHomDef_7 → numberFieldLogDef_2 → numberFieldFinrankLogDef_58 → ∀ B m t R C : ℕ,
    B < m ^ 2 → 10200 ≤ m → 136 * (2 * m ^ 2 + 10) ≤ t + 1 → numberFieldFinrankLogDef_108 (m ^ 2) 2 t R C →
      numberFieldMvpolyFinrankDef_19 B (m ^ 2) (2 * m) R (C + 10)

def numberFieldMvpolyFinrankDef_50 (B n N : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K), finrank ℚ K = 2 →
    algHomDef_186 σ S → algHomDef_250 σ S B → N < S.encard →
      ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧
        (∀ i, P.degreeOf i ≤ n) ∧
        {z ∈ aux_sym_243 a b c '' (S \ {c}) | MvPolynomial.aeval ![z, σ z] P ≠ 0}.encard ≤ N

def auxDef_9669 (M R C : ℕ) : ℕ := R + M ^ 4 + auxDef_7811 (138 * C + 136) + M + 3

def auxDef_13676 : Prop :=
  auxDef_2321 → numberFieldAlgHomDef_17 → numberFieldFinrankDef_92 → ∀ B M n R C : ℕ,
    numberFieldMvpolyFinrankDef_19 B M n R C → numberFieldMvpolyFinrankDef_50 B n (auxDef_9669 M R C)

end AuxNs3019.AuxNs4487
