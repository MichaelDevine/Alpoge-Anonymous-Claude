module
public import Proofs.NumberField.NumberFieldMvpolyFinrank92
public import Proofs.IntermediateField.IntermediateFieldNumberFieldKaehler7

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs4487

open NumberField Module Polynomial
open AuxNs3019.AuxNs6255 AuxNs3019.AuxNs2440

def auxDef_9091 : Prop :=
  ∀ (K : Type) [Field K] (G : K[X][X]),
    (∀ n, auxDef_682 G n ↔ G.natDegree ≤ n ∧ (Bivariate.swap G).natDegree ≤ n) ∧
      Bivariate.swap (Bivariate.swap G) = G ∧
      (Irreducible G → Irreducible (Bivariate.swap G)) ∧
      ∀ x y : K, (Bivariate.swap G).evalEval x y = G.evalEval y x

def mvpolyPolyAevalDef_16 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (P : MvPolynomial (Fin 2) ℤ) (n : ℕ), P ≠ 0 →
    (∀ i, P.degreeOf i ≤ n) → ∃ G : K[X][X], G ≠ 0 ∧ auxDef_682 G n ∧
      ∀ x y : K, G.evalEval x y = MvPolynomial.aeval ![x, y] P

def polyDef_213 : Prop :=
  ∀ (K : Type) [Field K] (Z : Set (K × K)) (n N : ℕ),
    (∀ Q : K[X][X], Irreducible Q → auxDef_682 Q n →
      {p ∈ Z | Q.evalEval p.1 p.2 = 0}.encard ≤ N) →
    ∀ G : K[X][X], G ≠ 0 → auxDef_682 G n →
      {p ∈ Z | G.evalEval p.1 p.2 = 0}.encard ≤ (2 * n * N : ℕ)

def auxDef_9184 : Prop := auxDef_9091 → polyDef_213

def numberFieldFinrankAlgHomDef_8 (B N : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K), finrank ℚ K = 2 →
    algHomDef_186 σ S → algHomDef_250 σ S B → S.encard ≤ N

def auxDef_11505 : Prop :=
  numberFieldAlgHomDef_17 → auxDef_9091 → mvpolyPolyAevalDef_16 → polyDef_213 → ∀ B n N N' : ℕ, numberFieldMvpolyFinrankDef_50 B n N →
    numberFieldPolyFinrankDef_24 n 2 N' → numberFieldFinrankAlgHomDef_8 B (N + 2 * n * (B + N') + 1)

def polyDef_60 (B : ℕ) : Prop :=
  ∀ f : ℚ[X], f.natDegree = 6 → Squarefree f → (polyEvalDef_22 2 f).encard ≤ B

def complexDef_519 (B : ℕ) : Prop :=
  ∀ S : Set ℂ, complexNormDef_10 S → 0 ∈ S → 1 ∈ S → B < {z ∈ S | z.im = 0}.encard →
    {z ∈ S | z.im ≠ 0}.encard ≤ 4

def auxDef_11144 : Prop := ∀ B : ℕ, polyDef_60 B → complexDef_519 B

def complexDef_168 (B : ℕ) : Prop :=
  ∀ S T : Set ℂ, complexNormDef_10 S → T ⊆ S → B < T.encard → Collinear ℝ T →
    ∃ T' ⊆ S, (S \ T').encard ≤ 4 ∧ Collinear ℝ T'

def auxDef_9940 : Prop := ∀ B : ℕ, complexDef_519 B → complexDef_168 (B + 1)

def complexDef_556 (B : ℕ) : Prop :=
  ∀ S T : Set ℂ, complexNormDef_10 S → T ⊆ S → B < T.encard →
    (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T) →
      ∃ T' ⊆ S, (S \ T').encard ≤ 4 ∧ (Collinear ℝ T' ∨ EuclideanGeometry.Cospherical T')

def auxDef_7634 : Prop := ∀ B : ℕ, complexDef_168 B → complexDef_556 (B + 1)

def complexDef_517 : Prop :=
  ∀ (α β a b c d : ℂ) (T : Set ℂ), α ≠ 0 → (a, b, c, d) ≠ (0, 0, 0, 0) →
    (∀ z ∈ T, a * (α * z + β) * starRingEnd ℂ (α * z + β) + b * (α * z + β) +
      c * starRingEnd ℂ (α * z + β) + d = 0) → Collinear ℝ T ∨ EuclideanGeometry.Cospherical T

def numberFieldFinrankAlgHomDef_15 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K), (∀ x, σ (σ x) = x) →
    (∀ x, σ x = x → ∃ q : ℚ, x = q) → (∃ x, σ x ≠ x) → finrank ℚ K = 2

def complexDef_310 (N : ℕ) : Prop :=
  ∀ S : Set ℂ, complexNormDef_10 S → N < S.encard →
    ∃ T ⊆ S, (S \ T).encard ≤ 4 ∧ (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T)

def auxDef_5273 : Prop :=
  complexDef_365 → numberFieldRingHomAlgHomDef_24 → numberFieldFinrankAlgHomDef_15 → complexDef_517 → ∀ B N : ℕ,
    numberFieldFinrankAlgHomDef_8 B N → complexDef_556 B → complexDef_310 (B + N + 1)

def AuxNs6350 (N : ℕ) : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), euclideanDistDef_3 S → N < S.encard →
    ∃ T ⊆ S, (S \ T).encard ≤ 4 ∧ (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T)

def auxDef_13862 : Prop := ∀ N : ℕ, complexDef_310 N → AuxNs6350 N

def AuxNs3486 (N : ℕ) : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), euclideanDistDef_3 S →
    (∀ T ⊆ S, T.encard = 3 → ¬ Collinear ℝ T) →
      (∀ T ⊆ S, T.encard = 4 → ¬ EuclideanGeometry.Cospherical T) → S.encard ≤ N

def auxDef_5556 : Prop :=
  ∀ N : ℕ, AuxNs6350 N → AuxNs3486 (N + 7)

end AuxNs3019.AuxNs4487
