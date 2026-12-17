module
public import Proofs.Matrix.MatrixFinsetCard6

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

def numberFieldDef_201 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r k : ℕ) (a : Fin r → K) (β : Fin r → Fin k → Kˣ),
    auxDef_8822 {n | sumDef_82 a β n = 0}

def auxDef_11425 : Prop := auxDef_4506 → numberFieldDef_201

def primeDef_182 (B : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (s L D H : ℕ) (q : Fin s → ℕ) (C : Fin L → Fin s → ℤ) (C' : Fin L → Fin D → ℤ)
    (b : Fin L → ℤ), (∀ i, (q i).Prime) → (∀ i, q i ≤ H) → (∀ r i, |C r i| ≤ H) →
    (∀ r d, |C' r d| ≤ H) → (∀ r, |b r| ≤ H) → ∀ (n : Fin s → ℕ) (z : Fin D → ℤ),
      sumDef_177 q C C' b n z → ∃ (n' : Fin s → ℕ) (z' : Fin D → ℤ),
        sumDef_177 q C C' b n' z' ∧ (∀ i, n' i ≤ B s L D H) ∧ ∀ d, |z' d| ≤ B s L D H

def auxDef_8198 : Prop := ∃ B : ℕ → ℕ → ℕ → ℕ → ℕ, primeDef_182 B

def auxDef_13097 : Prop := auxDef_1965 → auxDef_8198

def auxDef_3887 (A : ℕ → ℕ) : Prop := auxDef_11225 A → primeDef_182 (auxDef_6646 A)

def primeDef_25 : Prop :=
  ∀ s L D : ℕ, ComputablePred fun x : (Fin s → ℕ) × (Fin L → Fin s → ℤ) × (Fin L → Fin D → ℤ) ×
      (Fin L → ℤ) =>
    (∀ i, (x.1 i).Prime) ∧ ∃ (n : Fin s → ℕ) (z : Fin D → ℤ),
      sumDef_177 x.1 x.2.1 x.2.2.1 x.2.2.2 n z

def auxDef_6342 : Prop := computableDef_158 → primeDef_25

def numberFieldMvpolyMatrixDef_17 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N k m : ℕ) (B : Fin (k + 1) → Matrix (Fin N) (Fin N) K)
    (A : Fin k → (Matrix (Fin N) (Fin N) K)ˣ) (G : Fin m → MvPolynomial (Fin N × Fin N) K),
    (∀ i, matrixDef_80 (A i : Matrix (Fin N) (Fin N) K)) →
      auxDef_8822 {n | ∀ l, MvPolynomial.eval (fun x => matrixListProdDef B A n x.1 x.2) (G l) = 0}

def auxDef_12921 : Prop := auxDef_4506 → numberFieldMvpolyMatrixDef_17

def numberFieldDef_22 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (B : ℝ), {x : Fin m → K | aux_sym_9179 x ≤ B}.Finite

def numberFieldPlaceFinsetDef_12 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (γ : ι → Kˣ),
    ∃ T : Finset (FinitePlace K), ∀ e : ι → ℤ, placeFinsetDef_5 T ((∏ i, γ i ^ e i : Kˣ) : K)

def numberFieldPlaceFinsetDef_5 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (T : Finset (FinitePlace K)) (r : ℕ) (a : Fin r → K)
    (I : Finset (Fin r)) (j₀ : Fin r), j₀ ∈ I →
      {x : Fin r → K | x j₀ = 1 ∧ (∀ j, j ∉ I → x j = 1) ∧ (∀ j ∈ I, placeFinsetDef_5 T (x j)) ∧
        finsetCardSumDef_4 (fun j => a j * x j) I}.Finite

def auxDef_8895 : Prop := auxDef_4506 → numberFieldDef_22 → numberFieldPlaceFinsetDef_5

def numberFieldFinsetDef_8 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r k : ℕ) (a : Fin r → K) (β : Fin r → Fin k → Kˣ)
    (I : Finset (Fin r)) (j₀ : Fin r), j₀ ∈ I →
      {ρ : Fin r → K | ∃ n : Fin k → ℤ,
        finsetCardSumDef_4 (fun j => a j * (auxDef_10911 (β j) n : K)) I ∧
          ρ = finsetDef_98 β I j₀ n}.Finite

def auxDef_11539 : Prop := numberFieldPlaceFinsetDef_12 → numberFieldPlaceFinsetDef_5 → numberFieldFinsetDef_8

def finsetSumDef_83 : Prop :=
  ∀ (R : Type) [AddCommGroup R] (ι : Type) [Fintype ι] [DecidableEq ι] (y : ι → R),
    ∑ i, y i = 0 → ∃ P : Finset (Finset ι), (∀ I ∈ P, finsetCardSumDef_4 y I) ∧
      (∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J) ∧ ∀ i, y i ≠ 0 → ∃ I ∈ P, i ∈ I

def iUnionIInterProdDef : Prop :=
  (∀ (G : Type) [CommGroup G] (k m : ℕ) (γ : Fin m → Fin k → G) (c : Fin m → G),
    auxDef_8822 {n : Fin k → ℤ | ∀ l, ∏ i, γ l i ^ n i = c l}) ∧
  (∀ (k : ℕ) (ι : Type) [Finite ι] (E : ι → Set (Fin k → ℤ)),
    (∀ i, auxDef_8822 (E i)) → auxDef_8822 (⋃ i, E i)) ∧
  ∀ (k : ℕ) (ι : Type) [Finite ι] (E : ι → Set (Fin k → ℤ)),
    (∀ i, auxDef_8822 (E i)) → auxDef_8822 (⋂ i, E i)

def auxDef_11471 : Prop :=
  finsetSumDef_83 → numberFieldFinsetDef_8 → iUnionIInterProdDef → numberFieldDef_201

def sumDef_77 : Prop :=
  ∀ (L D H : ℕ) (C' : Fin L → Fin D → ℤ), (∀ r d, |C' r d| ≤ H) →
    ∃ M : ℤ, M ≠ 0 ∧ |M| ≤ aux_decl_894 L H ∧
      ∀ (v : Fin L → ℤ) (V : ℕ), (∀ r, |v r| ≤ V) →
        (∃ t : Fin D → ℚ, ∀ r, (v r : ℚ) = ∑ d, (C' r d : ℚ) * t d) →
          ∃ y : Fin D → ℤ, (∀ r, ∑ d, C' r d * y d = M * v r) ∧
            ∀ d, |y d| ≤ L * aux_decl_894 L H * V

def sumDef_18 : Prop :=
  ∀ (L D H : ℕ) (C' : Fin L → Fin D → ℤ), (∀ r d, |C' r d| ≤ H) →
    ∃ f : Fin L → Fin L → ℤ, (∀ l r, |f l r| ≤ aux_decl_894 L H) ∧
      ∀ v : Fin L → ℤ, (∀ l, ∑ r, f l r * v r = 0) ↔
        ∃ t : Fin D → ℚ, ∀ r, (v r : ℚ) = ∑ d, (C' r d : ℚ) * t d

def sumDef_196 : Prop :=
  ∀ (L D H : ℕ) (C' : Fin L → Fin D → ℤ), (∀ r d, |C' r d| ≤ H) →
    ∃ (M : ℤ) (f : Fin L → Fin L → ℤ), M ≠ 0 ∧ |M| ≤ aux_decl_894 L H ∧
      (∀ l r, |f l r| ≤ aux_decl_894 L H) ∧
      (∀ w : Fin L → ℤ, (∃ z : Fin D → ℤ, ∀ r, ∑ d, C' r d * z d = w r) ↔
        (∀ l, ∑ r, f l r * w r = 0) ∧ ∃ z : Fin D → ℤ, ∀ r, M ∣ w r - ∑ d, C' r d * z d) ∧
      ∀ (w : Fin L → ℤ) (W : ℕ), (∀ r, |w r| ≤ W) →
        (∃ z : Fin D → ℤ, ∀ r, ∑ d, C' r d * z d = w r) →
          ∃ z : Fin D → ℤ, (∀ r, ∑ d, C' r d * z d = w r) ∧
            ∀ d, |z d| ≤ aux_decl_894 L H +
              L * aux_decl_894 L H * (W + D * (H + 1) * aux_decl_894 L H)

def auxDef_7731 : Prop := sumDef_77 → sumDef_18 → sumDef_196

def auxDef_2558 : Prop :=
  ∀ (q M : ℤ) (F : ℕ), M ≠ 0 → |M| ≤ F → ∀ n t : ℕ, F ≤ n →
    M ∣ q ^ (n + t * F.factorial) - q ^ n

def primeFinsetCardDef (A : ℕ → ℕ) : Prop :=
  ∀ (s G P : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι ≤ s + 1 →
    ∀ (c : ι → ℤ) (p e : ι → ℕ) (I : Finset ι), (∀ i, |c i| ≤ G) →
      (∀ i, p i = 1 ∨ (p i).Prime) → (∀ i, p i ≤ P) →
      finsetCardSumDef_4 (fun i => c i * (p i : ℤ) ^ e i) I →
        ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
          (p i ≠ p j → e i < auxDef_2431 A s G P) ∧ (p i = p j → e i < e j + auxDef_2431 A s G P)

def auxDef_2333 (A : ℕ → ℕ) : Prop := auxDef_11225 A → primeFinsetCardDef A

def finsetCardDef_37 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p e : ι → ℕ) (𝓑 : Finset (Finset ι)) (B m₀ P : ℕ),
    0 < P →
    (∀ I ∈ 𝓑, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
      (p i ≠ p j → e i < B) ∧ (p i = p j → e i < e j + B)) →
    ∃ e' : ι → ℕ, (∀ i, e' i ≤ e i ∧ P ∣ e i - e' i ∧ (e' i < e i → m₀ ≤ e' i ∧ p i ≠ 1)) ∧
      (∀ i, p i ≠ 1 → e' i ≤ m₀ + P + Fintype.card ι * B) ∧
      ∀ I ∈ 𝓑, ∃ δ : ℕ, ∀ i ∈ I, e i = e' i + δ ∧ (0 < δ → ∀ j ∈ I, p j = p i)

def primeDef_165 (A : ℕ → ℕ) : Prop :=
  ∀ (s L D H : ℕ) (q : Fin s → ℕ) (C : Fin L → Fin s → ℤ) (C' : Fin L → Fin D → ℤ)
    (b : Fin L → ℤ), (∀ i, (q i).Prime) → (∀ i, q i ≤ H) → (∀ r i, |C r i| ≤ H) →
    (∀ r d, |C' r d| ≤ H) → (∀ r, |b r| ≤ H) → ∀ (n : Fin s → ℕ) (z : Fin D → ℤ),
      sumDef_177 q C C' b n z → ∃ (n' : Fin s → ℕ) (z' : Fin D → ℤ),
        sumDef_177 q C C' b n' z' ∧ ∀ i, n' i ≤ aux_decl_993 A s L H

def auxDef_2667 (A : ℕ → ℕ) : Prop :=
  sumDef_196 → auxDef_2558 → finsetSumDef_83 → primeFinsetCardDef A → finsetCardDef_37 →
    primeDef_165 A

def auxDef_4447 (A : ℕ → ℕ) : Prop :=
  primeDef_165 A → sumDef_196 → primeDef_182 (auxDef_6646 A)

def computableDef_92 : Prop :=
  ∀ B : ℕ × ℕ × ℕ × ℕ → ℕ, Computable B →
    primeDef_182 (fun s L D H => B (s, L, D, H)) → primeDef_25

def computableDef_157 : Prop :=
  ∀ A : ℕ → ℕ, Computable A →
    Computable fun x : ℕ × ℕ × ℕ × ℕ => auxDef_6646 A x.1 x.2.1 x.2.2.1 x.2.2.2

def auxDef_11334 : Prop :=
  ∀ (K : Type) [Field K] (k : ℕ),
    (∀ c : K, auxDef_8814 (fun _ : Fin k → ℤ => c)) ∧
    (∀ (i : Fin k) (μ : Kˣ), auxDef_8814 (fun n : Fin k → ℤ => ((μ ^ n i : Kˣ) : K))) ∧
    (∀ f g : (Fin k → ℤ) → K, auxDef_8814 f → auxDef_8814 g → auxDef_8814 (f + g)) ∧
    ∀ f g : (Fin k → ℤ) → K, auxDef_8814 f → auxDef_8814 g → auxDef_8814 (f * g)

def mvpolyMatrixEvalDef_2 : Prop :=
  ∀ (K : Type) [Field K] (N k : ℕ) (B : Fin (k + 1) → Matrix (Fin N) (Fin N) K)
    (A : Fin k → (Matrix (Fin N) (Fin N) K)ˣ),
    (∀ i, matrixDef_80 (A i : Matrix (Fin N) (Fin N) K)) →
      ∀ G : MvPolynomial (Fin N × Fin N) K,
        auxDef_8814 fun n => MvPolynomial.eval (fun x => matrixListProdDef B A n x.1 x.2) G

def auxDef_4059 : Prop := auxDef_11334 → mvpolyMatrixEvalDef_2


def numberFieldPlaceFinrankDef_97 (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), Module.finrank ℚ K = d →
    ∀ (T : Finset (FinitePlace K)) (r k : ℕ) (a : Fin r → K) (β : Fin r → Fin k → Kˣ),
    (∀ j i, placeFinsetDef_5 T (β j i : K)) → ∀ n, sumDef_82 a β n = 0 →
      ∃ P : Finset (Finset (Fin r)),
        (∀ I ∈ P, finsetCardSumDef_4 (fun j => a j * (auxDef_10911 (β j) n : K)) I) ∧
        (∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J) ∧ (∀ j, a j ≠ 0 → ∃ I ∈ P, j ∈ I) ∧
        ∀ I ∈ P, ∀ j₀ ∈ I, ∀ j ∈ I,
          aux_sym_9179 ![((auxDef_10911 (β j) n / auxDef_10911 (β j₀) n : Kˣ) : K)] ≤
            A (I.card - 1) d * (1 + ∑ j' ∈ I, aux_sym_9179 ![a j' / a j₀] +
              Real.log |(discr K : ℝ)| + Real.log (placeIdealFinsetDef T))

def auxDef_9650 (A : ℕ → ℕ → ℕ) : Prop := auxDef_8405 A → numberFieldPlaceFinrankDef_97 A

def numberFieldPlaceFinrankDef_57 (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), Module.finrank ℚ K = d →
    ∀ (T : Finset (FinitePlace K)) (r : ℕ) (a x : Fin r → K) (I : Finset (Fin r)) (j₀ : Fin r),
    j₀ ∈ I → x j₀ = 1 → (∀ j ∈ I, placeFinsetDef_5 T (x j)) →
    finsetCardSumDef_4 (fun j => a j * x j) I → ∀ j ∈ I,
      aux_sym_9179 ![x j] ≤ A (I.card - 1) d * (1 + ∑ j' ∈ I, aux_sym_9179 ![a j' / a j₀] +
        Real.log |(discr K : ℝ)| + Real.log (placeIdealFinsetDef T))

def auxDef_4950 (A : ℕ → ℕ → ℕ) : Prop := auxDef_8405 A → numberFieldPlaceFinrankDef_57 A

def auxDef_3715 (A : ℕ → ℕ → ℕ) : Prop :=
  finsetSumDef_83 → numberFieldPlaceFinrankDef_57 A → numberFieldPlaceFinrankDef_97 A

end aux_sym_5167.AuxNs191.AuxNs380
