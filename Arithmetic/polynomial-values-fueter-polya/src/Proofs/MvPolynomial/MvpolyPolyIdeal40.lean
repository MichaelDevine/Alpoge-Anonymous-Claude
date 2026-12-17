module
public import Proofs.MvPolynomial.MvpolyPolyIdeal42
public import Proofs.IntermediateField.IntermediateFieldNumberFieldKaehler6

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxNs6598
open MvPolynomial aux_sym_5167.V.aux_sym_7037 AuxNs3019.aux_sym_2892

def mvpolyFinsetCardDef_14 (K : ℕ → ℕ) : Prop := ∀ n D : ℕ, D ≤ n → ∀ X ≥ (1 : ℝ), ∀ (q : MvPolynomial (Fin 2) ℤ) (h : ℤ)
  (T : Finset (Fin 2 → ℤ)), q.IsHomogeneous D → h ≠ 0 → (∀ a, |(q.coeff a : ℝ)| ≤ X) →
    (¬ ∃ c a b : ℚ, map (Int.castRingHom ℚ) q = C c * (C a * MvPolynomial.X 0 + C b * MvPolynomial.X 1) ^ D) →
    (∀ z ∈ T, (∀ i, |(z i : ℝ)| ≤ X) ∧ eval z q = h) → (T.card : ℝ) ≤ K n * X ^ (1 / (n + 1) : ℝ)

def finsetCardDef_48 (K : ℕ → ℕ) : Prop := ∀ n : ℕ, ∀ X ≥ (1 : ℝ), ∀ (a b : ℤ) (T : Finset (ℚ × ℚ)),
  4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → |(a : ℝ)| ≤ X → |(b : ℝ)| ≤ X →
    (∀ z ∈ T, |(z.1.num : ℝ)| ≤ X ∧ (z.1.den : ℝ) ≤ X ∧ z.2 ^ 2 = z.1 ^ 3 + a * z.1 + b) →
      (T.card : ℝ) ≤ K n * X ^ (1 / (n + 1) : ℝ)

def polyDef_204 (U : ℕ → ℕ) : Prop := ∀ (n : ℕ) (K : Type) [Field K] [Algebra ℚ K] (P : Polynomial (Polynomial ℚ))
  (t y : K), AuxNs3019.AuxNs6255.AuxNs699 ℚ K → 2 ≤ AuxNs3019.AuxNs6255.aux_sym_2928 ℚ K → AuxNs3019.AuxNs6255.AuxNs6188 P t y →
    AuxNs3019.AuxNs6255.auxDef_682 P n → P.IsPrimitive → {p : ℚ × ℚ | P.evalEval p.1 p.2 = 0}.encard ≤ U n

section auxDef_9499
variable {m : ℕ}

def finsetCardDef_59 (N : ℕ) (S : Finset (Fin m → ℤ)) : Prop := S.card ≤ N

def mvpolyFinsetCardDef_11 (N g : ℕ) (X : ℝ) (S : Finset (Fin m → ℤ)) : Prop :=
  ∃ (D : ℕ) (q : MvPolynomial (Fin 2) ℤ) (H : Finset ℤ) (φ : (Fin m → ℤ) → Fin 2 → ℤ), D ≤ N ∧
    q.IsHomogeneous D ∧ (∀ a, |(q.coeff a : ℝ)| ≤ X ^ N) ∧
    (¬ ∃ c a b : ℚ, map (Int.castRingHom ℚ) q = C c * (C a * MvPolynomial.X 0 + C b * MvPolynomial.X 1) ^ D) ∧ 0 ∉ H ∧
    (H.card : ℝ) ≤ N * X ^ (1 / (2 * (g + 1)) : ℝ) ∧
    (∀ x ∈ S, (∀ i, |(φ x i : ℝ)| ≤ X ^ N) ∧ eval (φ x) q ∈ H) ∧ ∀ w, (S.filter fun x => φ x = w).card ≤ N

def finsetCardDef_79 (N : ℕ) (X : ℝ) (S : Finset (Fin m → ℤ)) : Prop :=
  ∃ (a b : ℤ) (φ : (Fin m → ℤ) → ℚ × ℚ), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 ∧ |(a : ℝ)| ≤ X ^ N ∧ |(b : ℝ)| ≤ X ^ N ∧
    (∀ x ∈ S, |((φ x).1.num : ℝ)| ≤ X ^ N ∧ ((φ x).1.den : ℝ) ≤ X ^ N ∧
      (φ x).2 ^ 2 = (φ x).1 ^ 3 + a * (φ x).1 + b) ∧ ∀ w, (S.filter fun x => φ x = w).card ≤ N

def polyFinsetCardDef_13 (N : ℕ) (S : Finset (Fin m → ℤ)) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (P : Polynomial (Polynomial ℚ)) (t y : K) (φ : (Fin m → ℤ) → ℚ × ℚ),
    AuxNs3019.AuxNs6255.AuxNs699 ℚ K ∧ 2 ≤ AuxNs3019.AuxNs6255.aux_sym_2928 ℚ K ∧ AuxNs3019.AuxNs6255.AuxNs6188 P t y ∧
    AuxNs3019.AuxNs6255.auxDef_682 P N ∧ P.IsPrimitive ∧ (∀ x ∈ S, P.evalEval (φ x).1 (φ x).2 = 0) ∧
    ∀ w, (S.filter fun x => φ x = w).card ≤ N

end auxDef_9499

def mvpolyIdealFinsetDef_11 (M : ℕ → ℕ) : Prop := ∀ n m : ℕ, m ≤ n → ∀ X ≥ (1 : ℝ), ∀ (I : Set (MvPolynomial (Fin m) ℚ))
  (T : Finset (Fin m → ℤ)), (∀ F ∈ I, F.totalDegree ≤ n) →
    ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 →
    (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ X) ∧ (∀ F ∈ I, aeval (fun i => (x i : ℚ)) F = 0) ∧
      ¬ AuxNs66.mvpolyPolyAevalDef_8 I x) →
    ∃ P : Fin (M n) → Finset (Fin m → ℤ), T ⊆ Finset.univ.biUnion P ∧ ∀ j,
      finsetCardDef_59 (M n) (P j) ∨ mvpolyFinsetCardDef_11 (M n) n X (P j) ∨ finsetCardDef_79 (M n) X (P j) ∨ polyFinsetCardDef_13 (M n) (P j)

def auxDef_11053 (M K₀ K₁ U : ℕ → ℕ) (n : ℕ) : ℕ :=
  M n * (M n + M n * (M n * K₀ (2 * (n + 1) * M n)) + M n * K₁ ((n + 1) * M n) + M n * U (M n))

def AuxNs6541 : Prop := ∀ (K₀ : ℕ → ℕ) (m N g : ℕ) (X : ℝ) (S : Finset (Fin m → ℤ)), mvpolyFinsetCardDef_14 K₀ →
  1 ≤ X → mvpolyFinsetCardDef_11 N g X S → (S.card : ℝ) ≤ N * (N * K₀ (2 * (g + 1) * N)) * X ^ (1 / (g + 1) : ℝ)

def AuxNs4358 : Prop := ∀ (K₁ : ℕ → ℕ) (m N g : ℕ) (X : ℝ) (S : Finset (Fin m → ℤ)), finsetCardDef_48 K₁ →
  1 ≤ X → finsetCardDef_79 N X S → (S.card : ℝ) ≤ N * K₁ ((g + 1) * N) * X ^ (1 / (g + 1) : ℝ)

def AuxNs2975 : Prop := ∀ (U : ℕ → ℕ) (m N : ℕ) (S : Finset (Fin m → ℤ)), polyDef_204 U →
  polyFinsetCardDef_13 N S → S.card ≤ N * U N

def auxDef_5995 : Prop := ∀ M K₀ K₁ U : ℕ → ℕ, mvpolyIdealFinsetDef_11 M → mvpolyFinsetCardDef_14 K₀ →
  finsetCardDef_48 K₁ → polyDef_204 U → AuxNs66.AuxNs5628 (auxDef_11053 M K₀ K₁ U)

def auxDef_7311 : Prop := ∀ G G', Lift G G' → auxDef_1089 G → mvpolyFinsetCardDef_14 G'

def auxDef_5551 : Prop := ∀ G G', Lift G G' → auxDef_1089 G → finsetCardDef_48 G'

end aux_sym_5167.AuxNs6785.AuxNs6598
