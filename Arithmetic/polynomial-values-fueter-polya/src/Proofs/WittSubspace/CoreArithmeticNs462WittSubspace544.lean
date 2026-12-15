module
public import Proofs.WittSubspace.CoreArithmeticNs1128DefsMatrixLinearEq
public import Proofs.AbelianHeights.AbelianHeightsRootsNsLogHeightFinrank
public import Proofs.CoreArithmetic.AbelianHeightsRootsNsFinrankNatDeg
public import Proofs.AbelianHeights.CorollariesDefsAbsPoly
public import Proofs.CoreArithmetic.PolynomialRingsNs1300InjNcardAbs

@[expose] public section

namespace Corollaries.CoreArithmeticNs462
open NumberField Height Real Module Polynomial Arithmetic2.AbelianHeightsRootsNs Corollaries.CoreArithmeticNs1128

def wittSubspaceDef_544 (k : ℕ) : ℕ := 2 * (k + 3) ^ 2 * (k + 4) * (6 * k + 11)

def wittSubspaceDef_848 (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (k e Λ : ℕ) : ℕ :=
  G (wittSubspaceDef_544 k) + B e ((2 * k + 8) * (G (wittSubspaceDef_544 k + e) * (1 + Λ) + e))

def wittSubspaceDef_842 (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (N s e Λ : ℕ) : ℕ :=
  N * (wittSubspaceDef_848 G B (s - 2) e Λ + wittSubspaceDef_848 G B (s - 3) e Λ) + s

def wittSubspaceDef_576 (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : ℕ := wittSubspaceDef_848 G B 3 1 0 + 5

def IsLogHeightFinrankNcardLePred (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d J : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d → {t : F | logHeight₁ t ≤ J}.encard ≤ B d J

def IsWittSubspaceExistsPred144 {L : Type} [Field L] {k : ℕ} (N : ℕ) (ρ : Fin (k + 1) → L) (c : L) (X : Finset L) : Prop :=
  ∀ x ∈ X, prodDef_158 ρ x ≠ 0 ∧ ∃ y : L, y ≠ 0 ∧ y ^ N = c * prodDef_158 ρ x

def IsDiscrFinrankCardExistsPred2 (G : ℕ → ℕ) : Prop :=
  ∀ N k : ℕ, Hyperbolic N (k + 2) → ∀ (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L), IsInjEqPred ρ →
    ∀ (c : L) (X : Finset L), IsWittSubspaceExistsPred144 N ρ c X → G (wittSubspaceDef_544 k) < X.card → ∃ x ∈ X,
      logHeightDef_10 ρ x + finrank ℚ L ≤
        (2 * k + 8) * (G (wittSubspaceDef_544 k + finrank ℚ L) * (1 + log |(discr L : ℝ)|) + finrank ℚ L)

def IsDiscrFinrankCardLePred2 (G : ℕ → ℕ) : Prop :=
  ∀ N k : ℕ, Hyperbolic N (k + 2) → ∀ (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L), IsInjEqPred ρ →
    ∀ (c : L) (X : Finset L), IsWittSubspaceExistsPred144 N ρ c X → G (wittSubspaceDef_544 k) < X.card → primeSpectrumLogHeightSumDef ρ ≤
      3 * (k + 1) * (2 * k + 8) * (G (wittSubspaceDef_544 k + finrank ℚ L) * (1 + log |(discr L : ℝ)|) + finrank ℚ L)

def IsDiscrFinrankCardLePred (S : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N k Λ : ℕ, Hyperbolic N (k + 2) → ∀ (L : Type) [Field L] [NumberField L], log |(discr L : ℝ)| ≤ Λ →
    ∀ ρ : Fin (k + 1) → L, IsInjEqPred ρ → ∀ (c : L) (X : Finset L), IsWittSubspaceExistsPred144 N ρ c X → X.card ≤ S k (finrank ℚ L) Λ

def WittSubspaceNs394 (B : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N s Λ : ℕ, IsAbelianHeightsDvdPred2 N s → ∀ (F : Type) [Field F] [NumberField F], log |(discr F : ℝ)| ≤ Λ →
    ∀ f : F[X], Squarefree f → f.natDegree = s → Multiset.card f.roots = s →
      (absDef_544 N f).encard ≤ B N s (finrank ℚ F) Λ

def IsInjNcardAbsNeZeroPred (B : ℕ) : Prop := ∀ (c : ℚ) (e : Fin 5 → ℚ), c ≠ 0 → Function.Injective e →
  {x : ℚ | IsSquare (c * ∏ i, (x - e i))}.encard ≤ B

def IsInjNcardSumNeZeroPred (B : ℕ) : Prop :=
  (∀ q : ℚ, q ≠ 0 → ∀ S : Set ℚ, 0 ∉ S → (∀ a ∈ S, ∀ b ∈ S, a ≠ b → IsSquare (a * b + q)) → S.encard ≤ (B + 5 : ℕ)) ∧
  (∀ A A' : Set ℚ, 5 ≤ A.encard → (∀ a ∈ A, ∀ b ∈ A', IsSquare (a + b)) → A'.encard ≤ B) ∧
  (∀ A : Set ℚ, (∀ a ∈ A, ∀ b ∈ A, a ≠ b → IsSquare (a + b)) → A.encard ≤ (B + 5 : ℕ)) ∧
  (∀ (D : ℕ) (a₀ : ℚ) (a : Fin D → ℚ), B + 4 ≤ D → Function.Injective (fun T : Finset (Fin D) => a₀ + ∑ i ∈ T, a i) →
    ∃ T : Finset (Fin D), ¬ IsSquare (a₀ + ∑ i ∈ T, a i)) ∧
  ∀ N : Fin 5 → ℕ, Function.Injective N → (∀ i, 0 < N i) → {d : ℕ | ∀ i, ∃ b : ℕ, b * (b + d) = N i}.encard ≤ B

def IsNatDegNeZeroPred4 (L : Type) [Field L] [NumberField L] (k R t : ℕ) (E : ℝ) : Prop :=
  ∀ ρ : Fin (k + 1) → L, IsInjEqPred ρ → ∀ (x₀ : L) (X : Finset L), prodDef_158 ρ x₀ ≠ 0 → (∀ x ∈ X, prodDef_158 ρ x ≠ 0) →
    R < X.card → ∃ x ∈ X, logHeightDef_10 ρ x ≤ sumPrimeSpectrumDef_2 (IsPrimeSpectrumAbsExistsPred8 ρ x \ (IsPrimeSpectrumAbsExistsPred6 ρ ∪ IsPrimeSpectrumAbsExistsPred8 ρ x₀)) +
      (logHeight₁ x + logHeight₁ x₀ + primeSpectrumLogHeightSumDef ρ + finrank ℚ L) / t + E

def InfPlaceFinPlaceLogHeightStruct2 : Prop := ∀ (L : Type) [Field L] [NumberField L] (r : ℕ) (β : Fin (r + 1) → L), (∀ i, β i ≠ 0) →
  ∃ (a : InfinitePlace L → Fin (r + 1)) (b : FinitePlace L → Fin (r + 1)),
    logHeight β = ∑ w : InfinitePlace L, w.mult * log (w (β (a w))) + ∑ᶠ w : FinitePlace L, log (w (β (b w)))

def LogHeightFinrankSumStruct10 : Prop := ∀ (L : Type) [Field L] [NumberField L] (k : ℕ) (ρ : Fin (k + 1) → L) (x x₀ : L),
  ∑ a, ∑ b, logHeight₁ (InjMvpolyPolyStruct ρ a - InjMvpolyPolyStruct ρ b) + ∑ b, logHeight₁ (x₀ - InjMvpolyPolyStruct ρ b) +
      (logHeight₁ x + ∑ b, logHeight₁ (x - InjMvpolyPolyStruct ρ b)) ≤
    (k + 3) ^ 2 * (logHeight₁ x + logHeight₁ x₀ + primeSpectrumLogHeightSumDef ρ + finrank ℚ L)

def IsDiscrFinrankAbsLePred4 : Prop := InfPlaceFinPlaceLogHeightStruct2 → LogHeightFinrankSumStruct10 →
  ∀ (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ), IsMvpolyPolyCardNeZeroPred2 N Q err → ∀ k t g : ℕ, 0 < t →
    (k + 3) ^ 2 * t ≤ g → ∀ (L : Type) [Field L] [NumberField L], Q g (finrank ℚ L) →
      IsNatDegNeZeroPred4 L k (N g) t (err g (finrank ℚ L) (log |(discr L : ℝ)|))

def IsDiscrFinrankAbsEqPred : Prop := LogHeightFinrankStruct4 → FinrankStruct154 → ∀ G : ℕ → ℕ,
  (∀ (k : ℕ) (L : Type) [Field L] [NumberField L], IsNatDegNeZeroPred4 L k (G (wittSubspaceDef_544 k)) (2 * (k + 4) * (6 * k + 11))
    (G (wittSubspaceDef_544 k + finrank ℚ L) * (1 + log |(discr L : ℝ)|))) → IsDiscrFinrankCardExistsPred2 G

def IsWittSubspaceEqPred1398 : Prop := LogHeightFinrankStruct4 → ∀ G : ℕ → ℕ, IsDiscrFinrankCardExistsPred2 G →
  IsDiscrFinrankCardLePred2 G ∧ ∀ B, IsLogHeightFinrankNcardLePred B → IsDiscrFinrankCardLePred (wittSubspaceDef_848 G B)

def IsWittSubspaceEqPred1004 : Prop := InjProdStruct → InjProdStruct2 → ∀ G B, IsDiscrFinrankCardLePred (wittSubspaceDef_848 G B) →
  WittSubspaceNs394 (wittSubspaceDef_842 G B)

def IsWittSubspaceEqPred798 : Prop := InjProdStruct → ∀ G B, IsDiscrFinrankCardLePred (wittSubspaceDef_848 G B) → IsInjNcardAbsNeZeroPred (wittSubspaceDef_576 G B)

def IsWittSubspaceEqPred464 : Prop := ∀ B, IsInjNcardAbsNeZeroPred B → IsInjNcardSumNeZeroPred B

def IsComputableEqPred10 : Prop := ∀ G B, Computable G → Computable₂ B →
  Computable fun p : ℕ × ℕ × ℕ × ℕ => wittSubspaceDef_842 G B p.1 p.2.1 p.2.2.1 p.2.2.2

theorem matrix_linear_prop_lem_2180 (h₁ : InfPlaceFinPlaceLogHeightStruct2) (h₂ : LogHeightFinrankSumStruct10) (h₃ : IsDiscrFinrankAbsLePred4) (h₄ : IsDiscrFinrankAbsEqPred)
    (h₅ : IsWittSubspaceEqPred1398) (h₆ : IsWittSubspaceEqPred1004) (h₇ : IsWittSubspaceEqPred798) (h₈ : IsWittSubspaceEqPred464)
    (config : LogHeightFinrankStruct4) (meet : FinrankStruct154) (affine : InjProdStruct) (drop : InjProdStruct2)
    {G : ℕ → ℕ} {B : ℕ → ℕ → ℕ} (fibre : IsWittSubspaceEqPred96 G) (count : IsLogHeightFinrankNcardLePred B) :
    IsDiscrFinrankCardExistsPred2 G ∧ IsDiscrFinrankCardLePred2 G ∧ WittSubspaceNs394 (wittSubspaceDef_842 G B) ∧ IsInjNcardAbsNeZeroPred (wittSubspaceDef_576 G B) ∧
      IsInjNcardSumNeZeroPred (wittSubspaceDef_576 G B) := by
  have abs_sum_le_of_matrix_det_lem : IsDiscrFinrankCardExistsPred2 G := h₄ config meet G fun k L _ _ =>
    h₃ h₁ h₂ _ _ _ fibre k _ (wittSubspaceDef_544 k) (by positivity) (le_of_eq (by unfold wittSubspaceDef_544; ring)) L trivial
  have twist := (h₅ config G abs_sum_le_of_matrix_det_lem).2 B count
  exact ⟨abs_sum_le_of_matrix_det_lem, (h₅ config G abs_sum_le_of_matrix_det_lem).1, h₆ affine drop G B twist, h₇ affine G B twist, h₈ _ (h₇ affine G B twist)⟩

theorem WittSubspaceNs394.core_arithmetic_prop_lem_1002 {B : ℕ → ℕ → ℕ → ℕ → ℕ} (h : WittSubspaceNs394 B) : PolyCardNcardStruct := by
  intro F _ _ n hn
  refine ⟨B 2 n (finrank ℚ F) ⌈log |(discr F : ℝ)|⌉₊, fun f hd hs hr => h 2 n _ ?_ F (Nat.le_ceil _) f hs hd hr⟩
  unfold IsAbelianHeightsDvdPred2 Hyperbolic
  split_ifs with h2
  · rw [(Nat.coprime_two_left.2 (Nat.odd_iff.2 (by omega : (n - 1) % 2 = 1))).gcd_eq_one]
    omega
  · rw [(Nat.coprime_two_left.2 (Nat.odd_iff.2 (by omega : n % 2 = 1))).gcd_eq_one]
    omega

theorem witt_subspace_prop_lem_938 {B : ℕ} (q : IsInjNcardAbsNeZeroPred B) (h : IsInjNcardSumNeZeroPred B) :
    PolynomialRingsNs1300.IsInjNcardAbsExistsPred ∧ PolynomialRingsNs1300.IsNcardExistsPred8 ∧ PolynomialRingsNs1300.IsNcardExistsPred20 ∧
      PolynomialRingsNs1300.IsNcardExistsPred18 ∧ PolynomialRingsNs1300.IsInjSumExistsPred4 ∧ PolynomialRingsNs1300.IsInjNcardAbsExistsPred2 :=
  ⟨⟨_, q⟩, ⟨_, h.1⟩, ⟨_, h.2.1⟩, ⟨_, h.2.2.1⟩, ⟨_, h.2.2.2.1⟩, ⟨_, h.2.2.2.2⟩⟩

end Corollaries.CoreArithmeticNs462
