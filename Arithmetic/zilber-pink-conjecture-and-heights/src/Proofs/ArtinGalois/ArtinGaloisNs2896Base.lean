import Mathlib
import Proofs.ArtinGalois.PolynomialRingsNs1492MvpolyPolySum
import Proofs.PolynomialRings.ArtinGaloisNs2896PolynomialRings206
import Proofs.ArtinGalois.SMatrixLinearLe
import Proofs.ComplexAnalytic.ComplexAnalyticNs184ComplexAnalyticIff

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs2896

open Filter NumberField IsDedekindDomain PolynomialRingsNs360 AbelianHeightsNs446 PolynomialRingsNs1492
open TensorLiouvilleNs66.Z (hyp CombinatoricsGraphNs1064 ArtinGaloisStruct74 IsFinrankExistsPred52)

noncomputable section

structure Base : Prop where
  mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172
  polynomial_rings_eq_lem_4406 : SchemesCurvesNs650
  polynomial_rings_eq_lem_3516 : CoreArithmeticNs626
  polynomial_rings_exists_lem_690 : ArtinGaloisNs1758
  core_arithmetic_le_lem_4402 : MatrixLinearNs1630
  val_fld_2500 : MatrixLinearNs1214
  val_fld_2352 : MatrixLinearNs1352
  ext : IsMatrixExistsPred210
  res : CoreArithmeticNs1856
  matrixDef_332 : IsMvpolyPolyFinrankExistsPred16
  p1 : PolynomialRingsNs244
  p2 : BinaryPolynomial
  core_arithmetic_ne_zero_lem_70 : MatrixLinearNs1854
  matrix_linear_le_lem_512 : CoreArithmeticNs1156
  val_fld_5902 : AbelianHeightsNs278
  matrix_linear_le_lem_1950 : PolynomialRingsNs1492.ArtinGaloisNs2846
  val_fld_864 : PolynomialRingsNs1492.SchemesCurvesNs194
  t2 : PolynomialRingsNs1492.MatrixLinearNs352
  matrix_linear_le_lem_2088 : PolynomialRingsNs1492.PolynomialRingsNs1402

open Classical in
def IsSubmoduleAbsExistsPred62 {α : Type} (PolynomialRingsPointsNs : α → Prop) (R : α → α → Prop) : Submodule ℤ (α → ℤ) :=
  Submodule.span ℤ ({v | ∃ i, PolynomialRingsPointsNs i ∧ v = Pi.single i 1} ∪
    {v | ∃ i k, R i k ∧ v = Pi.single i 1 - Pi.single k 1})

def submoduleDef_98 {α : Type} (T : Finset α) : Submodule ℤ (α → ℤ) := IsSubmoduleAbsExistsPred62 (fun i => i ∈ T) fun i k => i = k

def IsSubmoduleExistsPred110 {α : Type} (x : α → ℂ) : Submodule ℤ (α → ℤ) :=
  IsSubmoduleAbsExistsPred62 (fun i => IsCM (x i)) fun i k => ∃ N, IsPolynomialRingsExistsPred266 N (x i) (x k)

def IsSubmoduleExistsPred40 {α : Type} (x : α → ℂ) : Submodule ℤ (α → ℤ) :=
  IsSubmoduleAbsExistsPred62 (fun i => IsAlgebraic ℚ (x i)) fun i k => ∃ N, IsPolynomialRingsExistsPred266 N (x i) (x k)

def IsSubmoduleEventuallyPred {α : Type} (x : ℕ → α → ℂ) (i k : α) : Prop := ∃ N, ∀ᶠ m in hyp, IsPolynomialRingsExistsPred266 N (x m i) (x m k)

def IsSubmoduleEventuallyPred6 {α : Type} (x : ℕ → α → ℂ) : Submodule ℤ (α → ℤ) :=
  IsSubmoduleAbsExistsPred62 (fun i => ∃ c, IsCM c ∧ ∀ᶠ m in hyp, x m i = c) (IsSubmoduleEventuallyPred x)

def IsSubmoduleEventuallyPred4 {α : Type} (x : ℕ → α → ℂ) : Submodule ℤ (α → ℤ) :=
  IsSubmoduleAbsExistsPred62 (fun i => ∀ᶠ m in hyp, IsAlgebraic ℚ (x m i)) (IsSubmoduleEventuallyPred x)

def artinGaloisDef_132 {α : Type} (x : α → AlgebraicNumbers) : α → ℂ := fun i => (x i : ℂ)

def card_abs_prod_le_lem {F α ι : Type} (x : ℕ → α → F) (y : ℕ → ι → F) : ℕ → α ⊕ ι → F := fun m => Sum.elim (x m) (y m)

def PolynomialRingsNs1210 {a n : ℕ} (x : ℕ → Fin a → AlgebraicNumbers) (y : ℕ → Fin n → AlgebraicNumbers) (m : ℕ) : ℕ := matrix_linear_le_lem_12 (card_abs_prod_le_lem x y m) + 2
def artinGaloisDef_18 {a n : ℕ} (x : ℕ → Fin a → AlgebraicNumbers) (y : ℕ → Fin n → AlgebraicNumbers) (m : ℕ) : ℝ := primeDef_4 (x m) + primeDef_4 (y m)

def IsArtinGaloisEventuallyPred6 (a n : ℕ) : Prop :=
  ∀ (x : ℕ → Fin a → AlgebraicNumbers) (y : ℕ → Fin n → AlgebraicNumbers), (∀ m, PolynomialRingsNs300 (y m)) → IsSubmoduleEventuallyPred6 (fun m => artinGaloisDef_132 (x m)) = ⊥ →
    IsSubmoduleAbsEventuallyPred2 y = ⊥ → ∀ᶠ m in hyp, finrankSubmoduleSubmoduleDef_4 (IsSubmoduleExistsPred110 (artinGaloisDef_132 (x m))) + finrankSubmoduleSubmoduleDef_4 (MatrixLinearNs596 (y m)) ≤ mvpolyPolyIdealDef_142 ℚ (matrix_linear_le_lem_32 (card_abs_prod_le_lem x y))

def IsLinIndepSubmoduleCardEventuallyPred {a n : ℕ} (x : ℕ → Fin a → AlgebraicNumbers) (y : ℕ → Fin n → AlgebraicNumbers) : Prop :=
  ∀ (T : Finset (Fin a)) (k : ℕ) (b : Fin k → Fin n → ℤ), (T ≠ Finset.univ ∨ k < n) →
    LinearIndependent ℤ b → ∀ᶠ m in hyp, mvpolyPolyIdealDef_142 ℚ (matrix_linear_le_lem_32 (card_abs_prod_le_lem x y)) + T.card + k <
      mvpolyPolyIdealDef_142 ℚ (matrix_linear_le_lem_32 (card_abs_prod_le_lem (fun m (i : T) => x m i) fun m => tensorPower b (y m))) + finrankSubmoduleSubmoduleDef_4 (submoduleDef_98 T ⊔ IsSubmoduleExistsPred110 (artinGaloisDef_132 (x m))) +
        finrankSubmoduleSubmoduleDef_4 (Submodule.span ℤ (Set.range b) ⊔ MatrixLinearNs596 (y m))

def IsArtinGaloisLtPred56 {a n : ℕ} (x : ℕ → Fin a → AlgebraicNumbers) (y : ℕ → Fin n → AlgebraicNumbers) : Prop :=
  0 < a + n ∧ (∀ m, PolynomialRingsNs300 (y m)) ∧ IsSubmoduleEventuallyPred6 (fun m => artinGaloisDef_132 (x m)) = ⊥ ∧ IsSubmoduleAbsEventuallyPred2 y = ⊥ ∧ IsLinIndepSubmoduleCardEventuallyPred x y

def IsArtinGaloisExistsPred40 : Prop := ∃ c κ : ℝ, IsFinrankExistsPred52 c κ

open Classical in
def WittSubspaceWeightNs10 : Prop :=
  ∀ (α : Type) [Fintype α] (PolynomialRingsPointsNs : α → Prop) (R : α → α → Prop), Equivalence R →
    (∀ i k, R i k → PolynomialRingsPointsNs i → PolynomialRingsPointsNs k) →
    (∀ v : α → ℤ, v ∈ IsSubmoduleAbsExistsPred62 PolynomialRingsPointsNs R ↔ ∀ i, ¬ PolynomialRingsPointsNs i → ∑ k ∈ Finset.univ.filter (fun k => R i k), v k = 0) ∧
    (∃ T : Finset α, (∀ i ∈ T, ¬ PolynomialRingsPointsNs i) ∧ (∀ i ∈ T, ∀ k ∈ T, R i k → i = k) ∧
      ∀ i, ¬ PolynomialRingsPointsNs i → ∃ k ∈ T, R k i) ∧
    (∀ T : Finset α, (∀ i ∈ T, ¬ PolynomialRingsPointsNs i) → (∀ i ∈ T, ∀ k ∈ T, R i k → i = k) →
      T.card + finrankSubmoduleSubmoduleDef_4 (IsSubmoduleAbsExistsPred62 PolynomialRingsPointsNs R) ≤ Fintype.card α) ∧
    (∀ T : Finset α, (∀ i, ¬ PolynomialRingsPointsNs i → ∃ k ∈ T, R k i) → Fintype.card α ≤ T.card + finrankSubmoduleSubmoduleDef_4 (IsSubmoduleAbsExistsPred62 PolynomialRingsPointsNs R)) ∧
    ∀ T : Finset α, finrankSubmoduleSubmoduleDef_4 (submoduleDef_98 T) = T.card ∧
      submoduleDef_98 T ⊔ IsSubmoduleAbsExistsPred62 PolynomialRingsPointsNs R = IsSubmoduleAbsExistsPred62 (fun i => PolynomialRingsPointsNs i ∨ ∃ k ∈ T, R k i) R ∧
      finrankSubmoduleSubmoduleDef_4 (submoduleDef_98 T ⊓ IsSubmoduleAbsExistsPred62 PolynomialRingsPointsNs R) = finrankSubmoduleSubmoduleDef_4 (IsSubmoduleAbsExistsPred62 (fun i : T => PolynomialRingsPointsNs i) fun i k : T => R i k)

def ArtinGaloisNs32 : Prop :=
  (∀ x : ℂ, IsPolynomialRingsExistsPred266 1 x x) ∧ (∀ N x y, IsPolynomialRingsExistsPred266 N x y → IsPolynomialRingsExistsPred266 N y x ∧ 1 ≤ N ∧ (IsCM x ↔ IsCM y) ∧
    (IsAlgebraic ℚ x ↔ IsAlgebraic ℚ y)) ∧
  (∀ N M x y w, IsPolynomialRingsExistsPred266 N x y → IsPolynomialRingsExistsPred266 M y w → ∃ K ≤ N * M, IsPolynomialRingsExistsPred266 K x w) ∧
  (∀ N x, {y | IsPolynomialRingsExistsPred266 N x y}.Finite ∧ {y | IsPolynomialRingsExistsPred266 N x y}.ncard ≤ N ^ 4) ∧
  (∀ x, (IsCM x ↔ ∃ N, 2 ≤ N ∧ IsPolynomialRingsExistsPred266 N x x) ∧ (IsCM x → IsAlgebraic ℚ x)) ∧
  (∀ N, 2 ≤ N → {x | IsPolynomialRingsExistsPred266 N x x}.Finite) ∧
  (∀ (σ : polynomialRingsDef_1168) (x y : AlgebraicNumbers) (N : ℕ), (IsPolynomialRingsExistsPred266 N (σ x : AlgebraicNumbers) (σ y : AlgebraicNumbers) ↔ IsPolynomialRingsExistsPred266 N x y) ∧
    (IsCM (σ x : AlgebraicNumbers) ↔ IsCM x)) ∧
  ∀ (α : Type) [Fintype α] (x : ℕ → α → ℂ), Equivalence (IsSubmoduleEventuallyPred x) ∧
    (∀ i k, IsSubmoduleEventuallyPred x i k → (∃ c, IsCM c ∧ ∀ᶠ m in hyp, x m i = c) → ∃ c, IsCM c ∧ ∀ᶠ m in hyp, x m k = c) ∧
    (∀ᶠ m in hyp, IsSubmoduleEventuallyPred6 x ≤ IsSubmoduleExistsPred110 (x m)) ∧ ∀ᶠ m in hyp, IsSubmoduleEventuallyPred4 x ≤ IsSubmoduleExistsPred40 (x m)

def IsMvpolyPolyIffPred12 : Prop :=
  ∃ (c : ℕ) (Φ : ℕ → MvPolynomial (Fin 2) ℤ), ∀ N, 1 ≤ N → AbelianHeightsNs446.G.CoreArithmeticNs2664 (Φ N) ((N + 1) ^ c) ∧
    (∀ x y : ℂ, MvPolynomial.aeval ![x, y] (Φ N) = 0 ↔ IsPolynomialRingsExistsPred266 N x y) ∧
    ∀ (E : Type) [Field E] [CharZero E] (u v : E), MvPolynomial.aeval ![u, v] (Φ N) = 0 →
      IsAlgebraic (IntermediateField.adjoin ℚ {u}) v

def MatrixLinearNs1366 : Prop :=
  (∀ (C E ι κ π : Type) [Field C] [Field E] [CharZero C] [CharZero E] [Algebra C E] [Fintype ι]
    [Fintype κ] [Fintype π] (p : π → E) (P : ι → E) (c : κ → E),
    (∀ l, c l ∈ IntermediateField.adjoin ℚ (Set.range P)) →
    (∀ l, IsAlgebraic (IntermediateField.adjoin C (Set.range p)) (c l)) →
      mvpolyPolyIdealDef_142 C (Sum.elim p P) + mvpolyPolyIdealDef_142 ℚ c ≤ mvpolyPolyIdealDef_142 C p + mvpolyPolyIdealDef_142 ℚ P) ∧
  ∀ (E E' α ι τ κ : Type) [Field E] [Field E'] [CharZero E] [CharZero E'] [Fintype α] [Fintype ι]
    [Fintype τ] [Fintype κ] (x : α → E) (y : ι → E) (x' : α → E') (y' : ι → E') (f : τ → α)
    (b : κ → ι → ℤ), PolynomialRingsNs300 y → PolynomialRingsNs300 y' → (∀ G : MvPolynomial (α ⊕ ι) ℤ,
      MvPolynomial.aeval (Sum.elim x y) G = 0 ↔ MvPolynomial.aeval (Sum.elim x' y') G = 0) →
      mvpolyPolyIdealDef_142 ℚ (Sum.elim (x ∘ f) (tensorPower b y)) = mvpolyPolyIdealDef_142 ℚ (Sum.elim (x' ∘ f) (tensorPower b y')) ∧
        mvpolyPolyIdealDef_142 ℚ (Sum.elim x y) = mvpolyPolyIdealDef_142 ℚ (Sum.elim x' y')

def ArtinGaloisNs2224 : Prop :=
  (IsArtinGaloisExistsPred40 → ∃ j : ℕ, ∀ (ι : Type) [Fintype ι] (P : ι → AlgebraicNumbers) (i k : ι),
    (∀ N, ¬ IsCM (P i) → IsPolynomialRingsExistsPred266 N (P i) (P k) → N ≤ (matrix_linear_le_lem_12 P + 2) ^ j) ∧
    (IsCM (P i) → affineHeight (P i) ≤ ((matrix_linear_le_lem_12 P : ℝ) + 2) ^ j ∧ ∃ N, 2 ≤ N ∧ N ≤ (matrix_linear_le_lem_12 P + 2) ^ j ∧ IsPolynomialRingsExistsPred266 N (P i) (P i))) ∧
  ∀ (F : Type) [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] (l : F), l ≠ 0 → l ≠ 1 →
    affineHeight (TensorLiouvilleNs66.S.matrix_det_prod_ne_zero_lem l) ≤ 20 * (affineHeight l + 1) ∧ affineHeight l ≤ 100 * (affineHeight (TensorLiouvilleNs66.S.matrix_det_prod_ne_zero_lem l) + 1)

def IsArtinGaloisEqPred1428 : Prop := IsFinrankSumExistsPred2 → IsArtinGaloisExistsPred40

def IsArtinGaloisEqPred30 : Prop := Base → MatrixLinearNs1366
def IsArtinGaloisEqPred2172 : Prop := Base → ArtinGaloisNs32 → IsMvpolyPolyIffPred12 → ArtinGaloisNs2224
def IsArtinGaloisEqPred922 : Prop := Base → IsArtinGaloisEqPred1428

def ArtinGaloisStruct548 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] [IsAlgClosed C] [CharZero C]
    (D : Derivation C F F), (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
    ∀ (τ ι L : Type) [Fintype τ] [Fintype ι] [Fintype L] (t P Q R : τ → F) (η : ι → F) (c : L → ι → C)
      (w : L → F), (∀ i, D (t i) ≠ 0) → (∀ i, Q i ^ 3 ≠ R i ^ 2) →
      (∀ i, D (P i) = D (t i) * (P i ^ 2 - Q i) ∧ D (Q i) = D (t i) * (4 * (P i * Q i - R i)) ∧
        D (R i) = D (t i) * (6 * (P i * R i - Q i ^ 2))) → PolynomialRingsNs300 η →
      (∀ lam : L → C, (∑ l, lam l • c l) ∈ submoduleSubmoduleDef_16 C (submoduleDef_150 C η) → lam = 0) →
      (∀ l, D (w l) = ∑ i, c l i • (D (η i) / η i)) → (Nonempty τ ∨ ∃ i, D (η i) ≠ 0) →
      Fintype.card τ + Fintype.card L + 1 ≤ mvpolyPolyIdealDef_142 C (Sum.elim t w) + mvpolyPolyIdealDef_142 C (Sum.elim (TensorLiouvilleNs66.mvpolyPolyDef_302 Q R) η) ∨
        ∃ i k : τ, i ≠ k ∧ TensorLiouvilleNs66.artinGaloisDef_56 C ({t i, t k} : Set F) ≤ 1 ∧
          TensorLiouvilleNs66.artinGaloisDef_56 C ({TensorLiouvilleNs66.mvpolyPolyDef_302 Q R i, TensorLiouvilleNs66.mvpolyPolyDef_302 Q R k} : Set F) ≤ 1

instance h_step_hyp_5236 : IsDomain CombinatoricsGraphNs1064 := TensorLiouvilleNs66.Z.ComplexAnalyticNs184.complex_analytic_eq_lem_368

abbrev CoreArithmeticNs3660 : Type := FractionRing CombinatoricsGraphNs1064

def toM {κ : Type} (f : κ → CombinatoricsGraphNs1064) : κ → CoreArithmeticNs3660 := fun i => algebraMap CombinatoricsGraphNs1064 CoreArithmeticNs3660 (f i)

def LinearRecurrenceNs138 (f : CombinatoricsGraphNs1064) : Prop := ∃ c : ℂ, ∀ s : ArtinGaloisStruct74, (f : ArtinGaloisStruct74 → ℂ) s = c

def MatrixLinearNs1134 {α ι : Type} (z x : α → CombinatoricsGraphNs1064) (w η : ι → CombinatoricsGraphNs1064) : Prop :=
  (∀ i (s : ArtinGaloisStruct74), 0 < ((z i : ArtinGaloisStruct74 → ℂ) s).im ∧ (x i : ArtinGaloisStruct74 → ℂ) s = TensorLiouvilleNs66.artinGaloisDef_834 ((z i : ArtinGaloisStruct74 → ℂ) s)) ∧
    ∀ j (s : ArtinGaloisStruct74), (η j : ArtinGaloisStruct74 → ℂ) s = TensorLiouvilleNs66.F.complexAnalyticDef_42 ((w j : ArtinGaloisStruct74 → ℂ) s)

def IsSumEventuallyPred16 : Prop :=
  ∀ (τ ι L : Type) [Fintype τ] [Fintype ι] [Fintype L] (z x : ℕ → τ → CombinatoricsGraphNs1064) (w η : ℕ → ι → CombinatoricsGraphNs1064)
    (c : L → ι → ℤ), (∀ᶠ m in hyp, MatrixLinearNs1134 (z m) (x m) (w m) (η m) ∧ ∀ i, ¬ LinearRecurrenceNs138 (z m i)) →
    (∀ i k N, i ≠ k → ¬ ∀ᶠ m in hyp, ∀ s : ArtinGaloisStruct74, IsPolynomialRingsExistsPred266 N ((x m i : ArtinGaloisStruct74 → ℂ) s) ((x m k : ArtinGaloisStruct74 → ℂ) s)) →
    (∀ lam : L → ℤ, (∀ᶠ m in hyp, LinearRecurrenceNs138 (∑ j, (∑ l, lam l * c l j) • w m j)) → lam = 0) →
    (Nonempty τ ∨ ∃ j, ∀ᶠ m in hyp, ¬ LinearRecurrenceNs138 (w m j)) →
      Fintype.card τ + Fintype.card L + 1 ≤
        artinGaloisDef_1206 ℂ (fun m => toM (Sum.elim (z m) fun l => ∑ j, c l j • w m j)) +
          artinGaloisDef_1206 ℂ (fun m => toM (Sum.elim (x m) (η m)))

def MvpolyPolyStruct144 : Prop :=
  ∀ (α ι : Type) [Fintype α] [Fintype ι] (ξ : α → ℂ) (y : ι → ℂ) (I : Finset (α ⊕ ι)), PolynomialRingsNs300 y →
    AlgebraicIndependent AlgebraicNumbers (fun i : I => Sum.elim ξ y i) →
    (∀ i, IsAlgebraic (IntermediateField.adjoin AlgebraicNumbers (Set.range fun i : I => Sum.elim ξ y i))
      (Sum.elim ξ y i)) →
    ∃ (z x : α → CombinatoricsGraphNs1064) (w η : ι → CombinatoricsGraphNs1064), MatrixLinearNs1134 z x w η ∧
      (∀ G : MvPolynomial (α ⊕ ι) AlgebraicNumbers, (∀ s : ArtinGaloisStruct74, MvPolynomial.aeval
        (fun i => ((Sum.elim x η i : CombinatoricsGraphNs1064) : ArtinGaloisStruct74 → ℂ) s) G = 0) ↔ MvPolynomial.aeval (Sum.elim ξ y) G = 0) ∧
      (∀ i ∈ I, ∃ u v : ℂ, ∀ s : ArtinGaloisStruct74, ((Sum.elim z w i : CombinatoricsGraphNs1064) : ArtinGaloisStruct74 → ℂ) s = u + v * ((s : ℝ) : ℂ)) ∧
      (∀ i, LinearRecurrenceNs138 (z i) ↔ IsAlgebraic ℚ (ξ i)) ∧ ∀ b : ι → ℤ, LinearRecurrenceNs138 (∑ j, b j • w j) ↔ b ∈ submoduleDef_150 AlgebraicNumbers y

def ArtinGaloisStruct120 : Prop :=
  ∀ (α ι : Type) [Fintype α] [Fintype ι] (ξ : ℕ → α → ℂ) (η : ℕ → ι → ℂ), (∀ m, PolynomialRingsNs300 (η m)) →
    ∀ᶠ m in hyp, finrankSubmoduleSubmoduleDef_4 (IsSubmoduleExistsPred40 (ξ m)) + finrankSubmoduleSubmoduleDef_4 (submoduleDef_150 AlgebraicNumbers (η m)) + mvpolyPolyIdealDef_142 AlgebraicNumbers (card_abs_prod_le_lem ξ η m) ≤
      finrankSubmoduleSubmoduleDef_4 (IsSubmoduleEventuallyPred4 ξ) + finrankSubmoduleSubmoduleDef_4 (IsSubmoduleAbsEventuallyPred AlgebraicNumbers η) + artinGaloisDef_1206 AlgebraicNumbers (card_abs_prod_le_lem ξ η)

def IsArtinGaloisEqPred2060 : Prop := Base → ArtinGaloisStruct548
def IsArtinGaloisEqPred1376 : Prop := Base → ArtinGaloisStruct548 → IsSumEventuallyPred16
def IsArtinGaloisEqPred1280 : Prop := Base → MvpolyPolyStruct144
def IsArtinGaloisEqPred884 : Prop := Base → WittSubspaceWeightNs10 → ArtinGaloisNs32 → IsMvpolyPolyIffPred12 → IsSumEventuallyPred16 → MvpolyPolyStruct144 → ArtinGaloisStruct120

def MatrixLinearNs328 : Prop :=
  ∀ (a n : ℕ) (x : ℕ → Fin a → AlgebraicNumbers) (y : ℕ → Fin n → AlgebraicNumbers), (∀ a' n', a' + n' < a + n → IsArtinGaloisEventuallyPred6 a' n') →
    (∀ m, PolynomialRingsNs300 (y m)) → IsSubmoduleEventuallyPred6 (fun m => artinGaloisDef_132 (x m)) = ⊥ → IsSubmoduleAbsEventuallyPred2 y = ⊥ →
    (∀ᶠ m in hyp, mvpolyPolyIdealDef_142 ℚ (matrix_linear_le_lem_32 (card_abs_prod_le_lem x y)) < finrankSubmoduleSubmoduleDef_4 (IsSubmoduleExistsPred110 (artinGaloisDef_132 (x m))) + finrankSubmoduleSubmoduleDef_4 (MatrixLinearNs596 (y m))) → IsArtinGaloisLtPred56 x y

def CoreArithmeticNs180 : Prop :=
  ∀ (a n : ℕ) (x : ℕ → Fin a → AlgebraicNumbers) (y : ℕ → Fin n → AlgebraicNumbers), IsArtinGaloisLtPred56 x y →
    (∀ σ : ℕ → polynomialRingsDef_1168, IsArtinGaloisLtPred56 (fun m => val_lt_lem_128 (σ m) (x m)) fun m => val_lt_lem_128 (σ m) (y m)) ∧
    (∀ L : ℕ, ∀ᶠ m in hyp, IsArtinGaloisEqZeroPred14 (y m) L) ∧
    (∀ᶠ m in hyp, ∀ l, IsCM (x m l) ∨ ∃ l', l' ≠ l ∧ ∃ N, IsPolynomialRingsExistsPred266 N (x m l) (x m l')) ∧
    ∀ MatrixLinearNs996 : ℕ, ∀ᶠ m in hyp, ∀ l l' N, PolynomialRingsNs360.MatrixLinearNs100 N (artinGaloisDef_132 (x m)) l l' → MatrixLinearNs996 < N

def LinearRecurrenceNs110 : Prop :=
  ∀ (a n : ℕ) (x : ℕ → Fin a → AlgebraicNumbers) (y : ℕ → Fin n → AlgebraicNumbers), IsArtinGaloisLtPred56 x y →
    ∀ B : Submodule ℤ (Fin n → ℤ), finrankSubmoduleSubmoduleDef_4 B < n →
    ∃ (k N : ℕ) (b : Fin k → Fin n → ℤ) (α : Fin (N + 1) → Fin n → ℤ)
      (g : Fin (N + 1) → MvPolynomial (Fin a ⊕ Fin k) ℤ), (∀ l, b l ∈ B) ∧
      (∀ i j, i ≠ j → α i - α j ∉ B) ∧
      ∀ᶠ m in hyp, (∀ i, MvPolynomial.aeval (Sum.elim (x m) (tensorPower b (y m))) (g i) ≠ 0) ∧
        ∑ i, MvPolynomial.aeval (Sum.elim (x m) (tensorPower b (y m))) (g i) * mvpolyPolySumDef_62 (α i) (y m) = 0

def IsArtinGaloisEqPred278 : Prop := Base → WittSubspaceWeightNs10 → ArtinGaloisNs32 → MatrixLinearNs328
def IsArtinGaloisEqPred1750 : Prop := Base → WittSubspaceWeightNs10 → ArtinGaloisNs32 → MatrixLinearNs1366 → CoreArithmeticNs180
def IsArtinGaloisEqPred1340 : Prop := Base → WittSubspaceWeightNs10 → MatrixLinearNs1366 → LinearRecurrenceNs110

def ConvexMeasureNs564 {a c : ℕ} (pp : Fin c → Fin a × Fin a) (T : Finset (Fin a)) (x : Fin a → ℂ) : Prop :=
  (∀ i ∈ T, ¬ IsCM (x i)) ∧ (∀ i ∈ T, ∀ k ∈ T, (∃ N, IsPolynomialRingsExistsPred266 N (x i) (x k)) → i = k) ∧
    (∀ e, ((pp e).1 = (pp e).2 ∧ IsCM (x (pp e).1)) ∨
      ((pp e).1 ∈ T ∧ (pp e).2 ∉ T ∧ ∃ N, IsPolynomialRingsExistsPred266 N (x (pp e).1) (x (pp e).2))) ∧
    ∀ l, l ∉ T → ∃ e, (pp e).2 = l

open Classical in
def IsMvpolyPolyEqZeroPred24 {a n : ℕ} (x : Fin a → AlgebraicNumbers) (y : Fin n → AlgebraicNumbers) (ξ : Fin a → ℂ) (η : Fin n → ℂ) : Prop :=
  (∀ G : MvPolynomial (Fin a ⊕ Fin n) AlgebraicNumbers, MvPolynomial.aeval (Sum.elim ξ η) G = 0 →
    MvPolynomial.aeval (Sum.elim x y) G = 0) ∧ 0 < mvpolyPolyIdealDef_142 AlgebraicNumbers (Sum.elim ξ η) ∧
  finrankSubmoduleSubmoduleDef_4 (submoduleDef_98 (Finset.univ.filter fun i => IsAlgebraic ℚ (ξ i)) ⊔ IsSubmoduleExistsPred110 (artinGaloisDef_132 x)) + finrankSubmoduleSubmoduleDef_4 (submoduleDef_150 AlgebraicNumbers η ⊔ MatrixLinearNs596 y) ≤
    finrankSubmoduleSubmoduleDef_4 (IsSubmoduleExistsPred40 ξ) + finrankSubmoduleSubmoduleDef_4 (submoduleDef_150 AlgebraicNumbers η) + mvpolyPolyIdealDef_142 AlgebraicNumbers (Sum.elim ξ η)

def ArtinGaloisNs674 : Prop :=
  ∀ (a n c c' : ℕ) (pp : Fin c → Fin a × Fin a) (T : Finset (Fin a))
    (PolynomialRingsNs1066 : Finset (MvPolynomial (TensorLiouvilleNs66.MatrixLinearNs218.CoreArithmeticNs2294 a n) ℂ)) (b : Fin c' → Fin n → ℤ) (p : TensorLiouvilleNs66.MatrixLinearNs218.CoreArithmeticNs2294 a n → ℂ)
    (x : Fin a → AlgebraicNumbers) (y : Fin n → AlgebraicNumbers), TensorLiouvilleNs66.MatrixLinearNs218.IsMvpolyPolyPropPred58 pp PolynomialRingsNs1066 b p → TensorLiouvilleNs66.MatrixLinearNs218.subsetEqualIndicator p = Sum.elim (artinGaloisDef_132 x) (artinGaloisDef_132 y) →
    ConvexMeasureNs564 pp T (artinGaloisDef_132 x) → (∀ v ∈ MatrixLinearNs596 y, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range b)) →
      ∃ (ξ : Fin a → ℂ) (η : Fin n → ℂ), PolynomialRingsNs300 η ∧ (∀ G ∈ PolynomialRingsNs1066, MvPolynomial.eval (Sum.elim ξ η) G = 0) ∧
        IsMvpolyPolyEqZeroPred24 x y ξ η

def SchemesCurvesNs34 : Prop :=
  ∀ a n : ℕ, ∃ j : ℕ, ∀ (c c' S : ℕ) (pp : Fin c → Fin a × Fin a)
    (PolynomialRingsNs1066 : Finset (MvPolynomial (TensorLiouvilleNs66.MatrixLinearNs218.CoreArithmeticNs2294 a n) ℂ)) (b : Fin c' → Fin n → ℤ) (x : Fin a → AlgebraicNumbers)
    (y : Fin n → AlgebraicNumbers), 2 ≤ S → PolynomialRingsNs300 y → matrix_linear_le_lem_12 (Sum.elim x y) ≤ S → primeDef_4 x + primeDef_4 y ≤ S →
    (∀ e, ∃ N ≤ S, PolynomialRingsNs360.MatrixLinearNs100 N (artinGaloisDef_132 x) (pp e).1 (pp e).2) → (∀ l, mvpolyPolySumDef_62 (b l) y = 1 ∧ ∀ i, |b l i| ≤ (S : ℤ)) →
    (∀ G ∈ PolynomialRingsNs1066, MvPolynomial.eval (Sum.elim (artinGaloisDef_132 x) (artinGaloisDef_132 y)) G = 0) →
      ∃ ζ : TensorLiouvilleNs66.MatrixLinearNs218.CoreArithmeticNs2294 a n → ℂ, TensorLiouvilleNs66.MatrixLinearNs218.subsetEqualIndicator ζ = Sum.elim (artinGaloisDef_132 x) (artinGaloisDef_132 y) ∧
        ∃ d : TensorLiouvilleNs66.MatrixLinearNs218.MatrixLinearStruct310 c c' → ℤ, TensorLiouvilleNs66.MatrixLinearNs218.IsMvpolyPolyPropPred72 pp PolynomialRingsNs1066 ((S : ℝ) ^ j) b d ζ

def IsMvpolyPolyEventuallyPred10 {a n : ℕ} (x : ℕ → Fin a → AlgebraicNumbers) (y : ℕ → Fin n → AlgebraicNumbers) : Prop :=
  ∃ (σ : ℕ → polynomialRingsDef_1168) (ξ : ℕ → Fin a → ℂ) (η : ℕ → Fin n → ℂ), (∀ m, PolynomialRingsNs300 (η m)) ∧
    (∀ G : MvPolynomial (Fin a ⊕ Fin n) ℚ, (∀ᶠ m in hyp, MvPolynomial.aeval (card_abs_prod_le_lem x y m) G = 0) →
      ∀ᶠ m in hyp, MvPolynomial.aeval (card_abs_prod_le_lem ξ η m) G = 0) ∧
    ∀ᶠ m in hyp, IsMvpolyPolyEqZeroPred24 (val_lt_lem_128 (σ m) (x m)) (val_lt_lem_128 (σ m) (y m)) (ξ m) (η m)

def MatrixLinearNs1582 : Prop :=
  IsArtinGaloisExistsPred40 → ∀ (a n : ℕ) (x : ℕ → Fin a → AlgebraicNumbers) (y : ℕ → Fin n → AlgebraicNumbers), IsArtinGaloisLtPred56 x y →
    (∃ j : ℕ, ∀ᶠ m in hyp, artinGaloisDef_18 x y m ≤ (PolynomialRingsNs1210 x y m : ℝ) ^ j) → IsMvpolyPolyEventuallyPred10 x y

def PolynomialRingsNs1868 : Prop := ∀ (a n : ℕ) (x : ℕ → Fin a → AlgebraicNumbers) (y : ℕ → Fin n → AlgebraicNumbers), IsArtinGaloisLtPred56 x y → IsMvpolyPolyEventuallyPred10 x y → False

def IsArtinGaloisEqPred962 : Prop := Base → ArtinGaloisNs32 → SchemesCurvesNs34
def IsArtinGaloisEqPred1164 : Prop := Base → WittSubspaceWeightNs10 → ArtinGaloisNs32 → IsMvpolyPolyIffPred12 → IsSumEventuallyPred16 → ArtinGaloisNs674
def IsArtinGaloisEqPred1202 : Prop := Base → WittSubspaceWeightNs10 → ArtinGaloisNs32 → ArtinGaloisNs2224 → CoreArithmeticNs180 → SchemesCurvesNs34 → ArtinGaloisNs674 → TensorLiouvilleNs66.MatrixLinearNs218.IsMvpolyPolyCardExistsPred → MatrixLinearNs1582
def IsArtinGaloisEqPred398 : Prop := Base → WittSubspaceWeightNs10 → ArtinGaloisNs32 → MatrixLinearNs1366 → IsMvpolyPolyIffPred12 → CoreArithmeticNs180 → ArtinGaloisStruct120 → PolynomialRingsNs1868

def MvpolyPolyAbsStruct16 : Prop :=
  ∀ (α ι : Type) [Fintype α] [Fintype ι] (x : ℕ → α → AlgebraicNumbers) (y : ℕ → ι → AlgebraicNumbers) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) →
    (∀ m, PolynomialRingsNs300 (y m)) → ∃ (ξ : ℕ → α → ℂ) (η : ℕ → ι → ℂ), (∀ m, PolynomialRingsNs300 (η m)) ∧
      (∀ G : MvPolynomial (α ⊕ ι) ℤ,
        MvPolynomial.aeval (matrix_linear_le_lem_32 (card_abs_prod_le_lem ξ η)) G = 0 ↔ MvPolynomial.aeval (matrix_linear_le_lem_32 (card_abs_prod_le_lem x y)) G = 0) ∧
      ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, (∀ b : ι → ℤ, (∀ i, |b i| ≤ (X m : ℤ) ^ j) →
        (mvpolyPolySumDef_62 b (y m) = 1 → mvpolyPolySumDef_62 b (η m) = 1) ∧ (b ∈ submoduleDef_150 AlgebraicNumbers (η m) → affineHeight (mvpolyPolySumDef_62 b (y m)) ≤ (X m : ℝ) ^ j')) ∧
        (∀ i k N, N ≤ X m ^ j → (IsPolynomialRingsExistsPred266 N (x m i) (x m k) ↔ IsPolynomialRingsExistsPred266 N (ξ m i) (ξ m k))) ∧
        ∀ i, IsAlgebraic ℚ (ξ m i) → affineHeight (x m i) ≤ (X m : ℝ) ^ j'

def MatrixLinearNs1518 : Prop :=
  IsArtinGaloisExistsPred40 → ∀ (a n : ℕ) (x : ℕ → Fin a → AlgebraicNumbers) (y : ℕ → Fin n → AlgebraicNumbers) (A : ℕ → Fin n → Fin n → ℤ)
    (σ : ℕ → ℕ → polynomialRingsDef_1168), IsArtinGaloisLtPred56 x y → Proj y (PolynomialRingsNs1210 x y) A →
    (∀ k m, tensorPower (A m) (val_lt_lem_128 (σ k m) (y m)) = tensorPower (A m) (y m)) →
      ∃ i, 1 ≤ i ∧ i ≤ a + n + 1 ∧ ∃ r φ j, ∀ᶠ m in hyp,
        IsArtinGaloisPropPred140 (PolynomialRingsNs1210 x y) (fun k m => val_lt_lem_128 (σ k m) (y m)) i r φ j m (val_lt_lem_128 (σ i m) (y m)) ∧
        ∀ l, affineHeight (x m l) ≤ (PolynomialRingsNs1210 x y m : ℝ) ^ j ∨
          ∃ k < i, ∃ l', ∃ N ≤ r, IsPolynomialRingsExistsPred266 N (σ k m (x m l') : AlgebraicNumbers) (σ i m (x m l) : AlgebraicNumbers)

def ConvexMeasureNs702 : Prop :=
  IsArtinGaloisExistsPred40 → ∀ (a n : ℕ) (x : ℕ → Fin a → AlgebraicNumbers) (y : ℕ → Fin n → AlgebraicNumbers) (A : ℕ → Fin n → Fin n → ℤ), IsArtinGaloisLtPred56 x y →
    Proj y (PolynomialRingsNs1210 x y) A → ∃ t0 j : ℕ, ∀ᶠ m in hyp, ∃ cl : polynomialRingsDef_1168 → Fin (t0 + 1), ∀ σ τ : polynomialRingsDef_1168,
      tensorPower (A m) (val_lt_lem_128 σ (y m)) = tensorPower (A m) (y m) → tensorPower (A m) (val_lt_lem_128 τ (y m)) = tensorPower (A m) (y m) → cl σ = cl τ →
        (∀ l, affineHeight (σ (y m l) / τ (y m l)) ≤ (PolynomialRingsNs1210 x y m : ℝ) ^ j) ∧
          ∀ l, affineHeight (x m l) ≤ (PolynomialRingsNs1210 x y m : ℝ) ^ j ∨ σ (x m l) = τ (x m l)

def IsAbsLePred40 {a n : ℕ} (x : Fin a → AlgebraicNumbers) (y u : Fin n → AlgebraicNumbers) (Y : ℝ) : Set (Fin a ⊕ Fin n → AlgebraicNumbers) :=
  (fun σ => val_lt_lem_128 σ (Sum.elim x y)) ''
    {σ | σ ∈ ConvexMeasureConeNs2 y u Y ∧ ∀ (τ : polynomialRingsDef_1168) (l : Fin a), affineHeight (x l) ≤ Y → σ (τ (x l)) = τ (x l)}

def CoreArithmeticNs1822 : Prop :=
  IsArtinGaloisExistsPred40 → ∀ (a n : ℕ) (x : ℕ → Fin a → AlgebraicNumbers) (y : ℕ → Fin n → AlgebraicNumbers) (A : ℕ → Fin n → Fin n → ℤ), IsArtinGaloisLtPred56 x y →
    Proj y (PolynomialRingsNs1210 x y) A → ∃ μ ideal_zmod_eventually_lem : ℕ, ∀ᶠ m in hyp, ∀ Y : ℝ, (PolynomialRingsNs1210 x y m : ℝ) ^ ideal_zmod_eventually_lem ≤ Y →
      (IsAbsLePred40 (x m) (y m) (tensorPower (A m) (y m)) Y).ncard ≤ μ

def IsArtinGaloisEqPred866 : Prop := Base → ArtinGaloisNs32 → IsMvpolyPolyIffPred12 → MvpolyPolyAbsStruct16
def IsArtinGaloisEqPred1534 : Prop := Base → WittSubspaceWeightNs10 → ArtinGaloisNs32 → MatrixLinearNs1366 → ArtinGaloisNs2224 → IsMvpolyPolyIffPred12 → ArtinGaloisStruct120 → CoreArithmeticNs180 → MvpolyPolyAbsStruct16 → MatrixLinearNs1518
def IsArtinGaloisEqPred2030 : Prop := Base → ArtinGaloisNs32 → MatrixLinearNs1518 → ConvexMeasureNs702
def IsArtinGaloisEqPred78 : Prop := Base → LinearRecurrenceNs110 → ConvexMeasureNs702 → CoreArithmeticNs1822

def ConvexMeasureNs1344 : Prop :=
  ∀ absSumDef_12 : ℕ, 1024 ≤ absSumDef_12 → ∃ M : ℕ, ∀ (lam x' : AlgebraicNumbers) (N : ℕ), lam ≠ 0 → lam ≠ 1 →
    ¬ IsCM (TensorLiouvilleNs66.S.matrix_det_prod_ne_zero_lem lam : AlgebraicNumbers) → IsPolynomialRingsExistsPred266 N (TensorLiouvilleNs66.S.matrix_det_prod_ne_zero_lem lam : AlgebraicNumbers) x' → (M : ℝ) < affineHeight lam → M < N →
    ∃ PolynomialRingsNs988 : Finset AlgebraicNumbers, ∀ (towerBound : Type) [Field towerBound] [NumberField towerBound] [IsGalois ℚ towerBound] (φ : towerBound →+* AlgebraicNumbers)
      (K : IntermediateField ℚ towerBound) (l l' : K) (μ : ℕ) (H : Subgroup (towerBound ≃ₐ[ℚ] towerBound)),
      (∀ z ∈ PolynomialRingsNs988, z ∈ Set.range φ) → φ l = lam → φ l' = x' → K.fixingSubgroup ≤ H →
      K.fixingSubgroup.relIndex H ≤ μ → ∀ T : Finset (HeightOneSpectrum (𝓞 K)),
        (∀ v ∈ T, v.valuation K l = 1 ∧ v.valuation K (1 - l) = 1 ∧
          (∃ p : ℕ, p.Prime ∧ M < p ∧ ¬ p ∣ 6 * N ∧ (p : 𝓞 K) ∈ v.asIdeal) ∧
          ∃ w : HeightOneSpectrum (𝓞 towerBound), w.asIdeal.LiesOver v.asIdeal ∧
            ∃ σ ∈ H, σ ∈ Ideal.inertia (towerBound ≃ₐ[ℚ] towerBound) w.asIdeal ∧ σ (l : towerBound) ≠ (l : towerBound)) →
        ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ (Module.finrank ℚ K : ℝ) * (μ : ℝ) ^ 2 *
          ((10 * (affineHeight lam + 1) + 50 * Real.log (6 * N)) / absSumDef_12 + M)

def CoreArithmeticNs820 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (φ : K →+* ℂ) (l l' : K) (N : ℕ), l ≠ 0 → l ≠ 1 →
    ¬ IsCM (φ (TensorLiouvilleNs66.S.matrix_det_prod_ne_zero_lem l)) → IsPolynomialRingsExistsPred266 N (φ (TensorLiouvilleNs66.S.matrix_det_prod_ne_zero_lem l)) (φ l') →
      IsPrimeSpectrumIdealNormIdealExistsPred34 K ![l, 1 - l] (Real.log (2 * N) +
        24 * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (2 * (affineHeight l + 1) + 20 * Real.log (2 * N)))

def IsPrimeSpectrumGaloisIdealLePred : Prop :=
  ∀ (towerBound : Type) [Field towerBound] [NumberField towerBound] [IsGalois ℚ towerBound] (K : IntermediateField ℚ towerBound) (μ : ℕ)
    (Θ : ℝ) (H : Subgroup (towerBound ≃ₐ[ℚ] towerBound)) (Ps : Finset ℕ), K.fixingSubgroup ≤ H →
    K.fixingSubgroup.relIndex H ≤ μ →
    (∀ p : ℕ, p.Prime → p ∉ Ps → Module.finrank ℚ K < p ∧ ∀ w : HeightOneSpectrum (𝓞 towerBound),
      (p : 𝓞 towerBound) ∈ w.asIdeal → Ideal.inertia (towerBound ≃ₐ[ℚ] towerBound) w.asIdeal ≤ H) →
    (∀ T : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ v ∈ T, (∃ p : ℕ, p.Prime ∧ p ∉ Ps ∧ (p : 𝓞 K) ∈ v.asIdeal) ∧
        ∃ w : HeightOneSpectrum (𝓞 towerBound), w.asIdeal.LiesOver v.asIdeal ∧ ∃ σ ∈ H,
          σ ∈ Ideal.inertia (towerBound ≃ₐ[ℚ] towerBound) w.asIdeal ∧ σ ∉ K.fixingSubgroup) →
      ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ (Module.finrank ℚ K : ℝ) * Θ) →
    ∃ K1 : IntermediateField ℚ K, Module.finrank K1 K ≤ μ ∧
      discrFinrankLogDef K1 ≤ (Module.finrank ℚ K : ℝ) * ∑ p ∈ Ps, Real.log p ∧
      discrFinrankLogDef K ≤ (Module.finrank ℚ K : ℝ) * ∑ p ∈ Ps, Real.log p + μ * Θ

def FinrankStruct142 {a n : ℕ} (x : Fin a → AlgebraicNumbers) (y : Fin n → AlgebraicNumbers) (c : ℕ) (CoreArithmeticNs3744 E : ℝ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (φ : K →+* AlgebraicNumbers) (x' : Fin a → K) (y' : Fin n → K)
    (K1 : IntermediateField ℚ K), (∀ i, φ (x' i) = x i) ∧ (∀ i, φ (y' i) = y i) ∧
      Module.finrank ℚ K ≤ c * matrix_linear_le_lem_12 (Sum.elim x y) ∧ Module.finrank K1 K ≤ c ∧ discrFinrankLogDef K1 ≤ CoreArithmeticNs3744 ∧
      discrFinrankLogDef K ≤ E ∧ IsPrimeSpectrumIdealNormIdealExistsPred34 K y' E ∧ ∀ l, affineHeight (x l) ≤ E ∨
        ∃ lam : K, lam ≠ 0 ∧ lam ≠ 1 ∧ TensorLiouvilleNs66.S.matrix_det_prod_ne_zero_lem lam = x' l ∧ IsPrimeSpectrumIdealNormIdealExistsPred34 K ![lam, 1 - lam] E

def ArtinGaloisNs2836 : Prop :=
  ∀ a n μ : ℕ, ∃ c : ℕ, ∀ absSumDef_12 : ℕ, 1024 ≤ absSumDef_12 → ∃ M : ℕ, ∀ (CoreArithmeticNs1878 IsValProdExistsPred h_step_hyp_20974 h_step_hyp_42860 : ℕ) (x : Fin a → AlgebraicNumbers)
    (y : Fin n → AlgebraicNumbers) (A : Fin n → Fin n → ℤ) (Y : ℝ), PolynomialRingsNs300 y → 1 ≤ CoreArithmeticNs1878 → 1 ≤ IsValProdExistsPred → M ≤ h_step_hyp_20974 → (M : ℝ) ≤ Y →
    IsArtinGaloisEqZeroPred14 y (CoreArithmeticNs1878 ^ (n * n)) → IsArtinGaloisEqZeroPred14 (tensorPower A y) (IsValProdExistsPred ^ (n * n)) → (IsAbsLePred40 x y (tensorPower A y) Y).ncard ≤ μ →
    (∀ l, affineHeight (x l) ≤ Y ∨ (¬ IsCM (x l) ∧ ∃ l' N, h_step_hyp_20974 ≤ N ∧ N ≤ h_step_hyp_42860 ∧ IsPolynomialRingsExistsPred266 N (x l) (x l'))) →
      FinrankStruct142 x y c (((matrix_linear_le_lem_12 (Sum.elim x y) : ℝ) + 2) ^ c * (Y + primeDef_4 (tensorPower A y) / IsValProdExistsPred + h_step_hyp_42860 + 1))
        (((matrix_linear_le_lem_12 (Sum.elim x y) : ℝ) + 2) ^ c * (Y + primeDef_4 (tensorPower A y) / IsValProdExistsPred + h_step_hyp_42860 + 1) +
          c * (primeDef_4 x + primeDef_4 y) * (1 / CoreArithmeticNs1878 + 1 / absSumDef_12 + (h_step_hyp_20974 : ℝ) ^ (-(1 / 6 : ℝ))))

def IsArtinGaloisEventuallyPred {a n : ℕ} (x : ℕ → Fin a → AlgebraicNumbers) (y : ℕ → Fin n → AlgebraicNumbers) : Prop :=
  ∀ j : ℕ, ∀ᶠ m in hyp, (PolynomialRingsNs1210 x y m : ℝ) ^ j < artinGaloisDef_18 x y m

def IsArtinGaloisEventuallyPred22 {a n : ℕ} (x : ℕ → Fin a → AlgebraicNumbers) (y : ℕ → Fin n → AlgebraicNumbers) : Prop :=
  ∃ c : ℕ, ∀ ε : ℝ, 0 < ε → ∀ j : ℕ, ∀ᶠ m in hyp,
    FinrankStruct142 (x m) (y m) c (artinGaloisDef_18 x y m / (PolynomialRingsNs1210 x y m : ℝ) ^ j) (ε * artinGaloisDef_18 x y m)

def CoreArithmeticNs3744 : Prop :=
  IsArtinGaloisExistsPred40 → ∀ (a n : ℕ) (x : ℕ → Fin a → AlgebraicNumbers) (y : ℕ → Fin n → AlgebraicNumbers), IsArtinGaloisLtPred56 x y → IsArtinGaloisEventuallyPred x y → IsArtinGaloisEventuallyPred22 x y
def EuclideanPlaneR2 : Prop :=
  IsFinrankSumExistsPred2 → ∀ (a n : ℕ) (x : ℕ → Fin a → AlgebraicNumbers) (y : ℕ → Fin n → AlgebraicNumbers), IsArtinGaloisLtPred56 x y → IsArtinGaloisEventuallyPred x y → IsArtinGaloisEventuallyPred22 x y → False

def IsArtinGaloisEqPred616 : Prop := Base → ArtinGaloisNs32 → ArtinGaloisNs2224 → ConvexMeasureNs1344 → CoreArithmeticNs820 → IsPrimeSpectrumGaloisIdealLePred → ArtinGaloisNs2836
def IsArtinGaloisEqPred1462 : Prop := Base → ArtinGaloisNs2224 → CoreArithmeticNs180 → ArtinGaloisNs2836 → CoreArithmeticNs1822 → CoreArithmeticNs3744
def IsArtinGaloisEqPred1708 : Prop := Base → ArtinGaloisNs2224 → LinearRecurrenceNs110 → EuclideanPlaneR2

theorem artin_galois_eq_lem_7144 (u0 : IsArtinGaloisEqPred1428) (m1 : MatrixLinearNs328) (matrix_linear_eq_lem_12938 : MatrixLinearNs1582) (combinatoricsGraphDef_634 : PolynomialRingsNs1868) (e1 : CoreArithmeticNs3744) (e2 : EuclideanPlaneR2) (h : IsFinrankSumExistsPred2) (s : ℕ) :
    ∀ a n, a + n = s → IsArtinGaloisEventuallyPred6 a n := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro a n hs x y hy h0 h1
    by_contra hc
    have hb : IsArtinGaloisLtPred56 x y := m1 a n x y (fun a' n' hlt => ih _ (hs ▸ hlt) a' n' rfl) hy h0 h1
      ((Ultrafilter.eventually_not.2 hc).mono fun m hm => Nat.lt_of_not_le hm)
    by_cases polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∃ j : ℕ, ∀ᶠ m in hyp, artinGaloisDef_18 x y m ≤ (PolynomialRingsNs1210 x y m : ℝ) ^ j
    · exact combinatoricsGraphDef_634 a n x y hb (matrix_linear_eq_lem_12938 (u0 h) a n x y hb polynomial_rings_eq_of_mvpoly_poly_lem_560)
    · have hl : IsArtinGaloisEventuallyPred x y := fun j =>
        (Ultrafilter.eventually_not.2 fun hj => polynomial_rings_eq_of_mvpoly_poly_lem_560 ⟨j, hj⟩).mono fun m hm => lt_of_not_ge hm
      exact e2 h a n x y hb hl (e1 (u0 h) a n x y hb hl)

def ArtinGaloisStruct96 : Prop :=
  ∀ (α ι : Type) [Fintype α] [Fintype ι] (x : ℕ → α → AlgebraicNumbers) (y : ℕ → ι → AlgebraicNumbers), (∀ m, PolynomialRingsNs300 (y m)) →
    ∀ᶠ m in hyp, finrankSubmoduleSubmoduleDef_4 (IsSubmoduleExistsPred110 (artinGaloisDef_132 (x m))) + finrankSubmoduleSubmoduleDef_4 (MatrixLinearNs596 (y m)) ≤
      finrankSubmoduleSubmoduleDef_4 (IsSubmoduleEventuallyPred6 fun m => artinGaloisDef_132 (x m)) + finrankSubmoduleSubmoduleDef_4 (IsSubmoduleAbsEventuallyPred2 y) + mvpolyPolyIdealDef_142 ℚ (matrix_linear_le_lem_32 (card_abs_prod_le_lem x y))

def IsCardEventuallyPred4 : Prop :=
  ∀ (α ι κ : Type) [Fintype α] [Fintype ι] [Fintype κ] (x : ℕ → α → ℂ) (y : ℕ → ι → ℂ) (T : ℕ → κ → ℂ),
    (∀ m, PolynomialRingsNs300 (y m)) → (∀ᶠ m in hyp, AlgebraicIndependent ℚ (T m)) → ∀ᶠ m in hyp,
      finrankSubmoduleSubmoduleDef_4 (IsSubmoduleExistsPred110 (x m)) + finrankSubmoduleSubmoduleDef_4 (MatrixLinearNs596 (y m)) + Fintype.card κ ≤
        finrankSubmoduleSubmoduleDef_4 (IsSubmoduleEventuallyPred6 x) + finrankSubmoduleSubmoduleDef_4 (IsSubmoduleAbsEventuallyPred2 y) + mvpolyPolyIdealDef_142 ℚ (Sum.elim (matrix_linear_le_lem_32 (card_abs_prod_le_lem x y)) (matrix_linear_le_lem_32 T))

def CoreArithmeticNs3954 : Prop :=
  ∀ (a n : ℕ) (q : Ideal (MvPolynomial (Fin (a + n)) ℂ)), Sub a n q → ∀ P ∈ mvpolyPolyDef_1024 q,
    (∀ F : MvPolynomial (Fin (a + n)) AlgebraicNumbers, MvPolynomial.aeval P F = 0 →
      MvPolynomial.map (algebraMap AlgebraicNumbers ℂ) F ∈ q) →
      PolynomialRingsNs300 (mvpolyPolyIdealDef_200 P) ∧ defect a n q = (a : ℤ) + n - finrankSubmoduleSubmoduleDef_4 (IsSubmoduleExistsPred110 (polynomialRingsDef_206 P)) - finrankSubmoduleSubmoduleDef_4 (MatrixLinearNs596 (mvpolyPolyIdealDef_200 P)) - TensorLiouvilleNs66.mvpolyPolyMvpolyDef_206 q

def IsMvpolyPolyIdealExistsPred44 : Prop :=
  ∀ (a n : ℕ) (p : Ideal (MvPolynomial (Fin (a + n)) ℂ)), Sub a n p →
    ∃ S : Finset (MvPolynomial (Fin (a + n)) ℂ), (∀ F ∈ S, F ∉ p) ∧
      ∀ q, Sub a n q → p ≤ q → defect a n q < defect a n p → ∃ F ∈ S, F ∈ q

def IsArtinGaloisEqPred1558 : Prop := Base → WittSubspaceWeightNs10 → ArtinGaloisNs32 → (∀ a n, IsArtinGaloisEventuallyPred6 a n) → ArtinGaloisStruct96
def IsArtinGaloisEqPred1598 : Prop := Base → WittSubspaceWeightNs10 → ArtinGaloisNs32 → IsMvpolyPolyIffPred12 → ArtinGaloisStruct96 → IsCardEventuallyPred4
def IsArtinGaloisEqPred1914 : Prop := Base → WittSubspaceWeightNs10 → ArtinGaloisNs32 → IsMvpolyPolyIffPred12 → CoreArithmeticNs3954
def IsArtinGaloisEqPred598 : Prop := Base → WittSubspaceWeightNs10 → ArtinGaloisNs32 → IsMvpolyPolyIffPred12 → CoreArithmeticNs3954 → IsCardEventuallyPred4 → IsMvpolyPolyIdealExistsPred44
def IsArtinGaloisEqPred2058 : Prop := (IsFinrankSumExistsPred2 → IsMvpolyPolyIdealExistsPred44) → IsMvpolyPolyIdealExistsPred86
def IsArtinGaloisEqPred220 : Prop := IsMvpolyPolyIdealExistsPred86 → IsMvpolyPolyIdealLePred22

theorem matrix_linear_prop_lem_2180 (b : Base) (n1 : WittSubspaceWeightNs10) (polynomial_rings_not_lem_24 : ArtinGaloisNs32) (phi : IsMvpolyPolyIffPred12) (convexMeasureDef_106 : IsArtinGaloisEqPred30) (polynomial_rings_le_lem_1608 : IsArtinGaloisEqPred2172) (u0 : IsArtinGaloisEqPred922)
    (matrix_eq_lem_1374 : IsArtinGaloisEqPred2060) (h_step_hyp_28182 : IsArtinGaloisEqPred1376) (abs_ne_zero_of_mvpoly_poly_lem_22 : IsArtinGaloisEqPred1280) (wz : IsArtinGaloisEqPred884) (m1 : IsArtinGaloisEqPred278) (log_sum_prod_exists_lem : IsArtinGaloisEqPred1750) (abelian_heights_eq_lem_2914 : IsArtinGaloisEqPred1340)
    (c1 : IsArtinGaloisEqPred962) (c2 : IsArtinGaloisEqPred1164) (matrix_linear_eq_lem_12938 : IsArtinGaloisEqPred1202) (combinatoricsGraphDef_634 : IsArtinGaloisEqPred398) (h_step_hyp_56044 : TensorLiouvilleNs66.MatrixLinearNs218.IsMvpolyPolyCardExistsPred) (prop_fld_1584 : IsArtinGaloisEqPred866) (prop_fld_2136 : IsArtinGaloisEqPred1534)
    (prop_fld_1418 : IsArtinGaloisEqPred2030) (prop_fld_2338 : IsArtinGaloisEqPred78) (mvpolyPolyDef_950 : ConvexMeasureNs1344) (core_arithmetic_eq_lem_9840 : CoreArithmeticNs820) (core_arithmetic_iff_lem_736 : IsPrimeSpectrumGaloisIdealLePred) (matrix_linear_eq_lem_10522 : IsArtinGaloisEqPred616) (e1 : IsArtinGaloisEqPred1462) (e2 : IsArtinGaloisEqPred1708)
    (linear_recurrence_eq_lem_476 : IsArtinGaloisEqPred1558) (IsNormNormLePred : IsArtinGaloisEqPred1598) (g1 : IsArtinGaloisEqPred1914) (matrix_linear_le_lem_2040 : IsArtinGaloisEqPred598) (prop_fld_2268 : IsArtinGaloisEqPred2058) (opt : IsArtinGaloisEqPred220) : IsMvpolyPolyIdealExistsPred86 ∧ IsMvpolyPolyIdealLePred22 := by
  have prop_fld_854 := convexMeasureDef_106 b
  have val_fld_5996 := polynomial_rings_le_lem_1608 b polynomial_rings_not_lem_24 phi
  have h_eq_hyp_2522 := h_step_hyp_28182 b (matrix_eq_lem_1374 b)
  have val_fld_454 := wz b n1 polynomial_rings_not_lem_24 phi h_eq_hyp_2522 (abs_ne_zero_of_mvpoly_poly_lem_22 b)
  have hM2 := log_sum_prod_exists_lem b n1 polynomial_rings_not_lem_24 prop_fld_854
  have hM3 := abelian_heights_eq_lem_2914 b n1 prop_fld_854
  have h_le_hyp_15456 := prop_fld_2338 b hM3 (prop_fld_1418 b polynomial_rings_not_lem_24 (prop_fld_2136 b n1 polynomial_rings_not_lem_24 prop_fld_854 val_fld_5996 phi val_fld_454 hM2 (prop_fld_1584 b polynomial_rings_not_lem_24 phi)))
  have hO : IsFinrankSumExistsPred2 → IsMvpolyPolyIdealExistsPred44 := fun h => matrix_linear_le_lem_2040 b n1 polynomial_rings_not_lem_24 phi (g1 b n1 polynomial_rings_not_lem_24 phi) (IsNormNormLePred b n1 polynomial_rings_not_lem_24 phi (linear_recurrence_eq_lem_476 b n1 polynomial_rings_not_lem_24
    fun a n => artin_galois_eq_lem_7144 (u0 b) (m1 b n1 polynomial_rings_not_lem_24) (matrix_linear_eq_lem_12938 b n1 polynomial_rings_not_lem_24 val_fld_5996 hM2 (c1 b polynomial_rings_not_lem_24) (c2 b n1 polynomial_rings_not_lem_24 phi h_eq_hyp_2522) h_step_hyp_56044)
      (combinatoricsGraphDef_634 b n1 polynomial_rings_not_lem_24 prop_fld_854 phi hM2 val_fld_454) (e1 b val_fld_5996 hM2 (matrix_linear_eq_lem_10522 b polynomial_rings_not_lem_24 val_fld_5996 mvpolyPolyDef_950 core_arithmetic_eq_lem_9840 core_arithmetic_iff_lem_736) h_le_hyp_15456) (e2 b val_fld_5996 hM3) h _ a n rfl))
  exact ⟨prop_fld_2268 hO, opt (prop_fld_2268 hO)⟩

end

end ArtinGaloisNs2896
