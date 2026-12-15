import Proofs.CoreArithmetic.CoreArithmeticNs42ConvexMeasureNs1988Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs42
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

def IsExpSumEqPred : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_52) (z : σ → ℝ) (π : ℝ),
    ConvexMeasureNs2086 Z z π → ConvexMeasureNs1988 S Z (π + ∑ α, 2 * Real.exp (n * S.artinGaloisDef_1300 - z α)) 0

def IsExpAbsNeZeroPred : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_52) (p m : ℝ) (α γ : σ) (β χ : ℤ) (T : ℝ),
    ConvexMeasureNs1988 S Z p m → α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T → ConvexMeasureNs1988 S (convexMeasureDef_476 Z α γ β χ) p (m + 2 * T)

def IsMatrixSurjSumEqPred : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → convexMeasureDef_52) (p m m' : ℝ) (M : Matrix τ σ ℤ),
    ConvexMeasureNs1988 S Z p m → S.ConvexMeasureNs2124 m' (fun P => Function.Surjective
            (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVec) →
    ConvexMeasureNs1988 S (fun β ω => ∑ α, M β α * Z α ω) p (m + m')

def HeightTransfer : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) (y y' : A.M.F), S.AbelianHeightsNs112 y → S.AbelianHeightsNs112 y' →
    S.ConvexMeasureNs2124 S.coreArithmeticDef_1400 fun P => A.suppSumDef P y y' ≤ S.η ∧
      dist (A.primeDef_126 P (y ⊞₂ y')) (A.primeDef_126 P y ⊞₂ A.primeDef_126 P y') ≤ S.mvpoly_poly_eq_lem_4 ∧
      dist y y' ≤ dist (A.primeDef_126 P y) (A.primeDef_126 P y') + S.mvpoly_poly_eq_lem_4 ∧
      tensorLiouvilleDef_126 (A.primeDef_126 P y) (A.primeDef_126 P y') ≤ tensorLiouvilleDef_126 y y' + S.mvpoly_poly_eq_lem_4 ^ 2 / 2

def ConvexMeasureNs2066 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ →
      convexMeasureDef_52) (P : Nat.Primes) (E E' : σ → towerBound → ZMod ((P : ℕ) ^ n)) (p p' : ℝ) (a : σ × Fin n → ℝ≥0),
    P ∈ S.W → IsZmodZmodExistsPred4 ((P : ℕ) ^ n) Z E p → IsZmodZmodExistsPred4 ((P : ℕ) ^ n) Z E' p' → p + p' ≤ 1 / 2 →
    dist (S.ζ P E a) (S.ζ P E' a) ≤ (∑ x, (a x : ℝ)) * S.coreArithmeticDef_620 (p + p')

def IsPrimeZmodMemPred4 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (P : Nat.Primes) (E : σ → towerBound → ZMod ((P : ℕ) ^ n)) (a b : σ × Fin n → ℝ≥0),
    P ∈ S.W → MatrixLinearNs1134 (fun ω α => E α ω) →
    dist (S.ζ P E a) (S.ζ P E b) = tac_step_4 S a b ∧ norm_integral_eq_of_measurable_lem (S.ζ P E a) = tac_step_4 S a 0 ∧
      tensorLiouvilleDef_126 (S.ζ P E a) (S.ζ P E b) = polynomialRingsDef_1168 S (fun x => (a x : ℝ)) fun x => (b x : ℝ)

def IsAbsSumLePred36 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (a b : σ × Fin n → ℝ≥0),
    tac_step_4 S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2

def CoreArithmeticNs3760 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_52) (z : σ → ℝ) (π p : ℝ) (α : σ) (j : Fin n) (ξ : ℝ≥0),
    z α ∈ S.sizes → Sized2 (Z α) (z α) π → S.val_fld_44 + π + p ≤ 1 / 2 →
    ∃ y, A.ConvexMeasureReductionNs2 y ∧ ConvexMeasureNs2026.ConvexMeasureNs836 y (⌈(ξ : ℝ) * S.val_fld_2806⌉₊ + 1) ∧
      d.D y ≤ ξ * ((1 + S.hL) * ((j : ℕ) + 1) * S.κ * z α + S.galoisPrimeDef_2) ∧
      ∀ P ∈ S.W, ∀ E, IsZmodZmodExistsPred4 ((P : ℕ) ^ n) Z E p →
        dist (A.primeDef_126 P y) (S.ζ P E (Pi.single (α, j) ξ)) ≤ ξ * (S.eL + S.coreArithmeticDef_620 (S.val_fld_44 + π + p)) + 2

def CombinatoricsGraphNs660 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_52) (z : σ → ℝ) (π p : ℝ) (a : σ × Fin n → ℝ≥0) (r : ℕ),
    (∀ α, z α ∈ S.sizes ∧ Sized2 (Z α) (z α) π) → (∀ x, ⌈(a x : ℝ) * S.val_fld_2806⌉₊ + 1 ≤ r) →
    Fintype.card (σ × Fin n) * r ≤ S.CombinatoricsGraphNs470 → S.val_fld_44 + π + p ≤ 1 / 2 →
    ∃ y, A.ConvexMeasureReductionNs2 y ∧ ConvexMeasureNs2026.ConvexMeasureNs836 y (Fintype.card (σ × Fin n) * r) ∧ d.D y ≤ cardSumDef_10 S z a ∧
      MatrixLinearCommNs S Z a y ((∑ x, (a x : ℝ)) * (S.eL + S.coreArithmeticDef_620 (S.val_fld_44 + π + p)) + Fintype.card (σ × Fin n) *
          (2 + S.mvpoly_poly_eq_lem_4)) p
        (2 * cardSumDef_10 S z a / S.η)

def CoreArithmeticNs1802 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (a : σ × Fin n → ℝ≥0), IsConvexMeasureLePred124 S (fun P E => S.ζ P E a) ∧ IsConvexMeasureLePred124 S fun P E => S.ζ' P E a

def IsCoreArithmeticLePred224 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_52) (w : IsMvpolyPolyExistsPred66 A n σ) (y : A.M.F) (e p m : ℝ) (e' p' m' : ℝ), IsCoreArithmeticLePred354 S Z w y e p m → e ≤
          e' → p' ≤ p → m ≤ m' → IsCoreArithmeticLePred354 S Z w y e' p' m'

def IsCoreArithmeticEqPred2508 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_52) (w : IsMvpolyPolyExistsPred66 A n σ) (y : A.M.F) (e p m : ℝ), IsCoreArithmeticLePred354 S Z w y e p m →
          IsCoreArithmeticLePred354 S Z (fun P E => (w P E).matrix_linear_eq_lem_3254) y.matrix_linear_eq_lem_3254 e p m

def IsCoreArithmeticLePred142 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_52) (w : IsMvpolyPolyExistsPred66 A n σ) (y : A.M.F) (e p m : ℝ), IsCoreArithmeticLePred354 S Z w y e p m → IsConvexMeasureLePred124 S w →
          (∀ α, Loc (Z α)) →
    S.ConvexMeasureNs2124 m fun P => ∀ (g : SchemesCurvesNs400) E, IsZmodZmodExistsPred4 ((P : ℕ) ^ n) (convexMeasureDef_90 g Z) E p →
        dist (A.primeDef_126 P (g • y)) (w P E) ≤ e

def CoreArithmeticNs1238 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_52) (w : IsMvpolyPolyExistsPred66 A n σ) (y : A.M.F) (e p m : ℝ) (g : SchemesCurvesNs400), IsCoreArithmeticLePred354 S Z w y e p m →
          IsConvexMeasureLePred124 S w → (∀ α, Loc (Z α)) → IsCoreArithmeticLePred354 S (convexMeasureDef_90 g Z) w (g • y) e p m

def IsCoreArithmeticEqPred1230 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_52) (w : IsMvpolyPolyExistsPred66 A n σ) (y : A.M.F) (e p m : ℝ) (Z' : σ → convexMeasureDef_52) (π : ℝ),
          IsCoreArithmeticLePred354 S Z w y e p m → MatrixLinearNs2764 Z Z' π → IsCoreArithmeticLePred354 S Z' w y e (p - π) m

def IsCoreArithmeticLePred216 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_52) (w : IsMvpolyPolyExistsPred66 A n σ) (y : A.M.F) (e p m : ℝ) (y' : A.M.F) (e' : ℝ),
          IsCoreArithmeticLePred354 S Z w y e p m → dist y' y ≤ e' → IsCoreArithmeticLePred354 S Z w y' (e + e') p m

def IsCoreArithmeticLePred282 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ →
      convexMeasureDef_52) (w : IsMvpolyPolyExistsPred66 A n σ) (y : A.M.F) (e p m : ℝ) (w' : IsMvpolyPolyExistsPred66 A n σ) (e' : ℝ), IsCoreArithmeticLePred354 S Z w y e p m →
    (∀ P ∈ S.W, ∀ E, MatrixLinearNs1134 (fun ω α => E α ω) → dist (w P E) (w' P E) ≤ e') →
        IsCoreArithmeticLePred354 S Z w' y (e + e') p m

def CombinatoricsGraphNs162 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → convexMeasureDef_52) (Y : τ → convexMeasureDef_52) (v : IsMvpolyPolyExistsPred66 A n τ)
      (y : A.M.F) (e p m m' : ℝ)
    (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    IsCoreArithmeticLePred354 S Y v y e p m →
    S.ConvexMeasureNs2124 m' (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (Z α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Y β ω : ZMod ((P : ℕ) ^ n))) →
    IsCoreArithmeticLePred354 S Z (fun P E => v P fun β ω => Φ P (fun α => E α ω) β) y e p (m + m')

def CombinatoricsGraphNs714 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ →
      convexMeasureDef_52) (w : IsMvpolyPolyExistsPred66 A n σ) (y : A.M.F) (e p m : ℝ) (w' : IsMvpolyPolyExistsPred66 A n σ) (y' : A.M.F) (e' m' : ℝ),
    IsCoreArithmeticLePred354 S Z w y e p m → IsCoreArithmeticLePred354 S Z w' y' e' p m' → S.AbelianHeightsNs112 y → S.AbelianHeightsNs112 y' →
    IsCoreArithmeticLePred354 S Z (fun P E => w P E ⊞₂ w' P E) (y ⊞₂ y') (e + e' + S.mvpoly_poly_eq_lem_4) p (m + m' + S.coreArithmeticDef_1400)

def IsCardAbsExistsPred8 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ →
      convexMeasureDef_52) (w : IsMvpolyPolyExistsPred66 A n σ) (y : A.M.F) (e p m : ℝ) (w' : IsMvpolyPolyExistsPred66 A n σ) (y' : A.M.F) (e' m' m'' : ℝ),
    IsCoreArithmeticLePred354 S Z w y e p m → IsCoreArithmeticLePred354 S Z w' y' e' p m' → S.AbelianHeightsNs112 y → S.AbelianHeightsNs112 y' → ConvexMeasureNs1988 S Z p m'' →
    m + m' + m'' + S.coreArithmeticDef_1400 < S.W.card →
    ∃ P ∈ S.W, ∃ E, MatrixLinearNs1134 (fun ω α => E α ω) ∧ |dist y y' - dist (w P E) (w' P E)| ≤ e + e' + S.mvpoly_poly_eq_lem_4

def IsCoreArithmeticEqPred914 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_52) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    MatrixLinearCommNs S Z a y e p m → MatrixLinearCommNs S Z a y.matrix_linear_eq_lem_3254 e p m

def IsCoreArithmeticEqZeroPred44 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (i : τ ↪ σ) (Z : σ → convexMeasureDef_52) (a : σ × Fin n → ℝ≥0)
      (y : A.M.F) (e p m : ℝ),
    MatrixLinearCommNs S (Z ∘ i) (fun x => a (i x.1, x.2)) y e p m → (∀ x, x.1 ∉ Set.range i → a x = 0) →
        MatrixLinearCommNs S Z a y e p m

def IsExpAbsNeZeroPred6 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_52) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (α γ : σ) (β χ : ℤ) (T : ℝ),
    α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T →
        (∀ l, core_arithmetic_eq_of_matrix_lem_476 (fun j => a (α, j)) l ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => a (γ, j)) l) →
    (MatrixLinearCommNs S Z a y e p m → MatrixLinearCommNs S (convexMeasureDef_476 Z α γ β χ) a y e p (m + 2 * T)) ∧
      (MatrixLinearCommNs S (convexMeasureDef_476 Z α γ β χ) a y e p m → MatrixLinearCommNs S Z a y e p (m + 2 * T))

def IsExpAbsProdNeZeroPred : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_52) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (β : σ → ℤ) (T : ℝ),
    MatrixLinearCommNs S Z a y e p m → ∏ α, β α ≠ 0 → |((∏ α, β α : ℤ) : ℝ)| ≤ Real.exp T →
    MatrixLinearCommNs S (fun α ω => β α * Z α ω) a y e p (m + 2 * T)

def IsCoreArithmeticEqPred2218 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_52) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' : ℝ),
    MatrixLinearCommNs S Z a y e p m → MatrixLinearCommNs S Z b y' e' p m' → S.AbelianHeightsNs112 y → S.AbelianHeightsNs112 y' →
    MatrixLinearCommNs S Z (a + b) (y ⊞₂ y') (e + e' + S.mvpoly_poly_eq_lem_4) p (m + m' + S.coreArithmeticDef_1400)

def IsCoreArithmeticEqPred430 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_52) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (ξ : ℝ≥0),
    MatrixLinearCommNs S Z a y e p m → MatrixLinearCommNs S Z (ξ • a) (ξ • y) (ξ * e) p m

def IsCardAbsLePred6 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_52) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    MatrixLinearCommNs S Z a y e p m → MatrixLinearCommNs S Z b y' e' p m' → S.AbelianHeightsNs112 y → S.AbelianHeightsNs112 y' → ConvexMeasureNs1988 S Z p m'' →
    m + m' + m'' + S.coreArithmeticDef_1400 < S.W.card →
    |dist y y' - tac_step_4 S a b| ≤ e + e' + S.mvpoly_poly_eq_lem_4 ∧
      |tensorLiouvilleDef_126 y y' - polynomialRingsDef_1168 S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤
               e * tac_step_4 S b 0 + e' * norm_integral_eq_of_measurable_lem y + S.mvpoly_poly_eq_lem_4 ^ 2 / 2

def CoreArithmeticNs794 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_52) (w : IsMvpolyPolyExistsPred66 A n σ) (y : A.M.F) (e p m : ℝ) (f : A.M.F → A.M.F)
      (IsCombinatoricsGraphLePred42 : ∀ P : Nat.Primes, (A.res P).M.F → (A.res P).M.F),
    (∀ P ∈ S.W, LipschitzWith 1 (IsCombinatoricsGraphLePred42 P)) → (∀ P ∈ S.W, ∀ x, A.primeDef_126 P (f x) = IsCombinatoricsGraphLePred42 P (A.primeDef_126 P x)) →
    IsCoreArithmeticLePred354 S Z w y e p m → IsCoreArithmeticLePred354 S Z (fun P E => IsCombinatoricsGraphLePred42 P (w P E)) (f y) e p m

def CoreArithmeticNs3472 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_52) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    MatrixLinearCommNs S Z a y e p m → MatrixLinearCommNs S Z b y' e' p m' → S.AbelianHeightsNs112 y → S.AbelianHeightsNs112 y' → ConvexMeasureNs1988 S Z p m'' →
    m + m' + m'' + S.coreArithmeticDef_1400 < S.W.card →
    |tensorLiouvilleDef_126 y.matrix_linear_eq_lem_3254 y'.matrix_linear_eq_lem_3254 - polynomialRingsDef_1168 S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤
             e * tac_step_4 S b 0 + e' * norm_integral_eq_of_measurable_lem y + S.mvpoly_poly_eq_lem_4 ^ 2 / 2 + e * e'

def IsCardAbsLePred8 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_52) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m m'' : ℝ),
    MatrixLinearCommNs S Z a y e p m → ConvexMeasureNs1988 S Z p m'' → m + m'' < S.W.card →
    |norm_integral_eq_of_measurable_lem y - tac_step_4 S a 0| ≤ e ∧ |norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 - tac_step_4 S a 0| ≤ e ∧ |y.integrable_integral_eq_of_tendsto_lem| ≤ e

def IsSumEqPred22 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_52) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    MatrixLinearCommNs S Z a y e p m → IsCoreArithmeticLePred354 S Z (fun P E => S.ζ' P E a) y (e + S.zmodDef_180 * ∑ x, (a x : ℝ)) p m

def IsCoreArithmeticEqPred3042 : Prop :=
  ∀ {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) (y : A.M.F) (R : ℕ) (g : SchemesCurvesNs400), A.ConvexMeasureReductionNs2 y → ConvexMeasureNs2026.ConvexMeasureNs836 y R →
    A.ConvexMeasureReductionNs2 (g • y) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (g • y) R ∧ d.D (g • y) = d.D y

def IsCoreArithmeticLePred218 : Prop :=
  ∀ {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) (y : A.M.F) (R k : ℕ), A.ConvexMeasureReductionNs2 y → ConvexMeasureNs2026.ConvexMeasureNs836 y R →
    A.ConvexMeasureReductionNs2 ((k : ℝ≥0) • y) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 ((k : ℝ≥0) • y) (k * R) ∧ d.D ((k : ℝ≥0) • y) ≤ k * d.D y

def IsCoreArithmeticEqPred1736 : Prop :=
  IsExpSumEqPred ∧ IsExpAbsNeZeroPred ∧ IsMatrixSurjSumEqPred ∧ HeightTransfer ∧ ConvexMeasureNs2066 ∧ IsPrimeZmodMemPred4 ∧ IsAbsSumLePred36 ∧ CoreArithmeticNs3760 ∧ CombinatoricsGraphNs660 ∧ CoreArithmeticNs1802 ∧
  IsCoreArithmeticLePred224 ∧ IsCoreArithmeticEqPred2508 ∧ IsCoreArithmeticLePred142 ∧ CoreArithmeticNs1238 ∧ IsCoreArithmeticEqPred1230 ∧ IsCoreArithmeticLePred216 ∧ IsCoreArithmeticLePred282 ∧ CombinatoricsGraphNs162 ∧ CombinatoricsGraphNs714 ∧
      IsCardAbsExistsPred8 ∧
  IsCoreArithmeticEqPred914 ∧ IsCoreArithmeticEqZeroPred44 ∧ IsExpAbsNeZeroPred6 ∧ IsExpAbsProdNeZeroPred ∧ IsCoreArithmeticEqPred2218 ∧ IsCoreArithmeticEqPred430 ∧ IsCardAbsLePred6 ∧ IsCardAbsLePred8 ∧ IsSumEqPred22 ∧
      CoreArithmeticNs794 ∧ CoreArithmeticNs3472 ∧ IsCoreArithmeticEqPred3042 ∧ IsCoreArithmeticLePred218

def IsCardLePred128 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (b C : ℕ) (J t : ℝ) (Z : σ → convexMeasureDef_52) (z : σ → ℝ) (π : ℝ),
    CombinatoricsGraphNs S b J t → ContainsSpecialLinear n b C S.c₀ J t → ConvexMeasureNs2086 Z z π → (∀ α, t ^ 2 ≤ z α) → (Fintype.card σ : ℝ) ≤ J →
    ConvexMeasureNs1988 S Z (π + J⁻¹) 0

def IsCardSumExistsPred : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (b C : ℕ) (J t : ℝ) (Z : σ → convexMeasureDef_52) (z : σ → ℝ) (π : ℝ) (a : σ × Fin n → ℝ≥0),
    CombinatoricsGraphNs S b J t → ContainsSpecialLinear n b C S.c₀ J t → (∀ α, z α ∈ S.sizes ∧ Sized2 (Z α) (z α) π) → π ≤
            J ^ (-1 / 2 : ℝ) →
    ((Fintype.card σ : ℝ) * n ≤ t ^ 7) → ∑ x, (a x : ℝ) ≤ t ^ 3 →
    ∃ y, A.ConvexMeasureReductionNs2 y ∧ ConvexMeasureNs2026.ConvexMeasureNs836 y ⌊t ^ (b + 16)⌋₊ ∧ S.AbelianHeightsNs112 y ∧
      d.D y ≤ (1 + 3 / √(t)) * ∑ α, mass_2 n S.κ (fun j => a (α, j)) * z α +
          (S.lam : ℝ) ^ 2 * J / t ^ 13 ∧
      MatrixLinearCommNs S Z a y (S.lam * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + ∑ x, (a x : ℝ)) / t ^ 4))
        (J ^ (-1 / 3 : ℝ)) (J ^ 5)

def IsCoreArithmeticEqPred426 : Prop := IsCardLePred128 ∧ IsCardSumExistsPred

end Arithmetic2.E.CoreArithmeticNs42
