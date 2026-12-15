import Proofs.WittSubspace.WittSubspaceNs2MvpolyPolyNe
import Proofs.ArtinGalois.ValMatrixLinearLe

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module CoreArithmeticNs3662 NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

def IsMatrixLinearPropPred22 (p : ∀ (F K : Type) [Field F] [NumberField F] [Algebra F ArtinGaloisStruct462] [Field K] [Algebra ArtinGaloisStruct462 K] (n : ℕ),
    Plane F K n → Prop) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Algebra F ArtinGaloisStruct462] [Field K] [Algebra ArtinGaloisStruct462 K]
  [MatrixLinearNs232 ArtinGaloisStruct462 K] (n : ℕ) (C : Plane F K n), p F K n C

def MatrixLinearStruct136 (p : ∀ (K : Type) [Field K] [Algebra ArtinGaloisStruct462 K] (_ : Frame ArtinGaloisStruct462 K) (s : ℕ), (Fin s → ArtinGaloisStruct462) → Prop) : Prop :=
  ∀ (K : Type) [Field K] [Algebra ArtinGaloisStruct462 K] [MatrixLinearNs232 ArtinGaloisStruct462 K] (X : Frame ArtinGaloisStruct462 K) (s : ℕ) (b : Fin s → ArtinGaloisStruct462),
    MatrixLinearNs118 X b → p K X s b

section

variable {F K : Type} [Field F] [Algebra F ArtinGaloisStruct462] [Field K] [Algebra ArtinGaloisStruct462 K] {n : ℕ} (C : Plane F K n)
  (β : Valuation ArtinGaloisStruct462 ℝ≥0) (X : Frame ArtinGaloisStruct462 K) {s : ℕ} (b : Fin s → ArtinGaloisStruct462) (W : Finset ℕ) {g : ℕ}
  (G : ∀ w, Fin (dim g w) → K)

structure MatrixLinearStruct222 (N : ℕ) : Prop where
  branch : MatrixLinearNs118 X b
  points : PointBounds F b
  rat : C.WittSubspaceNs42 F X.x
  le : deg_ne_lem X + s ≤ N

def AbelianHeightsNs112 : Prop := ∀ w ∈ W, ∀ j c, ∀ ρ > 0, ∀ μ, ArtinGaloisNs88 β X.x c ρ μ → μ (G w j) * ρ ^ w ≤ 1

def CoreArithmeticNs198 (ν : ℕ) : Prop := ∀ i, ∃ Z : Finset ℝ, ∀ ρ > 0, ρ ∉ Z → ∀ μ, ArtinGaloisNs88 β X.x (b i) ρ μ →
  (∀ w ∈ W, ∀ j j', μ (G w j * X.D (G w j') - G w j' * X.D (G w j)) * ρ ^ (2 * w + 1) < 1) ∧
    ∀ j : Fin (dim g 2), ν ≤ j → μ (G 2 j) * ρ ^ 2 < 1

structure CoreArithmeticNs3170 (ν : ℕ) : Prop where
  sum_ne_zero_of_abs_lem : ∀ w ∈ W, MatrixLinearExpansionNs (matrix_linear_le_lem_4 β) X b w (G w) 0
  low : AbelianHeightsNs112 β X W G
  thin : CoreArithmeticNs198 β X b W G ν

abbrev matrix_linear_eq_lem_120 (c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (w : ℕ) (i : Fin (dim g w)) : K :=
  ∑ j, up (c w i j) • G w j

variable (F) in
def CoreArithmeticNs236 [NumberField F] (N : ℕ) (B : ℝ) : Prop := ∃ κ : FinitePlace F → ℝ, 0 ≤ κ ∧
  (∀ S : Finset (FinitePlace F), ∑ l ∈ S, κ l ≤ B) ∧ ∀ l : FinitePlace F, l N.factorial = 1 →
    ∃ (v : AbsoluteValue ArtinGaloisStruct462 ℝ) (t : ℝ), IsNonarchimedean v ∧ 0 < t ∧ (∀ a : F, v (up a) = l a ^ t) ∧
      ∀ w ∈ W, MatrixLinearExpansionNs v X b w (G w) (t * κ l)

end

def IsLinIndepSumEqZeroPred : Prop := IsMatrixLinearPropPred22 fun F K _ _ _ _ _ _ C =>
  (∀ X : Frame ArtinGaloisStruct462 K, C.WittSubspaceNs42 F X.x → ∀ γ φ, C.ρ γ (X.D φ) = X.D (C.ρ γ φ)) ∧
  (∀ (r : ℕ) (e : Fin r → K) (a : Fin r → ArtinGaloisStruct462), LinearIndependent ArtinGaloisStruct462 e → (∀ i, C.WittSubspaceNs42 F (e i)) →
    C.WittSubspaceNs42 F (∑ i, a i • e i) → ∀ i, ArtinGaloisNs846 F (a i)) ∧
  ∀ (r : ℕ) (a : Fin r → ArtinGaloisStruct462) (ψ : Fin r → K), LinearIndependent F a → (∀ i, C.WittSubspaceNs42 F (ψ i)) →
    ∑ i, a i • ψ i = 0 → ∀ i, ψ i = 0
def IsMatrixLinearEqPred1898 : Prop := LinearRecurrenceNs64 → WittSubspaceNs188 → IsLinIndepSumEqZeroPred

def IsMatrixLinearEqPred770 : Prop := IsMatrixLinearPropPred22 fun F K _ _ _ _ _ _ C => ∀ (X : Frame ArtinGaloisStruct462 K) (s N : ℕ) (b : Fin s → ArtinGaloisStruct462),
  MatrixLinearStruct222 C X b N → C.WittSubspaceNs42 F (derivDef_8 X b) ∧ ∀ φ, C.WittSubspaceNs42 F φ → IsArtinGaloisEqPred242 X φ → ∀ γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462,
    (mvpoly_poly_eq_lem_4 X φ).map (γ : ArtinGaloisStruct462 →+* ArtinGaloisStruct462) = mvpoly_poly_eq_lem_4 X φ
def ArtinGaloisNs500 : Prop := Val.CoreArithmeticNs134 → IsMatrixLinearEqPred770

def IsMatrixLinearMemPred28 : Prop := IsMatrixLinearPropPred22 fun F K _ _ _ _ _ _ C => ∀ (X : Frame ArtinGaloisStruct462 K) (s N : ℕ) (b u : Fin s → ArtinGaloisStruct462),
  MatrixLinearStruct222 C X b N → (∀ (γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462) i j, γ (b i) = b j → γ (u i) = u j) →
    ∀ η ∈ X.R 2 0, C.WittSubspaceNs42 F η → ArtinGaloisNs846 F (mvpoly_poly_eq_lem_28 X b u η)
def CoreArithmeticNs2916 : Prop := WittSubspaceNs188 → Val.CoreArithmeticNs134 → IsMatrixLinearEqPred770 → IsMatrixLinearMemPred28

def IsContMatrixAbsExistsPred2 : Prop := ∀ (K : Type) [Field K] [Algebra ArtinGaloisStruct462 K] [MatrixLinearNs232 ArtinGaloisStruct462 K] (X : Frame ArtinGaloisStruct462 K),
  (∀ g w : ℕ, genus ArtinGaloisStruct462 K = g → 2 ≤ g → 2 ≤ w → finrank ArtinGaloisStruct462 (X.R w 0) = dim g w ∧ ∀ e : Fin (dim g w) → K,
    Submodule.span ArtinGaloisStruct462 (.range e) = X.R w 0 → LinearIndependent ArtinGaloisStruct462 e) ∧
  (∀ w i : ℕ, ∀ φ ∈ X.R w 0, φ ^ i ∈ X.R (w * i : ℕ) 0) ∧
  ∀ Y : Frame ArtinGaloisStruct462 K, Y.D X.x ≠ 0 ∧ (∀ u, Y.D u = Y.D X.x * X.D u) ∧ ∀ w : ℕ,
    (∀ φ, φ ∈ X.R w 0 ↔ φ * Y.D X.x ^ w ∈ Y.R w 0) ∧ (∀ A φ, IsFinPlaceExistsPred6 X A w φ → IsFinPlaceExistsPred6 Y A w (φ * Y.D X.x ^ w)) ∧
    ∀ (r : ℕ) (e : Fin r → K), Submodule.span ArtinGaloisStruct462 (.range e) = X.R w 0 →
      Submodule.span ArtinGaloisStruct462 (.range fun j => e j * Y.D X.x ^ w) = Y.R w 0
def IsCoreArithmeticEqPred2368 : Prop := LinearRecurrenceNs64 → IsContMatrixAbsExistsPred2

def IsFinPlaceEqPred2 : Prop := IsMatrixLinearPropPred22 fun F K _ _ _ _ _ _ C => ∀ (X Y : Frame ArtinGaloisStruct462 K) (g ν : ℕ) (l : FinitePlace F),
  C.WittSubspaceNs42 F X.x → C.WittSubspaceNs42 F Y.x → IsSubmoduleSumFinPlaceIffPred C X g l ν → IsSubmoduleSumFinPlaceIffPred C Y g l ν
def IsMatrixLinearEqPred958 : Prop := IsLinIndepSumEqZeroPred → IsContMatrixAbsExistsPred2 → IsFinPlaceEqPred2

def IsSumEqZeroPred34 : Prop := ∀ (v : AbsoluteValue ArtinGaloisStruct462 ℝ) (e p : ℕ → ArtinGaloisStruct462) (n : ℕ) (z : ArtinGaloisStruct462) (t : ℝ), 0 ≤ t → e 0 = 1 →
  (∀ j : ℕ, j * e j = -∑ i ∈ Finset.range j, e i * p (j - i)) → ∑ j ∈ Finset.range (n + 1), e j * z ^ (n - j) = 0 →
  (∀ i < n, v (p (i + 1)) ≤ t ^ (i + 1)) →
    ((∀ j : ℕ, v j = j) → v z ≤ n * t) ∧ (IsNonarchimedean v → v n.factorial * v z ≤ t)
def IsMatrixLinearEqPred356 : Prop := IsSumEqZeroPred34

def IsSumProdExistsPred10 : Prop := MatrixLinearStruct136 fun K _ _ X _ b => ∀ w : ℕ, ∀ φ ∈ X.R w 0, ∀ Q : Place ArtinGaloisStruct462 K, Q.suppSumProdDef 0 X.x →
  Q.val X.x ∉ Set.range b → Q.suppSumProdDef 0 φ ∧ ∃ e : ℕ → ArtinGaloisStruct462, e 0 = 1 ∧
    (∀ j : ℕ, j * e j = -∑ i ∈ Finset.range j, e i * (mvpoly_poly_eq_lem_4 X ((φ * derivDef_8 X b ^ w) ^ (j - i))).eval (Q.val X.x)) ∧
    ∑ j ∈ Finset.range (deg_ne_lem X + 1), e j * (Q.val φ * (∏ i, (Q.val X.x - b i)) ^ w) ^ (deg_ne_lem X - j) = 0
def IsMatrixLinearEqPred338 : Prop := LinearRecurrenceNs64 → Val.CoreArithmeticNs134 → FinrankSumStruct → IsSumProdExistsPred10

def IsNatDegNormIntegralExistsPred : Prop := ∀ (N : ℕ) (α : ℝ), 0 ≤ α → ∃ A > (0 : ℝ), ∀ (p : ℂ[X]) (c : ℂ) (ρ : ℝ), p.natDegree ≤ N → 0 < ρ →
  ENNReal.ofReal (A * ‖p.eval c‖ ^ α * ρ ^ 2) ≤ ∫⁻ T in Metric.ball c ρ, ENNReal.ofReal (‖p.eval T‖ ^ α)
def IsMatrixLinearEqPred1988 : Prop := IsNatDegNormIntegralExistsPred

def IsMvpolyPolyGaloisExistsPred2 : Prop := ∀ N m : ℕ, 0 < m → ∃ A : ℝ, 0 ≤ A ∧ IsMatrixLinearPropPred22 fun _ K _ _ _ _ _ _ C => ∀ (X Y : Frame ArtinGaloisStruct462 K)
  (s : ℕ) (b : Fin s → ArtinGaloisStruct462) (σ : ArtinGaloisStruct462 →+* ℂ), MatrixLinearStruct222 C Y b N → ∀ φ ∈ X.R m 0, IsPolyNormIntegralLePred C X σ m φ →
    ∀ Q : Place ArtinGaloisStruct462 K, Q.suppSumProdDef 0 Y.x → ∀ ρ > (0 : ℝ), (∀ j, ρ ≤ ‖σ (Q.val Y.x - b j)‖) →
      ‖σ (Q.val (φ * Y.D X.x ^ m))‖ * ρ ^ m ≤ Real.exp A
def IsCoreArithmeticEqPred1446 : Prop := Val.CoreArithmeticNs134 → IsContMatrixAbsExistsPred2 → IsSumEqZeroPred34 → IsSumProdExistsPred10 → IsNatDegNormIntegralExistsPred → IsMvpolyPolyGaloisExistsPred2

def IsValLePred20 : Prop := MatrixLinearStruct136 fun K _ _ X _ _ => ∀ (v : AbsoluteValue ArtinGaloisStruct462 ℝ) (β : Valuation ArtinGaloisStruct462 ℝ≥0) (N : ℕ),
  ⇑v = matrix_linear_le_lem_4 β → deg_ne_lem X ≤ N → ∀ c, ∀ ρ > 0, ∀ μ, ArtinGaloisNs88 β X.x c ρ μ → IsArtinGaloisPropPred20 μ.valuationSubring v ∧
    (∀ a, μ (algebraMap ArtinGaloisStruct462 K a) = β a) ∧ ∀ (w : ℕ) (φ : K),
    (IsFinPlaceExistsPred6 X μ.valuationSubring w φ → v N.factorial ^ (N ^ 2 * w) * (μ φ * ρ ^ w) ≤ 1) ∧
    (IsFinPlaceExistsPred6 X μ.valuationSubring.nonunits w φ → v N.factorial ^ (N ^ 2 * w) * (μ φ * ρ ^ w) < 1)
def IsMatrixLinearEqPred1736 : Prop := Val.CoreArithmeticNs134 → IsValLePred20

def IsMvpolyPolyGaloisExistsPred : Prop := MatrixLinearStruct136 fun K _ _ X _ b => ∀ (v : AbsoluteValue ArtinGaloisStruct462 ℝ) (N m : ℕ), IsNonarchimedean v →
  deg_ne_lem X ≤ N → ∀ φ ∈ X.R m 0, (∀ V : ValuationSubring K, IsArtinGaloisPropPred20 V v → IsFinPlaceExistsPred6 X V m φ) → ∀ Q : Place ArtinGaloisStruct462 K, Q.suppSumProdDef 0 X.x → ∀ ρ > (0 : ℝ),
    (∀ j, ρ ≤ v (Q.val X.x - b j)) → v N.factorial ^ (N ^ 2 * m + 1) * (v (Q.val φ) * ρ ^ m) ≤ 1
def IsCoreArithmeticEqPred1466 : Prop := Val.CoreArithmeticNs134 → IsSumEqZeroPred34 → IsSumProdExistsPred10 → IsValLePred20 → IsMvpolyPolyGaloisExistsPred

def IsValAbsExistsPred8 : Prop := IsMatrixLinearPropPred22 fun F K _ _ _ _ _ _ C => ∀ (X : Frame ArtinGaloisStruct462 K) (s N : ℕ) (b : Fin s → ArtinGaloisStruct462)
  (β : Valuation ArtinGaloisStruct462 ℝ≥0) (p : ℕ) (T : Finset (Set K)) (i : Fin s), MatrixLinearStruct222 C X b N → p ≠ 0 → β p < 1 →
    {ρ | 0 < ρ ∧ ∃ μ, ArtinGaloisNs88 β X.x (b i) ρ μ ∧ {φ ∈ μ.valuationSubring | C.WittSubspaceNs42 F φ} ∈ T}.Finite
def IsMatrixLinearEqPred564 : Prop := Val.CoreArithmeticNs134 → IsMatrixLinearEqPred770 → IsValAbsExistsPred8

def MatrixLinearNs758 : Prop := MatrixLinearStruct136 fun K _ _ X _ _ => ∀ (β : Valuation ArtinGaloisStruct462 ℝ≥0) (N w : ℕ), deg_ne_lem X ≤ N →
  β N.factorial = 1 → ∀ c, ∀ ρ > 0, ∀ μ, ArtinGaloisNs88 β X.x c ρ μ → ∀ (θ φ ψ : K) (a a' : ArtinGaloisStruct462), θ ≠ 0 → μ θ * ρ ≤ 1 →
    μ (φ / θ ^ w) ≤ 1 → μ (ψ / θ ^ w) ≤ 1 → μ (φ / θ ^ w - algebraMap ArtinGaloisStruct462 K a) < 1 →
    μ (ψ / θ ^ w - algebraMap ArtinGaloisStruct462 K a') < 1 → μ (φ * X.D ψ - ψ * X.D φ) * ρ ^ (2 * w + 1) < 1
def IsMatrixLinearEqPred1798 : Prop := Val.CoreArithmeticNs134 → MatrixLinearNs758

def IsLinIndepSubmoduleSumExistsPred : Prop := MatrixLinearStruct136 fun K _ _ X _ b => ∀ (v : AbsoluteValue ArtinGaloisStruct462 ℝ) (β : Valuation ArtinGaloisStruct462 ℝ≥0)
  (N w r p : ℕ) (e : Fin r → K), ⇑v = matrix_linear_le_lem_4 β → deg_ne_lem X ≤ N → v N.factorial = 1 → p ≠ 0 → v p < 1 → 0 < w →
  LinearIndependent ArtinGaloisStruct462 e → Submodule.span ArtinGaloisStruct462 (.range e) = X.R w 0 →
  (∀ j c, ∀ ρ > 0, ∀ μ, ArtinGaloisNs88 β X.x c ρ μ → μ (e j) * ρ ^ w ≤ 1) →
  (∀ (a : Fin r → ArtinGaloisStruct462) (U : Finset K), (∀ j, v (a j) ≤ 1) → (∃ j, v (a j) = 1) → ∃ V, IsArtinGaloisPropPred20 V v ∧
    ∀ u ∈ U, (X.D u / u) ^ w / ∑ j, a j • e j ∈ V) → MatrixLinearExpansionNs v X b w e 0
def IsMatrixLinearEqPred820 : Prop := Val.CoreArithmeticNs134 → IsLinIndepSubmoduleSumExistsPred

def IsFinPlaceExistsPred : Prop := IsMatrixLinearPropPred22 fun F K _ _ _ _ _ _ C => ∀ (X : Frame ArtinGaloisStruct462 K) (s N g ν : ℕ) (b : Fin s → ArtinGaloisStruct462)
  (l : FinitePlace F) (W : Finset ℕ), MatrixLinearStruct222 C X b N → genus ArtinGaloisStruct462 K = g → 2 ≤ g → (∀ w ∈ W, 2 ≤ w) →
  l N.factorial = 1 → IsSubmoduleSumFinPlaceIffPred C X g l ν → ∃ G : ∀ w, Fin (dim g w) → K, (∀ w ∈ W, ∀ j, C.WittSubspaceNs42 F (G w j)) ∧
    ∀ v β, WittSubspaceWeightNs2 v l → ⇑v = matrix_linear_le_lem_4 β → CoreArithmeticNs3170 β X b W G ν
def CoreArithmeticNs1280 : Prop := WittSubspaceNs188 → IsContMatrixAbsExistsPred2 → IsValLePred20 → IsValAbsExistsPred8 → MatrixLinearNs758 → IsLinIndepSubmoduleSumExistsPred → IsFinPlaceExistsPred

def IsMatrixSumExistsPred18 : Prop := MatrixLinearStruct136 fun K _ _ X _ b => ∀ (β : Valuation ArtinGaloisStruct462 ℝ≥0) (W : Finset ℕ) (g ν : ℕ)
  (G G' : ∀ w, Fin (dim g w) → K), 2 ∈ W → CoreArithmeticNs3170 β X b W G ν → (∀ w ∈ W, ∃ A : Matrix (Fin (dim g w)) (Fin (dim g w)) ArtinGaloisStruct462,
    (∀ i j, β (A i j) < 1) ∧ ∀ i, G' w i = G w i + ∑ j, A i j • G w j) → CoreArithmeticNs3170 β X b W G' ν
def IsMatrixLinearEqPred808 : Prop := Val.CoreArithmeticNs134 → IsMatrixSumExistsPred18

def IsAbsLePred174 : Prop := MatrixLinearStruct136 fun K _ _ X _ b => ∀ (β : Valuation ArtinGaloisStruct462 ℝ≥0) (g ν n₀ n₁ : ℕ)
  (G : ∀ w, Fin (dim g w) → K) (q : ArtinGaloisStruct462), 0 < n₀ → Odd n₁ → β q < 1 → CoreArithmeticNs3170 β X b (convex_measure_le_of_zmod_lem n₀ n₁) G ν →
    ∀ η ∈ artin_galois_prop_of_mvpoly_poly_lem_6 (matrix_linear_le_lem_4 β) X n₀ n₁ G q ν, η ∈ X.R 2 0 ∧ ∀ i, {ρ | 0 < ρ ∧ 1 ≤ subsetLogPrice (matrix_linear_le_lem_4 β) X b 2 η (b i) ρ}.Finite
def IsMatrixLinearEqPred358 : Prop := Val.CoreArithmeticNs134 → IsContMatrixAbsExistsPred2 → IsAbsLePred174

def IsFinPlaceMemPred : Prop := IsMatrixLinearPropPred22 fun F K _ _ _ _ _ _ C => ∀ (X : Frame ArtinGaloisStruct462 K) (g ν n₀ n₁ : ℕ)
  (G : ∀ w, Fin (dim g w) → K) (q : F) (v : AbsoluteValue ArtinGaloisStruct462 ℝ) (l : FinitePlace F), C.WittSubspaceNs42 F X.x → WittSubspaceWeightNs2 v l →
  (∀ w ∈ convex_measure_le_of_zmod_lem n₀ n₁, ∀ j, C.WittSubspaceNs42 F (G w j)) → ∀ η ∈ artin_galois_prop_of_mvpoly_poly_lem_6 v X n₀ n₁ G (up q) ν,
    η ∈ polynomial_rings_mem_lem_2 (k := ArtinGaloisStruct462) v {η' ∈ artin_galois_prop_of_mvpoly_poly_lem_6 v X n₀ n₁ G (up q) ν | C.WittSubspaceNs42 F η'}
def IsMatrixLinearEqPred522 : Prop := WittSubspaceNs188 → IsLinIndepSumEqZeroPred → IsFinPlaceMemPred

def IsFinPlaceLogNeZeroPred : Prop := IsMatrixLinearPropPred22 fun F K _ _ _ _ _ _ C => ∀ (P : WittSubspaceNs14 F) (X : Frame ArtinGaloisStruct462 K) (s r N g ν n₀ n₁ : ℕ)
  (b : Fin s → ArtinGaloisStruct462) (u : Fin r → Fin s → ArtinGaloisStruct462) (η : ℝ) (G : ∀ w, Fin (dim g w) → K) (q : F)
  (v : AbsoluteValue ArtinGaloisStruct462 ℝ) (β : Valuation ArtinGaloisStruct462 ℝ≥0) (l : FinitePlace F), MatrixLinearStruct222 C X b N → MatrixLinearNs2602 F b u η →
  0 < n₀ → Odd n₁ → WittSubspaceWeightNs2 v l → ⇑v = matrix_linear_le_lem_4 β → q ≠ 0 → l q < 1 → (∀ w ∈ convex_measure_le_of_zmod_lem n₀ n₁, ∀ j, C.WittSubspaceNs42 F (G w j)) →
  CoreArithmeticNs3170 β X b (convex_measure_le_of_zmod_lem n₀ n₁) G ν → CoreArithmeticNs156 v X b n₀ n₁ G (up q) ν u 0 (Real.log (v (up (P.π l / P.p l))))
def CoreArithmeticNs3712 : Prop := Val.CoreArithmeticNs134 → CoreArithmeticEchelonNs4 → IsMatrixLinearMemPred28 → IsAbsLePred174 → IsFinPlaceMemPred → IsFinPlaceLogNeZeroPred

def IsFinPlaceMatrixExistsPred : Prop := IsMatrixLinearPropPred22 fun F K _ _ _ _ _ _ C => ∀ (X : Frame ArtinGaloisStruct462 K) (s N g ν : ℕ) (b : Fin s → ArtinGaloisStruct462)
  (l : FinitePlace F) (W : Finset ℕ) (e : ∀ w, Fin (dim g w) → K) (v₀ : AbsoluteValue ArtinGaloisStruct462 ℝ) (t κ : ℝ),
  MatrixLinearStruct222 C X b N → genus ArtinGaloisStruct462 K = g → 2 ≤ g → (∀ w ∈ W, 2 ≤ w) → 2 ∈ W → l N.factorial = 1 → IsSubmoduleSumFinPlaceIffPred C X g l ν →
  (∀ w ∈ W, ∀ j, C.WittSubspaceNs42 F (e w j)) → IsNonarchimedean v₀ → 0 < t → 0 ≤ κ → (∀ a : F, v₀ (up a) = l a ^ t) →
  (∀ w ∈ W, MatrixLinearExpansionNs v₀ X b w (e w) (t * κ)) → ∃ c₀ : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F,
    (∀ w i j, l (c₀ w i j) ≤ Real.exp κ) ∧ ∀ c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F,
      (∀ w ∈ W, ∀ i j, l (c w i j - c₀ w i j) < Real.exp (-κ)) →
        (∀ w ∈ W, (c w).det ≠ 0) ∧ ∀ v β, WittSubspaceWeightNs2 v l → ⇑v = matrix_linear_le_lem_4 β → CoreArithmeticNs3170 β X b W (matrix_linear_eq_lem_120 e c) ν
def IsMatrixLinearEqPred466 : Prop := Val.CoreArithmeticNs134 → IsLinIndepSumEqZeroPred → IsContMatrixAbsExistsPred2 → IsFinPlaceExistsPred → IsMatrixSumExistsPred18 → IsFinPlaceMatrixExistsPred

def IsFinPlaceFinrankExistsPred2 : Prop := ∀ d : ℕ, ∃ A : ℝ, 0 ≤ A ∧ IsMatrixLinearPropPred22 fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d → ∀ (P : WittSubspaceNs14 F)
  (X : Frame ArtinGaloisStruct462 K) (s r N g n₀ n₁ : ℕ) (b : Fin s → ArtinGaloisStruct462) (u : Fin r → Fin s → ArtinGaloisStruct462) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (S : Finset (FinitePlace F)) (ν : FinitePlace F → Fin g), MatrixLinearStruct222 C X b N →
  MatrixLinearNs2602 F b u η → genus ArtinGaloisStruct462 K = g → 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ convex_measure_le_of_zmod_lem n₀ n₁, ∀ j, C.WittSubspaceNs42 F (e w j)) →
  CoreArithmeticNs236 F X b (convex_measure_le_of_zmod_lem n₀ n₁) e N B → (∀ l ∈ S, l N.factorial = 1 ∧ IsSubmoduleSumFinPlaceIffPred C X g l (ν l)) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F), q ≠ 0 ∧
    ht (fun _ : Fin g => up q) ≤ A * (B + ∑ l ∈ S, val_iff_lem_8 l + IsSumLtPred F + 1) ∧
    (∀ k, ∀ w ∈ convex_measure_le_of_zmod_lem n₀ n₁, (c k w).det ≠ 0 ∧
      ∀ i, ht (fun j => up (c k w i j)) ≤ A * (B + ∑ l ∈ S, val_iff_lem_8 l + IsSumLtPred F + 1)) ∧
    ∀ l ∈ S, l q = l (P.π l) ∧ ∀ v, WittSubspaceWeightNs2 v l →
      CoreArithmeticNs156 v X b n₀ n₁ (matrix_linear_eq_lem_120 e (c (ν l))) (up q) (ν l) u 0 (Real.log (v (up (P.π l / P.p l))))
def IsMatrixLinearEqPred1006 : Prop := WittSubspaceNs188 → Val.CoreArithmeticNs134 → IsFinPlaceLogNeZeroPred → IsFinPlaceMatrixExistsPred → IsFinPlaceFinrankExistsPred2

structure MatrixLinearStruct278 : Prop where
  form : IsContMatrixAbsExistsPred2
  val_fld_5862 : IsFinPlaceEqPred2
  eq : IsSumProdExistsPred10
  inf : IsMvpolyPolyGaloisExistsPred2
  fin : IsMvpolyPolyGaloisExistsPred
  artin_galois_eq_lem_5304 : IsFinPlaceFinrankExistsPred2

end Arithmetic2.Parshin.WittSubspaceNs2
