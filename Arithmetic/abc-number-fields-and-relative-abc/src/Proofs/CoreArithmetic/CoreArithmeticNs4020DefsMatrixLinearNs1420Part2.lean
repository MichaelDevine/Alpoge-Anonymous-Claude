import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticStruct290Part2
import Proofs.ConvexMeasure.ConvexMeasureBoxNsMonoEq2Part3

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666
open Arithmetic2.ConvexMeasureBoxNs (ConvexMeasureSitesNs coeff_abs_eq_zero_lem IsConvexMeasureLePred coreArithmeticDef_1504 MatrixLinearNs108)

def MatrixLinearNs1420 : Prop := ∀ {K : Type} [Field K] [CharZero K] {M : ConvexMeasureNs826.{0} K} {k m' R : ℕ}
    (z : ℕ → M.F) {r : ℝ},
  0 < k → 0 < m' → (∀ s, ConvexMeasureNs2026.ConvexMeasureNs836 (z s) R) → (∀ s, norm_integral_eq_of_measurable_lem (z s) = r) →
  ∃ (v : Fin k → ℕ) (E : ConvexMeasureNs2026.Data2 M k), (∀ a, 1 ≤ v a ∧ v a ≤ k * m') ∧
    (∀ a, E.g a = matrixMatrixDef_262 K !![1, -(v a : ℤ); 0, 1]) ∧ (∀ a, E.z a = z (v a)) ∧ (∀ a, E.R a = R) ∧
    (𝔼 s : Fin (k * m'), dist (z (s + 1)) ((k : ℝ≥0)⁻¹ • E.matrixLinearDef_38.convex_measure_eq_lem_120 (((s : ℕ) + 1 : ℕ), 1)) ^ 2) ≤
      r ^ 2 - norm_integral_eq_of_measurable_lem ((k : ℝ≥0)⁻¹ • E.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2 + 4 * r ^ 2 / k

section Defs
variable [K : ConvexMeasureSitesNs] {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) (n a : ℕ)
def card_le_lem_296 (s : Sc) : ℝ≥0 := (8 * n * coeff_abs_eq_zero_lem s ^ (2 * a)).toNNReal
def coreArithmeticDef_1002 (s : Sc) : ℝ := IsConvexMeasureLePred s + 2 / card_le_lem_296 n a s
def wittSubspaceDef_534 (s : Sc) : ℝ := coeff_abs_eq_zero_lem s ^ (2 * a + 2)
def expDef_4 (s : Sc) : ℝ := coreArithmeticDef_1504 s ((4 * a + 4) * (n + 1) + 1)
def tau_2 (s : Sc) : ℝ := expDef_4 n a s * s.lam / coeff_abs_eq_zero_lem s
abbrev size (s : Sc) (i : ℕ) : ℕ := s.matrix_linear_le_lem_4 n 10 (3 * n + 51 - i)
structure MatrixLinearNs106 (s : Sc) : Prop where
  order : 1 ≤ n
  accuracy : 1 ≤ a
  exponent : (12 * a + 12) * (n + 1) + 9 ≤ K.al
  ok : ConvexMeasureSitesNs.ConvexMeasureSitesNs2 s
variable {n}
structure CoreArithmeticStruct144 {s : Sc} (𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n 10 s) where
  D : ∀ p, ConvexMeasureNs90 (𝒮 p).W
  low : ∀ p, WittSubspaceNs138 (D p) (IsConvexMeasureLePred s) s.idealNormIdealDiscrDef_2
  high : ∀ p, WittSubspaceNs138 (D p) (coreArithmeticDef_1002 n a s) s.idealNormIdealDiscrDef_2
  link : ∀ p j, (𝒮 p).T.G j = ((low p).G j).up n
variable {a} {s : Sc} {𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n 10 s} (T : CoreArithmeticStruct144 a 𝒮)
structure MatrixLinearStateNs (c : Chain2 n (size n s)) (I : Finset CombinatoricsGraphNs16) (u : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F)
    (R B ς e δ : ℝ) : Prop where
  rat : IsRat d u R B
  mem : ∀ i < n, c.name i ∈ I
  fix : ∀ p, ConvexMeasureConeNs2 (IsPrimeLePred116 I) (uo p)
  good : ConvexMeasureNs2124 ς fun p => dist (A.primeDef_126 p.1 u) ((𝒮 p).convexMeasureDef_4 (uo p)) ≤ e ∧ WittSubspaceWeightNs2 (T.low p) c I δ (uo p)
def IsCoreArithmeticExistsPred14 (k j : ℕ) : Prop := ∃ y : ∀ p, ConvexMeasureNs1340 (𝒮 p).W j, (∀ p, Eqv (y p)) ∧
  (ConvexMeasureNs2124 (9 * wittSubspaceDef_534 a s ^ k * expDef_4 n a s) fun p =>
    IsConvexMeasureLePred118 (wittSubspaceDef_534 a s ^ k * √(coeff_abs_eq_zero_lem s * expDef_4 n a s) * s.lam) (fun E => s.idealNormIdealDiscrDef_2 • (T.low p).G j E) (y p) ∧
    IsConvexMeasureLePred118 (wittSubspaceDef_534 a s ^ k * √(coeff_abs_eq_zero_lem s * expDef_4 n a s) * s.lam) (y p)
            (fun E => s.idealNormIdealDiscrDef_2 • IsAbsPropPred (T.high p) (j - k) j E) ∧
    ∀ E, MatrixLinearNs1134 E → norm_integral_eq_of_measurable_lem (absDef_564 (y p E)) ≤ 2 * (wittSubspaceDef_534 a s ^ k * expDef_4 n a s * s.lam)) ∧
  ∀ V, ArtinGaloisNs1154 s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.matrix_linear_le_lem_4 n 10 (2 * n + 50 - k)) →
    ∃ u, IsRat d u (6 * wittSubspaceDef_534 a s ^ k * s.lam * coeff_abs_eq_zero_lem s ^ 2) (3 * wittSubspaceDef_534 a s ^ k * s.lam ^ 255) ∧
      Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs256 𝒮 (9 * wittSubspaceDef_534 a s ^ k * expDef_4 n a s) (wittSubspaceDef_534 a s ^ k * expDef_4 n a s * s.lam) u
          (fun p => (y p).up n) V
end Defs

def IsCoreArithmeticLePred426 : Prop := ∀ [ConvexMeasureSitesNs] {n a : ℕ} {s : Sc} [ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [ConvexMeasureBoxNs.AbelianHeightsNs314 ((10 : ℕ) : ℝ)],
    MatrixLinearNs106 n a s →
  ∀ p : PolynomialRingsNs922 10 s.J, CoreArithmeticNs2644 p.1 n s.idealNormIdealDiscrDef_2 (convexMeasureDef_858 (coreArithmeticDef_1002 n a s) s.idealNormIdealDiscrDef_2) (convexMeasureDef_912 (coreArithmeticDef_1002 n a s) s.idealNormIdealDiscrDef_2) (coeff_abs_eq_zero_lem s) s.J ∧
    MatrixLinearNs370.ConvexMeasureNs1122 p.1 (IsConvexMeasureLePred s) s.idealNormIdealDiscrDef_2 ∧ MatrixLinearNs370.ConvexMeasureNs1122 p.1 (coreArithmeticDef_1002 n a s) s.idealNormIdealDiscrDef_2 ∧ ((p.1 : ℕ) : ℝ) ^ n ≤
        s.matrix_linear_le_lem_4 n 10 1

def IsLogLePred70 : Prop := ∀ [ConvexMeasureSitesNs] {n a : ℕ} {s : Sc} [ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [ConvexMeasureBoxNs.AbelianHeightsNs314 ((10 : ℕ) : ℝ)],
    MatrixLinearNs106 n a s →
  1 ≤ card_le_lem_296 n a s ∧ 202 * (card_le_lem_296 n a s : ℝ) ≤ wittSubspaceDef_534 a s ∧ coeff_abs_eq_zero_lem s ^ 6 ≤ expDef_4 n a s ^ 3 * s.lam ∧
    wittSubspaceDef_534 a s ^ (n + 1) * √(coeff_abs_eq_zero_lem s * expDef_4 n a s) = 1 ∧ n * (absDef_16 (coreArithmeticDef_1002 n a s) - absDef_16 (IsConvexMeasureLePred s)) ≤
        coreArithmeticDef_1504 s a ^ 2 / 4 ∧
    n * absDef_16 (coreArithmeticDef_1002 n a s) ≤ 1 ∧ (∀ k, 2 * (s.matrix_linear_le_lem_4 n 10 k : ℝ) * s.J ^ 45 ≤ s.matrix_linear_le_lem_4 n 10 (k + 1)) ∧
    400 * n * Real.log (size n s 0) ≤ coeff_abs_eq_zero_lem s ^ 2

def MatrixLinearNs916 : Prop := ∀ [ConvexMeasureSitesNs] {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n a : ℕ} {s : Sc}
    [ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [ConvexMeasureBoxNs.AbelianHeightsNs314 ((10 : ℕ) : ℝ)] [ConvexMeasureBoxNs.AbelianHeightsNs314 C]
  {𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n 10 s} (T : CoreArithmeticStruct144 a 𝒮) {c : Chain2 n (size n s)} {I : Finset CombinatoricsGraphNs16}
  {u : A.M.F}
  {uo : ∀ p, (𝒮 p).W.M.F} {R B ς e δ : ℝ}, d.IsLogLePred30 C → MatrixLinearNs106 n a s →
      MatrixLinearStateNs d T c I u uo R B ς e δ →
  R ≤ 2 * s.lam * coeff_abs_eq_zero_lem s ^ 2 → B ≤ s.J → norm_integral_eq_of_measurable_lem u ≤ 3 / 2 * s.lam * coeff_abs_eq_zero_lem s → c.name n ∉ I → ∀ i : Fin n,
  ∃ (Ψ : ℝ) (u' : A.M.F) (h_step_hyp_7286 : ∀ p, (𝒮 p).W.M.F),
    MatrixLinearStateNs d T c (insert (c.name n) I) u' h_step_hyp_7286 (R + 4) (B + s.lam ^ 4) (ς + 2 * s.convexMeasureDef_126 3) (e + 5)
        (δ + 2) ∧
    norm_integral_eq_of_measurable_lem u' ^ 2 ≤ norm_integral_eq_of_measurable_lem u ^ 2 - Ψ + 23 * s.lam * coeff_abs_eq_zero_lem s ^ 2 ∧
    ConvexMeasureNs2124 (ς + 2 * s.convexMeasureDef_126 3) fun p => dist ((c.box i).g p.1 • uo p) (uo p) ≤ 3 * √Ψ + 2 * e + 5

def IsCoreArithmeticExistsPred250 : Prop := ∀ [ConvexMeasureSitesNs] {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n a : ℕ} {s : Sc}
    [ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [ConvexMeasureBoxNs.AbelianHeightsNs314 ((10 : ℕ) : ℝ)] [ConvexMeasureBoxNs.AbelianHeightsNs314 C]
  {𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n 10 s} (T : CoreArithmeticStruct144 a 𝒮), d.IsLogLePred30 C → MatrixLinearNs106 n a s →
  ∃ (c : Chain2 n (size n s)) (I : Finset CombinatoricsGraphNs16) (u : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F),
    MatrixLinearStateNs d T c I u uo (2 * s.lam * coeff_abs_eq_zero_lem s ^ 2) (s.lam ^ 5) (expDef_4 n a s) (tau_2 n a s) (tau_2 n a s) ∧
        c.name n ∉ I ∧
    ConvexMeasureNs2124 (expDef_4 n a s) fun p => ∀ i, dist ((c.box i).g p.1 • uo p) (uo p) ≤ 6 * tau_2 n a s

def CoreArithmeticNs3830 : Prop := ∀ [ConvexMeasureSitesNs] {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n a : ℕ} {s : Sc}
    [ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [ConvexMeasureBoxNs.AbelianHeightsNs314 ((10 : ℕ) : ℝ)] [ConvexMeasureBoxNs.AbelianHeightsNs314 C]
  {𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n 10 s} {Δ : Type} {k j Q : ℕ} [NeZero Q] {Z : towerBound → Δ} {x : Δ → ZMod Q}
  {v : A.M.F} {R B ς e δ : ℝ} {b : ∀ p, (𝒮 p).W.M.F} {Y : ∀ p, ConvexMeasureNs1340 (𝒮 p).W j}, d.IsLogLePred30 C →
      MatrixLinearNs106 n a s →
  1 ≤ k → k ≤ 2 * n + 50 → j ≤ n → Q ≤ size n s 0 → IsRat d v R B → R ≤ s.lam ^ 2 → B ≤ s.J →
  (∀ p, SchemesCurvesNs10 Z x (b p) j (2 * s.matrix_linear_le_lem_4 n 10 k) s.J) → (∀ p, IsCoreArithmeticEqPred1442 Z x (b p) s.idealNormIdealDiscrDef_2 (Y p)) →
  (ConvexMeasureNs2124 ς fun p => dist (A.primeDef_126 p.1 v) ((𝒮 p).convexMeasureDef_4 (b p)) ≤ e ∧
      ConvexMeasureNs2114 Z x (b p) j (2 * s.matrix_linear_le_lem_4 n 10 k) s.J δ) →
  (ConvexMeasureNs2124 (ς + 3 * s.convexMeasureDef_126 1) fun p => ∀ E, MatrixLinearNs1134 E → norm_integral_eq_of_measurable_lem (absDef_564 (Y p E)) ≤ e + δ + 5) ∧
  ∀ V, ArtinGaloisNs1154 s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.matrix_linear_le_lem_4 n 10 k) →
    ∃ u, IsRat d u (R + s.lam * coeff_abs_eq_zero_lem s ^ 2 + 2) (B + s.lam ^ 138) ∧
      Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs256 𝒮 (ς + 2 * s.convexMeasureDef_126 1) (e + δ + 4) u (fun p => (Y p).up n) V

def CoreArithmeticWordNs : Prop := ∀ [ConvexMeasureSitesNs] {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n a : ℕ} {s : Sc}
    [ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [ConvexMeasureBoxNs.AbelianHeightsNs314 ((10 : ℕ) : ℝ)] [ConvexMeasureBoxNs.AbelianHeightsNs314 C]
  {𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n 10 s} {k j : ℕ} (B : Box (s.matrix_linear_le_lem_4 n 10 k) (s.matrix_linear_le_lem_4 n 10 1)) {θ : ℝ≥0}
  {v v' : A.M.F} {R D ς e : ℝ} {y y₄ : ∀ p, ConvexMeasureNs1340 (𝒮 p).W (j + 1)} {y' : ∀ p, ConvexMeasureNs1340 (𝒮 p).W j},
      d.IsLogLePred30 C →
  MatrixLinearNs106 n a s → 2 ≤ k → k ≤ 2 * n + 50 → j < n → θ ≤ 2 * s.lam → IsRat d v R D →
      IsRat d v' R D →
  3 * R ≤ s.lam ^ 2 → 3 * D ≤ s.J → 30 ≤ e → (∀ p, Eqv (y p) ∧ Eqv (y' p)) →
      (∀ p, IsZmodEqPred12 θ (y p) (y' p) (y₄ p)) →
  Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs256 𝒮 ς e v (fun p => (y p).up n) (core_arithmetic_iff_lem_206 B.X) →
      Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs256 𝒮 ς e v' (fun p => (y' p).up n) (core_arithmetic_iff_lem_206 B.Y) →
  ∃ (u : A.M.F) (b : ∀ p, (𝒮 p).W.M.F), IsRat d u (6 * R + 4 * s.lam * coeff_abs_eq_zero_lem s ^ 2)
      (6 * D + 2 * s.lam ^ 255) ∧
    (∀ p, ConvexMeasureConeNs2 B.MatrixLinearNs2568 (b p)) ∧ ConvexMeasureNs2124 (2 * ς + s.convexMeasureDef_126 1) fun p =>
        dist (A.primeDef_126 p.1 u) ((𝒮 p).convexMeasureDef_4 (b p)) ≤ 7 * e ∧
      (∀ E E₂, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E₂) → norm_integral_eq_of_measurable_lem (absDef_564 (zmodDef_208 θ (y p) (y' p) E E₂)) ≤ 19 * e) ∧
      ∀ E : towerBound → ZMod ((p.1 : ℕ) ^ n), MatrixLinearNs1134 E → card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 B.MatrixLinearNs2568) ω) ≤
          s.J⁻¹ ^ 4 / 2 →
        dist (b p) ((y₄ p).up n E) ≤ 12 * e

def IsCoreArithmeticLePred92 : Prop := ∀ [ConvexMeasureSitesNs] {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n a : ℕ} {s : Sc}
    [ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [ConvexMeasureBoxNs.AbelianHeightsNs314 ((10 : ℕ) : ℝ)] [ConvexMeasureBoxNs.AbelianHeightsNs314 C]
  {𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n 10 s} (T : CoreArithmeticStruct144 a 𝒮), d.IsLogLePred30 C → MatrixLinearNs106 n a s →
  ∀ j ≤ n, IsCoreArithmeticExistsPred14 d T 0 j

def IsCoreArithmeticLePred458 : Prop := ∀ [ConvexMeasureSitesNs] {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n a : ℕ} {s : Sc}
    [ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [ConvexMeasureBoxNs.AbelianHeightsNs314 ((10 : ℕ) : ℝ)] [ConvexMeasureBoxNs.AbelianHeightsNs314 C]
  {𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n 10 s} (T : CoreArithmeticStruct144 a 𝒮), d.IsLogLePred30 C → MatrixLinearNs106 n a s →
  ∀ k j, k ≤ j → j < n → IsCoreArithmeticExistsPred14 d T k (j + 1) → IsCoreArithmeticExistsPred14 d T k j → IsCoreArithmeticExistsPred14 d T (k + 1) (j + 1)

def IsAbsExistsPred244 : Prop := ∀ [ConvexMeasureSitesNs] {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n a : ℕ} {s : Sc}
    [ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [ConvexMeasureBoxNs.AbelianHeightsNs314 ((10 : ℕ) : ℝ)] [ConvexMeasureBoxNs.AbelianHeightsNs314 C]
  {𝒮 : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs1988 A n 10 s} (T : CoreArithmeticStruct144 a 𝒮), d.IsLogLePred30 C → MatrixLinearNs106 n a s →
  ∀ j ≤ n, IsCoreArithmeticExistsPred14 d T j j → ∀ V : towerBound → ℤ, ArtinGaloisNs1154 s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.matrix_linear_le_lem_4 n 10 (ex n j)) →
  ∃ y, IsRat d y (coeff_abs_eq_zero_lem s + 1) (s.lam ^ 256) ∧
      Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs256 𝒮 (coreArithmeticDef_1504 s a) (coreArithmeticDef_1504 s a) y (fun p => (𝒮 p).T.G j) V

end Arithmetic2.E.CoreArithmeticNs4020
