import Proofs.CoreArithmetic.Bounded2CombinatoricsGraphNs294Part3
import Proofs.WittSubspace.AllDegreesFormValuesMatrix172Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20 sumDef_428 CoreArithmeticNs82)
open Arithmetic2.E.CoreArithmeticNs3364 (IsCoreArithmeticExistsPred358)
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

def IsCoreArithmeticEqPred2492 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : CoreArithmeticNs104 A n) (dep : ι → ℕ),
  (∀ z (s t : WittSubspaceNs122 dep → ℝ≥0) b, IsCoreArithmeticMemPred4 (abs_sum_eq_lem_10 K z s t b)) ∧
  ∀ {α : Type} (U : α → coreArithmeticDef_328 K dep) (x : ArtinGaloisJoinNs α), (∀ i, IsCoreArithmeticMemPred4 (U i)) → IsCoreArithmeticMemPred4 (K := K) (dep := dep) fun P E => x.eval fun i => U i P E
def IsCoreArithmeticLePred252 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : CoreArithmeticLawsNs2 K dep τ), K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ (N : ℕ) (s t : WittSubspaceNs122 dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.CoreArithmeticNs3162 a.F (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep)) ((N : ℝ≥0) • G.wt dep s t) y (N * K.coreArithmeticDef_1504 50) 10 (K.Q ^ 10) →
  N * (K.affineHeight a.IsMatrixLinearExistsPred640 (G.wt dep s t) - 3 * K.coreArithmeticDef_1504 9 * K.lam * K.J) ≤ A.D y
def IsCoreArithmeticExistsPred324 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : CoreArithmeticLawsNs2 K dep τ), K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ (w : MatrixLinearNs1586 dep × Fin n → ℝ≥0) (x : A.M.F) (b : ℝ), K.CoreArithmeticNs3162 a.F (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep)) w x (K.coreArithmeticDef_1504 60) 100 1 →
  norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 ≤ K.Q * K.lam → A.logPrimeDef_12 a.q a.Λ x ≤ 2 * K.coreArithmeticDef_1504 9 * K.lam * K.J →
  ∃ l : ℤ, b ≤ l ∧ l ≤ b + 2 * K.coreArithmeticDef_1504 4 ∧ -(K.coreArithmeticDef_1504 4 * K.J) ≤ A.MatrixLinearNs1182 a.q a.Λ (x.step l)
def IsCoreArithmeticEqPred652 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : CoreArithmeticLawsNs2 K dep τ), K.Std → WittSubspaceNs8 K dep τ → Nonempty a.CoreArithmeticLawsNs8

def IsAbsLePred196 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : CoreArithmeticLawsNs2 K dep τ), K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ (N c : ℕ) (z : ι → K.C → ℤ) (s t : WittSubspaceNs122 dep → ℝ≥0) (y : A.M.F) (l : ℤ) (b h : ℝ), 0 < N →
  IsCoreArithmeticExistsPred358 s t → K.CoreArithmeticNs3162 a.F (coreArithmeticDef_1100 K dep z) ((N : ℝ≥0) • G.wt dep s t) y (N * K.coreArithmeticDef_1504 52) 90 c → |(l : ℝ) / N - b| ≤ h →
  a.MatrixLinearNs310 (y.step l) (abs_sum_eq_lem_10 K z s t b) (1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam) (c + 2)
def IsCoreArithmeticLePred462 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : CoreArithmeticLawsNs2 K dep τ), K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ (T T' : A.M.Sub Unit) (U U' : coreArithmeticDef_328 K dep) (ϱ h_step_hyp_29182 : ℝ) (c c' : ℕ), a.MatrixLinearNs310 T U ϱ c →
  (ϱ ≤ h_step_hyp_29182 → c ≤ c' → a.MatrixLinearNs310 T U h_step_hyp_29182 c') ∧ (a.MatrixLinearNs310 T' U' h_step_hyp_29182 c' → c + c' ≤ K.Q ^ 9 →
    a.MatrixLinearNs310 (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + h_step_hyp_29182 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) ∧
    a.MatrixLinearNs310 (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + h_step_hyp_29182 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1))
def CoreArithmeticNs3946 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : CoreArithmeticLawsNs2 K dep τ), K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → (∀ {α : Type} (f : α → A.M.Sub Unit) (U : α → coreArithmeticDef_328 K dep) (ϱ : ℝ) (c : ℕ) (x : ArtinGaloisJoinNs α),
    x.CoreArithmeticNs186 (fun i => a.MatrixLinearNs310 (f i) (U i) ϱ c) → absDef_456 x * (c + 1) ≤ K.Q ^ 9 →
    a.MatrixLinearNs310 (x.eval f) (fun P E => x.eval fun i => U i P E) (absDef_456 x * (ϱ + 1 / (K.Q : ℝ) ^ 60)) (absDef_456 x * (c + 1))) ∧
  ∀ (T T' : A.M.Sub Unit) (U : coreArithmeticDef_328 K dep) (ϱ h_step_hyp_29182 : ℝ) (c c' : ℕ), a.MatrixLinearNs310 T U ϱ c → a.MatrixLinearNs310 T' U h_step_hyp_29182 c' → c + c' ≤ K.Q ^ 9 →
    ConvexMeasureNs2062.convexMeasureDef_34 T T' ≤ 2 * (ϱ + h_step_hyp_29182 + 1 / (K.Q : ℝ) ^ 60)
def IsCoreArithmeticLePred316 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : CoreArithmeticLawsNs2 K dep τ), K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ V : a.CoreArithmeticLawsNs8, (∀ (g : SchemesCurvesNs400) z s t (l : ℤ), IsCoreArithmeticExistsPred358 s t → MatrixLinearNs2764 (convexMeasureDef_90 g a.F) (matrix_linear_exists_lem_20 (coreArithmeticDef_356 K dep z) a.F) K.π →
    a.MatrixLinearNs310 (A.convexMeasureDef_344 g ((V.x s t).step l)) (abs_sum_eq_lem_10 K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    (s ≤ t → a.MatrixLinearNs310 (A.convexMeasureDef_344 g ((V.x s t).step l)) (abs_sum_eq_lem_10 K 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3)) ∧
  ∀ x, a.ConvexMeasureSitesNs2 x → a.MatrixLinearNs310 (V.val x) (V.coreArithmeticDef_826 x) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    a.MatrixLinearNs310 (V.val x) (abs_sum_eq_lem_10 K x.y x.s x.t (x.β * K.sig)) (5 / (K.Q : ℝ) ^ 4) 3
def CoreArithmeticNs2574 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : CoreArithmeticLawsNs2 K dep τ), K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ V : a.CoreArithmeticLawsNs8, ∀ x : ArtinGaloisJoinNs (G.CoreArithmeticModNs dep (ι → K.C → ℤ)), x.CoreArithmeticNs186 a.ConvexMeasureSitesNs2 → absDef_456 x ≤ K.Q →
  A.ConvexMeasureNs104 (x.eval V.val) ∧ -A.deg_ne_lem (x.eval V.val) ≤ (K.Q : ℝ) ^ 9 * K.D₀ ∧ ∀ N : ℕ,
    K.S.IsMvpolyPolyPropPred200 a.F ((N : ℝ≥0) • FilteredRingGrading.propIndicator (x.eval V.val)) (N / (K.Q : ℝ) ^ 15) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
def IsCoreArithmeticEqZeroPred16 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : CoreArithmeticLawsNs2 K dep τ), K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ V : a.CoreArithmeticLawsNs8, ∀ (ω : ι → ℝ≥0) (p : A.X a.q) (x : ArtinGaloisJoinNs (G.CoreArithmeticModNs dep (ι → K.C → ℤ))), (∀ l, ω l ≤ 1) →
  (A.mvpoly_poly_coeff_ne_zero_lem a.q).convex_measure_eq_lem_7024 p = 0 → IsLogLePred22 K a.q a.Λ a.F ω p → x.CoreArithmeticNs186 a.ConvexMeasureSitesNs2 → absDef_456 x ≤ K.Q →
  A.MatrixLinearNs1182 a.q p (x.eval V.val) ≤ K.J * tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (x.eval V.val)).matrix_linear_eq_lem_3254 (V.x 0 fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).matrix_linear_eq_lem_3254 + K.coreArithmeticDef_1504 3 * K.J
def IsCoreArithmeticExistsPred8 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : CoreArithmeticLawsNs2 K dep τ), K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ V : a.CoreArithmeticLawsNs8, ∀ t : WittSubspaceNs122 dep → ℝ≥0, (∀ β, t β ≤ 1) → ∃ x' : A.M.F, dist (V.x 0 t) x' ≤ K.coreArithmeticDef_1504 10 ∧
  ∀ S : A.M.Sub Unit, (∀ β, S ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ x'.step 0

section
variable {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  {a : CoreArithmeticLawsNs2 K dep τ} (V : a.CoreArithmeticLawsNs8)
def IsCoreArithmeticLePred360 : Prop := ∀ z (x : ArtinGaloisJoinNs (G.CoreArithmeticModNs dep (ι → K.C → ℤ))), a.ConvexMeasureNs1540 z → x.CoreArithmeticNs186 a.ConvexMeasureSitesNs2 → absDef_456 x ≤ K.Q → a.coreArithmeticDef_44 z (x.eval V.val) ≤ K.coreArithmeticDef_1504 2 * K.J
def IsCoreArithmeticEqZeroPred46 : Prop := ∀ z (x : G.CoreArithmeticModNs dep (ι → K.C → ℤ)), a.ConvexMeasureNs1540 z → a.ConvexMeasureSitesNs2 x →
  x.y = z ∨ (x.y = 0 ∧ x.s ≤ x.t) ∨ (z = 0 ∧ IsExpAbsExistsPred16 K a.q a.CombinatoricsGraphNs978 x.y) → -(K.coreArithmeticDef_1504 2 * K.J) ≤ a.coreArithmeticDef_44 z (V.val x)
def IsCoreArithmeticNeZeroPred22 : Prop := ∀ (z : ι → K.C → ℤ) (l : ι) (u : A.CoreArithmeticNs16) (G : ℕ) (g b : ℝ) (s : WittSubspaceNs122 dep → ℝ≥0), a.ConvexMeasureNs1540 z → dep l = 1 →
  K.val (z l) ≠ 0 → u ∣ K.val (z l) → logNorm (u ^ G) = G * logNorm u → g ≤ K.Q → G ≤ g * K.sig → g * K.sig ≤ G + 1 →
  (∀ β, s β = if Arithmetic2.G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β = l then 1 else 0) →
  A.B.logPrimeSumDef_12 a.q (u ^ G) (V.val ⟨z, s, 0, b⟩) (V.val ⟨0, s, 0, b - g⟩) ≤ 3 * K.coreArithmeticDef_1504 2 * K.J
def IsCoreArithmeticEqZeroPred34 : Prop := ∀ (z : ι → K.C → ℤ) (ω : ι → ℝ≥0) (γ : ℝ) (x x' : ArtinGaloisJoinNs (G.CoreArithmeticModNs dep (ι → K.C → ℤ))), a.ConvexMeasureNs1540 z → a.IsLogExistsPred52 ω →
  (∀ l, ω l ≤ 1) → (∀ l, ω l ≠ τ l → z l = 0) → x.CoreArithmeticNs186 a.ConvexMeasureSitesNs2 → x'.CoreArithmeticNs186 a.ConvexMeasureSitesNs2 → absDef_456 x + absDef_456 x' ≤ K.Q →
  (∀ β, x.eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) →
  (x.eval V.val ⊔ x'.eval V.val) ⊓ V.val ⟨0, 0, fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β), γ⟩ ≤ x'.eval V.val →
  A.B.logPrimeDef_2 a.q (x.eval V.val) (x'.eval V.val) ≤ γ * K.sig * K.J * ConvexMeasureNs2062.rel (x.eval V.val) (x'.eval V.val) -
    a.coreArithmeticDef_44 z (x.eval V.val) - a.coreArithmeticDef_44 0 (x'.eval V.val) + K.coreArithmeticDef_1504 2 * K.J
def IsAbsExistsPred308 : Prop := ∀ (𝒲 : List (ArtinGaloisJoinNs (G.CoreArithmeticModNs dep (ι → K.C → ℤ)))) (M : A.CoreArithmeticNs16), (∀ x ∈ 𝒲, x.CoreArithmeticNs186 a.ConvexMeasureSitesNs2) → (𝒲.map absDef_456).sum ≤ K.Q → M ≠ 0 →
  logNorm M ≤ K.Q * K.J → ∀ M' : A.CoreArithmeticNs16, M' ≠ 0 → logHeightFinrankDef_2 M' ≤ K.J → ∃ P ∈ K.S.W, P.1 ≠ a.q ∧ IsUnit (P.2 M) ∧ IsUnit (P.2 M') ∧
    ∃ E : ConvexMeasureNs1482 A n P (MatrixLinearNs1586 dep × K.C), MatrixLinearNs1134 (fun ω α => E α ω) ∧ ∀ x ∈ 𝒲, |ConvexMeasureNs2062.val (x.eval V.val) -
      ConvexMeasureNs2062.val (x.eval fun i => abs_sum_eq_lem_10 K i.y i.s i.t (i.β * K.sig) P E)| ≤ absDef_456 x * (6 / (K.Q : ℝ) ^ 4)
end

def CoreArithmeticNs964 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : CoreArithmeticLawsNs2 K dep τ), K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ V : a.CoreArithmeticLawsNs8, IsCoreArithmeticLePred360 V
def IsCoreArithmeticEqPred2654 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : CoreArithmeticLawsNs2 K dep τ), K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ V : a.CoreArithmeticLawsNs8, IsCoreArithmeticEqZeroPred46 V
def CoreArithmeticNs122 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : CoreArithmeticLawsNs2 K dep τ), K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ V : a.CoreArithmeticLawsNs8, IsCoreArithmeticNeZeroPred22 V
def Liouville : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : CoreArithmeticLawsNs2 K dep τ), K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ V : a.CoreArithmeticLawsNs8, IsCoreArithmeticEqZeroPred34 V
def MatrixLinearNs112 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : CoreArithmeticLawsNs2 K dep τ), K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ V : a.CoreArithmeticLawsNs8, IsAbsExistsPred308 V

def CoreArithmeticNs2742 : Prop := ∀ {A : ConvexMeasureReductionNs} (T : WittSubspaceNs848) (K : CoreArithmeticNs104 A T.n) (s : MatrixLinearNs1650.CoreArithmeticNs3364) (m : ℕ),
  E.CoreArithmeticNs2322.MatrixLinearNs104 T s m → K.Q = 100 * m ^ 3 → WittSubspaceNs8 K T.dep T.τ ∧ T.rules.length ≤ K.Q ∧ Fintype.card T.ι ≤ K.Q ∧
    (∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧ ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q) ∧
    ∃ coreArithmeticDef_680 : List T.V, coreArithmeticDef_680.length ≤ K.Q ∧ (∀ r ∈ T.rules, r.z ∈ coreArithmeticDef_680) ∧
      ∀ x ∈ E.CoreArithmeticNs2322.IsCombinatoricsGraphIffPred16 T s, x.CoreArithmeticNs186 fun i => i.y.1 ∈ coreArithmeticDef_680
structure CoreArithmeticStruct468 {A : ConvexMeasureReductionNs} {T : WittSubspaceNs848} {K : CoreArithmeticNs104 A T.n} (a : CoreArithmeticLawsNs2 K T.dep T.τ) (coreArithmeticDef_680 : List T.V) (y : T.V → T.ι → A.CoreArithmeticNs16)
    (e : T.V → T.ι → ℕ) (m₀ : A.CoreArithmeticNs16) (c : T.V → T.ι → K.C → ℤ) : Prop where
  ne : m₀ ≠ 0 ∧ logHeightFinrankDef_2 m₀ ≤ K.J
  le : ∀ v l, e v l ≤ a.CombinatoricsGraphNs978 l
  adm : ∀ v, a.ConvexMeasureNs1540 (c v)
  zero : ∀ v l, y v l = 0 → c v l = 0
  small : ∀ v ∈ T.small, IsExpAbsExistsPred16 K a.q a.CombinatoricsGraphNs978 (c v)
  val : ∀ v ∈ coreArithmeticDef_680, ∀ l, K.val (c v l) = m₀ * ((a.q : ℕ) : A.CoreArithmeticNs16) ^ (a.CombinatoricsGraphNs978 l - e v l) * y v l
def CoreArithmeticNs648 : Prop := ∀ {A : ConvexMeasureReductionNs} (T : WittSubspaceNs848) {K : CoreArithmeticNs104 A T.n} (a : CoreArithmeticLawsNs2 K T.dep T.τ) (Q' : ℕ) (M : A.CoreArithmeticNs16)
  (coreArithmeticDef_680 : List T.V) (y : T.V → T.ι → A.CoreArithmeticNs16) (e : T.V → T.ι → ℕ), K.Std → K.Q ^ 13 ≤ Q' → coreArithmeticDef_680.length ≤ K.Q →
  Fintype.card T.ι ≤ K.Q → LogStruct30 T Q' K.J a.q M y e → ∃ m₀ c, CoreArithmeticStruct468 a coreArithmeticDef_680 y e m₀ c
def CoreArithmeticLawsNs6 : Prop := ∀ {A : ConvexMeasureReductionNs} (T : WittSubspaceNs848) {K : CoreArithmeticNs104 A T.n} (a : CoreArithmeticLawsNs2 K T.dep T.τ) (V : a.CoreArithmeticLawsNs8)
  (s : MatrixLinearNs1650.CoreArithmeticNs3364) (m Q' : ℕ) (M m₀ : A.CoreArithmeticNs16) (coreArithmeticDef_680 : List T.V) (y : T.V → T.ι → A.CoreArithmeticNs16) (e : T.V → T.ι → ℕ)
  (c : T.V → T.ι → K.C → ℤ), K.CoreArithmeticNs1444 → E.CoreArithmeticNs2322.MatrixLinearNs104 T s m → IsWittSubspaceLePred48 T → K.Q = 100 * m ^ 3 → M ≠ 0 → IsPrimeLePred98 K a.q M →
  LogStruct30 T Q' K.J a.q M y e → (∀ r ∈ T.rules, r.z ∈ coreArithmeticDef_680 ∧ a.IsLogExistsPred52 r.ω) → CoreArithmeticStruct468 a coreArithmeticDef_680 y e m₀ c → IsCoreArithmeticLePred360 V → IsCoreArithmeticEqZeroPred46 V →
  IsCoreArithmeticNeZeroPred22 V → IsCoreArithmeticEqZeroPred34 V → ∃ L : E.CoreArithmeticNs2322.CoreArithmeticNs940 T s m (fun v l => logNorm (y v l) / K.J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
    ∀ x : ArtinGaloisJoinNs (E.CoreArithmeticNs2322.ArtinGaloisNs1958 T), ConvexMeasureNs2062.val (x.eval L.val) =
      ConvexMeasureNs2062.val ((x.map (G.CoreArithmeticModNs.map fun v : E.CoreArithmeticNs2322.ArtinGaloisNs1088 T => c v.1)).eval V.val)
def WittSubspaceNs246 : Prop := ∀ {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : CoreArithmeticNs104 A n) (dep : ι → ℕ) (P : A.CoreArithmeticInjNs2)
  (E : ConvexMeasureNs1482 A n P (MatrixLinearNs1586 dep × K.C)) (u : ι → WittSubspaceNs46 P.1), P ∈ K.S.W → MatrixLinearNs1134 (fun ω α => E α ω) → (∀ l, IsUnit (u l)) →
  ∃ w : MatrixLinearNs1586 dep → MatrixLinearNs1586 dep × K.C → WittSubspaceNs46 P.1, IsFrame (Matrix.of w) ∧ ∀ (z : ι → K.C → ℤ) (y : ι → WittSubspaceNs46 P.1) s t b,
    (∀ l, u l * y l = P.2 (K.val (z l))) → matrixDef_172 (K.S.ξ P.1) E w K.sig ⟨y, s, t, b⟩ = abs_sum_eq_lem_10 K z s t (b * K.sig) P E
def WittSubspaceNs478 : Prop := ∀ {A : ConvexMeasureReductionNs} (T : WittSubspaceNs848) (K : CoreArithmeticNs104 A T.n) (s : MatrixLinearNs1650.CoreArithmeticNs3364) (m Q' : ℕ), K.Std →
  E.CoreArithmeticNs2322.MatrixLinearNs104 T s m → IsWittSubspaceLePred48 T → K.Q = 100 * m ^ 3 → K.Q ^ 13 ≤ Q' → IsPrimeExistsPred130 A.F T s m Q' K.J

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
