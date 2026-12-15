import Proofs.CoreArithmetic.CoreArithmeticNs3364CombinatoricsGraphNs294
import Proofs.CoreArithmetic.CoreArithmeticNs2322ArtinGaloisNs1088

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.PolynomialRingsNs34
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

def IsCoreArithmeticEqPred1248 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (S : ConvexMeasureNs412 d n) {dep : ι → ℕ}
  (F : MatrixLinearNs1586 dep → convexMeasureDef_52) (z : ι → ℤ) (g : SchemesCurvesNs400) (y : A.M.F) (e p p' m : ℝ), (∀ α, Loc (F α)) → MatrixLinearNs2764 (convexMeasureDef_90 g F) (G.matrix_linear_exists_lem dep z F) p' →
  CoreArithmeticNs48.IsMvpolyPolyPropPred200 S F y e (p + p') m → CoreArithmeticNs48.IsMvpolyPolyPropPred200 S F (g⁻¹ • y) e p m
def WittSubspaceNs246 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (N q : ℕ) [NeZero N] (CombinatoricsGraphNs978 : ι → ℕ) (z : ι → ℤ)
  (E : MatrixLinearNs1586 dep → towerBound → ZMod N), IsUnit (q : ZMod N) →
  (MatrixLinearNs1134 (fun ω α => E α ω) → MatrixLinearNs1134 fun ω α => absZmodZmodDef_6 q CombinatoricsGraphNs978 z E α ω) ∧
  ∀ y : ι → ZMod N, (∀ l, (q : ZMod N) ^ CombinatoricsGraphNs978 l * y l = z l) → G.matrix_linear_exists_lem dep y (absZmodZmodDef_6 q CombinatoricsGraphNs978 0 E) = absZmodZmodDef_6 q CombinatoricsGraphNs978 z E
def IsCoreArithmeticEqPred2492 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : CoreArithmeticLawsNs2 K dep τ), (∀ z s t b, a.IsCoreArithmeticMemPred4 (a.abs_sum_eq_lem_10 z s t b)) ∧
  ∀ {α : Type} (U : α → coreArithmeticDef_328 A n (MatrixLinearNs1586 dep)) (x : ArtinGaloisJoinNs α), (∀ i, a.IsCoreArithmeticMemPred4 (U i)) → a.IsCoreArithmeticMemPred4 fun P E => x.eval fun i => U i P E
def IsCoreArithmeticLePred252 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : CoreArithmeticLawsNs2 K dep τ), K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ (N : ℕ) (s t : WittSubspaceNs122 dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.CoreArithmeticNs3162 a.F ((N : ℝ≥0) • G.wt dep s t) y (N * K.coreArithmeticDef_1504 50) 10 (K.Q ^ 10) →
  N * (K.affineHeight a.IsMatrixLinearExistsPred640 (G.wt dep s t) - 3 * K.coreArithmeticDef_1504 9 * K.lam * K.J) ≤ d.D y
def IsCoreArithmeticExistsPred324 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : CoreArithmeticLawsNs2 K dep τ), K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ (w : MatrixLinearNs1586 dep × Fin n → ℝ≥0) (x : A.M.F) (b : ℝ), K.CoreArithmeticNs3162 a.F w x (K.coreArithmeticDef_1504 60) 100 1 →
  norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 ≤ K.Q * K.lam → logPrimeDef_12 d a.q a.Λ x ≤ 2 * K.coreArithmeticDef_1504 9 * K.lam * K.J →
  ∃ l : ℤ, b ≤ l ∧ l ≤ b + 2 * K.coreArithmeticDef_1504 4 ∧ -(K.coreArithmeticDef_1504 4 * K.J) ≤ MatrixLinearNs1182 d a.q a.Λ (x.step l)
def IsCoreArithmeticEqPred652 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : CoreArithmeticLawsNs2 K dep τ), K.Std → WittSubspaceNs8 K dep τ → Nonempty a.CoreArithmeticLawsNs8

def IsAbsLePred196 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : CoreArithmeticLawsNs2 K dep τ), K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ (N c : ℕ) (z : ι → ℤ) (s t : WittSubspaceNs122 dep → ℝ≥0) (y : A.M.F) (l : ℤ) (b h : ℝ), 0 < N →
  IsCoreArithmeticExistsPred358 s t → K.CoreArithmeticNs3162 (G.matrix_linear_exists_lem dep z a.F) ((N : ℝ≥0) • G.wt dep s t) y (N * K.coreArithmeticDef_1504 52) 90 c → |(l : ℝ) / N - b| ≤ h →
  a.MatrixLinearNs310 (y.step l) (a.abs_sum_eq_lem_10 z s t b) (1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam) (c + 2)
def IsCoreArithmeticLePred462 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : CoreArithmeticLawsNs2 K dep τ), K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ (T T' : A.M.Sub Unit) (U U' : coreArithmeticDef_328 A n (MatrixLinearNs1586 dep)) (ϱ h_step_hyp_29182 : ℝ) (c c' : ℕ), a.MatrixLinearNs310 T U ϱ c →
  (ϱ ≤ h_step_hyp_29182 → c ≤ c' → a.MatrixLinearNs310 T U h_step_hyp_29182 c') ∧ (a.MatrixLinearNs310 T' U' h_step_hyp_29182 c' → c + c' ≤ K.Q ^ 9 →
    a.MatrixLinearNs310 (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + h_step_hyp_29182 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) ∧
    a.MatrixLinearNs310 (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + h_step_hyp_29182 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1))
def CoreArithmeticNs3946 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : CoreArithmeticLawsNs2 K dep τ), K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → (∀ {α : Type} (f : α → A.M.Sub Unit) (U : α → coreArithmeticDef_328 A n (MatrixLinearNs1586 dep)) (ϱ : ℝ) (c : ℕ) (x : ArtinGaloisJoinNs α),
    x.CoreArithmeticNs186 (fun i => a.MatrixLinearNs310 (f i) (U i) ϱ c) → absDef_456 x * (c + 1) ≤ K.Q ^ 9 →
    a.MatrixLinearNs310 (x.eval f) (fun P E => x.eval fun i => U i P E) (absDef_456 x * (ϱ + 1 / (K.Q : ℝ) ^ 60)) (absDef_456 x * (c + 1))) ∧
  ∀ (T T' : A.M.Sub Unit) (U : coreArithmeticDef_328 A n (MatrixLinearNs1586 dep)) (ϱ h_step_hyp_29182 : ℝ) (c c' : ℕ), a.MatrixLinearNs310 T U ϱ c → a.MatrixLinearNs310 T' U h_step_hyp_29182 c' → c + c' ≤ K.Q ^ 9 →
    ConvexMeasureNs2062.convexMeasureDef_34 T T' ≤ 2 * (ϱ + h_step_hyp_29182 + 1 / (K.Q : ℝ) ^ 60)
def IsCoreArithmeticLePred316 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : CoreArithmeticLawsNs2 K dep τ), K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ V : a.CoreArithmeticLawsNs8, (∀ (g : SchemesCurvesNs400) z s t (l : ℤ), IsCoreArithmeticExistsPred358 s t → MatrixLinearNs2764 (convexMeasureDef_90 g a.F) (G.matrix_linear_exists_lem dep z a.F) K.π →
    a.MatrixLinearNs310 (convexMeasureDef_344 A g ((V.x s t).step l)) (a.abs_sum_eq_lem_10 z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    (s ≤ t → a.MatrixLinearNs310 (convexMeasureDef_344 A g ((V.x s t).step l)) (a.abs_sum_eq_lem_10 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3)) ∧
  ∀ x, a.ConvexMeasureSitesNs2 x → a.MatrixLinearNs310 (V.val x) (V.coreArithmeticDef_826 x) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    a.MatrixLinearNs310 (V.val x) (a.abs_sum_eq_lem_10 x.y x.s x.t (x.β * K.sig)) (5 / (K.Q : ℝ) ^ 4) 3
def CoreArithmeticNs2574 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : CoreArithmeticLawsNs2 K dep τ), K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ V : a.CoreArithmeticLawsNs8, ∀ x : ArtinGaloisJoinNs (G.CoreArithmeticModNs dep (ι → ℤ)), x.CoreArithmeticNs186 a.ConvexMeasureSitesNs2 → absDef_456 x ≤ K.Q →
  A.ConvexMeasureNs104 (x.eval V.val) ∧ -d.deg (x.eval V.val) ≤ (K.Q : ℝ) ^ 9 * K.D₀ ∧ ∀ N : ℕ,
    CoreArithmeticNs48.IsMvpolyPolyPropPred200 K.S a.F ((N : ℝ≥0) • FilteredRingGrading.propIndicator (x.eval V.val)) (N / (K.Q : ℝ) ^ 15) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
def IsCoreArithmeticEqZeroPred16 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : CoreArithmeticLawsNs2 K dep τ), K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ V : a.CoreArithmeticLawsNs8, ∀ (ω : ι → ℝ≥0) (p : A.X a.q) (x : ArtinGaloisJoinNs (G.CoreArithmeticModNs dep (ι → ℤ))), (∀ l, ω l ≤ 1) →
  (A.pl a.q).convex_measure_eq_lem_7024 p = 0 → IsLogLePred22 K a.q a.Λ a.F ω p → x.CoreArithmeticNs186 a.ConvexMeasureSitesNs2 → absDef_456 x ≤ K.Q →
  MatrixLinearNs1182 d a.q p (x.eval V.val) ≤ K.J * tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (x.eval V.val)).matrix_linear_eq_lem_3254 (V.x 0 fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).matrix_linear_eq_lem_3254 + K.coreArithmeticDef_1504 3 * K.J
def IsCoreArithmeticExistsPred8 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : CoreArithmeticLawsNs2 K dep τ), K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ V : a.CoreArithmeticLawsNs8, ∀ t : WittSubspaceNs122 dep → ℝ≥0, (∀ β, t β ≤ 1) → ∃ x' : A.M.F, dist (V.x 0 t) x' ≤ K.coreArithmeticDef_1504 10 ∧
  ∀ S : A.M.Sub Unit, (∀ β, S ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ x'.step 0

section
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  {a : CoreArithmeticLawsNs2 K dep τ} (V : a.CoreArithmeticLawsNs8)
def IsCoreArithmeticLePred360 : Prop := ∀ z (x : ArtinGaloisJoinNs (G.CoreArithmeticModNs dep (ι → ℤ))), a.ConvexMeasureNs1540 z → x.CoreArithmeticNs186 a.ConvexMeasureSitesNs2 → absDef_456 x ≤ K.Q → a.coreArithmeticDef_44 z (x.eval V.val) ≤ K.coreArithmeticDef_1504 2 * K.J
def IsCoreArithmeticEqZeroPred46 : Prop := ∀ z (x : G.CoreArithmeticModNs dep (ι → ℤ)), a.ConvexMeasureNs1540 z → a.ConvexMeasureSitesNs2 x →
  x.y = z ∨ (x.y = 0 ∧ x.s ≤ x.t) ∨ (z = 0 ∧ IsExpAbsExistsPred16 K a.q a.CombinatoricsGraphNs978 x.y) → -(K.coreArithmeticDef_1504 2 * K.J) ≤ a.coreArithmeticDef_44 z (V.val x)
def IsCoreArithmeticNeZeroPred22 : Prop := ∀ (z : ι → ℤ) (l : ι) (u : ℕ) (g b : ℝ) (s : WittSubspaceNs122 dep → ℝ≥0), a.ConvexMeasureNs1540 z → dep l = 1 → 0 < z l → (u : ℤ) ∣ z l →
  0 ≤ g → g ≤ K.Q → (∀ β, s β = if G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β = l then 1 else 0) →
  CoreArithmeticNs908.logSumDef_22 A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) (V.val ⟨0, s, 0, b - g⟩) ≤ 3 * K.coreArithmeticDef_1504 2 * K.J
def IsCoreArithmeticEqZeroPred34 : Prop := ∀ (z : ι → ℤ) (ω : ι → ℝ≥0) (γ : ℝ) (x x' : ArtinGaloisJoinNs (G.CoreArithmeticModNs dep (ι → ℤ))), a.ConvexMeasureNs1540 z → a.IsLogExistsPred52 ω →
  (∀ l, ω l ≤ 1) → (∀ l, ω l ≠ τ l → z l = 0) → x.CoreArithmeticNs186 a.ConvexMeasureSitesNs2 → x'.CoreArithmeticNs186 a.ConvexMeasureSitesNs2 → absDef_456 x + absDef_456 x' ≤ K.Q →
  (∀ β, x.eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) →
  (x.eval V.val ⊔ x'.eval V.val) ⊓ V.val ⟨0, 0, fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β), γ⟩ ≤ x'.eval V.val →
  logPrimeDef_2 A a.q (x.eval V.val) (x'.eval V.val) ≤ γ * K.sig * K.J * ConvexMeasureNs2062.rel (x.eval V.val) (x'.eval V.val) -
    a.coreArithmeticDef_44 z (x.eval V.val) - a.coreArithmeticDef_44 0 (x'.eval V.val) + K.coreArithmeticDef_1504 2 * K.J
def IsAbsExistsPred308 : Prop := ∀ (𝒲 : List (ArtinGaloisJoinNs (G.CoreArithmeticModNs dep (ι → ℤ)))) (M : ℤ), (∀ x ∈ 𝒲, x.CoreArithmeticNs186 a.ConvexMeasureSitesNs2) → (𝒲.map absDef_456).sum ≤ K.Q → M ≠ 0 →
  |(M : ℝ)| ≤ Real.exp (K.Q * K.J) → ∃ P ∈ K.S.W, P ≠ a.q ∧ ¬ ((P : ℕ) : ℤ) ∣ M ∧
    ∃ E : MatrixLinearNs1586 dep → towerBound → ZMod ((P : ℕ) ^ n), MatrixLinearNs1134 (fun ω α => E α ω) ∧ ∀ x ∈ 𝒲, |ConvexMeasureNs2062.val (x.eval V.val) -
      ConvexMeasureNs2062.val (x.eval fun i => a.abs_sum_eq_lem_10 i.y i.s i.t (i.β * K.sig) P E)| ≤ absDef_456 x * (6 / (K.Q : ℝ) ^ 4)
end

def CoreArithmeticNs964 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : CoreArithmeticLawsNs2 K dep τ), K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ V : a.CoreArithmeticLawsNs8, IsCoreArithmeticLePred360 V
def IsCoreArithmeticEqPred2654 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : CoreArithmeticLawsNs2 K dep τ), K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ V : a.CoreArithmeticLawsNs8, IsCoreArithmeticEqZeroPred46 V
def CoreArithmeticNs122 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : CoreArithmeticLawsNs2 K dep τ), K.Std → WittSubspaceNs8 K dep τ → ∀ V : a.CoreArithmeticLawsNs8, IsCoreArithmeticNeZeroPred22 V
def Liouville : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : CoreArithmeticLawsNs2 K dep τ), K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ V : a.CoreArithmeticLawsNs8, IsCoreArithmeticEqZeroPred34 V
def MatrixLinearNs112 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : CoreArithmeticLawsNs2 K dep τ), K.CoreArithmeticNs1444 → WittSubspaceNs8 K dep τ → ∀ V : a.CoreArithmeticLawsNs8, IsAbsExistsPred308 V

def coreArithmeticDef_472 {ι V : Type} (q : ℕ) (CombinatoricsGraphNs978 : ι → ℕ) (y : V → ι → ℤ) (e : V → ι → ℕ) (v : V) : ι → ℤ :=
  fun l => y v l * (q : ℤ) ^ (CombinatoricsGraphNs978 l - e v l)
def CoreArithmeticNs2742 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} (T : WittSubspaceNs848) (K : CoreArithmeticNs104 d T.n) (s : MatrixLinearNs1650.CoreArithmeticNs3364) (m : ℕ),
  CoreArithmeticNs2322.MatrixLinearNs104 T s m → K.Q = 100 * m ^ 3 → WittSubspaceNs8 K T.dep T.τ ∧ T.rules.length ≤ K.Q ∧
    ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧ ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q
def CoreArithmeticNs648 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} (T : WittSubspaceNs848) {K : CoreArithmeticNs104 d T.n} (a : CoreArithmeticLawsNs2 K T.dep T.τ) (Q' : ℕ)
  (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ), K.CoreArithmeticNs1444 → K.Q ^ 12 ≤ Q' → CoprimeLogStruct T Q' K.J a.q y e →
  (∀ v l, e v l ≤ a.CombinatoricsGraphNs978 l) ∧ (∀ v, a.ConvexMeasureNs1540 (coreArithmeticDef_472 a.q a.CombinatoricsGraphNs978 y e v)) ∧ coreArithmeticDef_472 a.q a.CombinatoricsGraphNs978 y e T.o = 0 ∧
    ∀ v ∈ T.small, IsExpAbsExistsPred16 K a.q a.CombinatoricsGraphNs978 (coreArithmeticDef_472 a.q a.CombinatoricsGraphNs978 y e v)
def CoreArithmeticLawsNs6 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} (T : WittSubspaceNs848) {K : CoreArithmeticNs104 d T.n} (a : CoreArithmeticLawsNs2 K T.dep T.τ) (V : a.CoreArithmeticLawsNs8)
  (s : MatrixLinearNs1650.CoreArithmeticNs3364) (m Q' : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ), K.CoreArithmeticNs1444 → CoreArithmeticNs2322.MatrixLinearNs104 T s m → K.Q = 100 * m ^ 3 →
  K.Q ^ 12 ≤ Q' → CoprimeLogStruct T Q' K.J a.q y e → (∀ r ∈ T.rules, a.IsLogExistsPred52 r.ω) → IsCoreArithmeticLePred360 V → IsCoreArithmeticEqZeroPred46 V → IsCoreArithmeticNeZeroPred22 V → IsCoreArithmeticEqZeroPred34 V →
  ∃ L : CoreArithmeticNs2322.CoreArithmeticNs940 T s m (fun v l => artinGaloisDef (y v l) / K.J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
    ∀ x : ArtinGaloisJoinNs (CoreArithmeticNs2322.ArtinGaloisNs1958 T), ConvexMeasureNs2062.val (x.eval L.val) =
      ConvexMeasureNs2062.val ((x.map (G.CoreArithmeticModNs.map fun v : CoreArithmeticNs2322.ArtinGaloisNs1088 T => coreArithmeticDef_472 a.q a.CombinatoricsGraphNs978 y e v.1)).eval V.val)
def WittSubspaceNs478 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} (T : WittSubspaceNs848) (K : CoreArithmeticNs104 d T.n) (s : MatrixLinearNs1650.CoreArithmeticNs3364) (m Q' : ℕ), K.Std →
  CoreArithmeticNs2322.MatrixLinearNs104 T s m → K.Q = 100 * m ^ 3 → K.Q ^ 12 ≤ Q' → CoreArithmeticNs2322.IsPrimeExistsPred106 T s m Q' K.J

end Arithmetic2.E.CoreArithmeticNs3364
