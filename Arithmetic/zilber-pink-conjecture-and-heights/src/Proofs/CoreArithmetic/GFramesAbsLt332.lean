import Proofs.CoreArithmetic.GModWittSubspaceNs122
import Proofs.ConvexMeasure.ConvexMeasureFramesNsFramesAbsLt332Part2

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.G
open PlacedTensorLiouville PlacedTensorLiouville.Heights

section Frames
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem abs_lt_lem_332 (Z : MatrixLinearNs1586 dep → convexMeasureDef_416) : matrix_linear_exists_lem dep (0 : ι → convexMeasureDef_58) Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [matrix_linear_exists_lem]

def absDef_350 (s : Finset (WittSubspaceNs122 dep)) (y : ι → convexMeasureDef_58) (Z : MatrixLinearNs1586 dep → convexMeasureDef_416) : MatrixLinearNs1586 dep → convexMeasureDef_416
  | (β, false) => if β ∈ s then Z (β, false) + y (WittSubspaceNs122.core_arithmetic_mem_lem_6 β) • Z (β, true) else Z (β, false)
  | (β, true) => Z (β, true)

theorem convex_measure_lt_lem_336 (y : ι → convexMeasureDef_58) (Z : MatrixLinearNs1586 dep → convexMeasureDef_416) : absDef_350 ∅ y Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [absDef_350]

theorem convex_measure_lt_lem_224 (y : ι → convexMeasureDef_58) (Z : MatrixLinearNs1586 dep → convexMeasureDef_416) : absDef_350 Finset.univ y Z = matrix_linear_exists_lem dep y Z := by
  funext ⟨β, b⟩
  cases b <;> simp [absDef_350, matrix_linear_exists_lem]

theorem convex_measure_eq_lem_7532 {s : Finset (WittSubspaceNs122 dep)} {β : WittSubspaceNs122 dep} (hβ : β ∉ s) (y : ι → convexMeasureDef_58) (Z : MatrixLinearNs1586 dep → convexMeasureDef_416) :
    absDef_350 (insert β s) y Z = ConvexMeasureNs1616.wittSubspaceDef_454 (β, false) (β, true) (y (WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) (absDef_350 s y Z) := by
  funext ⟨γ, b⟩
  cases b
  · by_cases hγ : γ = β
    · simp [absDef_350, ConvexMeasureNs1616.wittSubspaceDef_454, hγ, hβ]
    · simp [absDef_350, ConvexMeasureNs1616.wittSubspaceDef_454, hγ]
  · simp [absDef_350, ConvexMeasureNs1616.wittSubspaceDef_454]

theorem convex_measure_prop_lem_1360 {P : (MatrixLinearNs1586 dep → convexMeasureDef_416) → Prop} {y : ι → convexMeasureDef_58} {Z : MatrixLinearNs1586 dep → convexMeasureDef_416} (base : P Z)
    (step : ∀ V β, P V → P (ConvexMeasureNs1616.wittSubspaceDef_454 (β, false) (β, true) (y (WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) V)) : P (matrix_linear_exists_lem dep y Z) := by
  rw [← convex_measure_lt_lem_224]
  induction (Finset.univ : Finset (WittSubspaceNs122 dep)) using Finset.induction_on with
  | empty => rwa [convex_measure_lt_lem_336]
  | insert β s hβ ih => exact convex_measure_eq_lem_7532 hβ y Z ▸ step _ β ih

def coreArithmeticDef_638 {A : Type} [CommRing A] (y : ι → A) : (MatrixLinearNs1586 dep → A) →+ (MatrixLinearNs1586 dep → A) where
  toFun := matrix_linear_exists_lem dep y
  map_zero' := by
    funext ⟨β, b⟩
    cases b <;> simp [matrix_linear_exists_lem]
  map_add' v w := by
    funext ⟨β, b⟩
    cases b
    · simp only [matrix_linear_exists_lem, Pi.add_apply, smul_eq_mul]
      ring
    · rfl

theorem surj_iff_lem_34 {A : Type} [CommRing A] (y : ι → A) : Function.Surjective (coreArithmeticDef_638 (dep := dep) y) := fun v =>
  ⟨matrix_linear_exists_lem dep (-y) v, by
    funext ⟨β, b⟩
    cases b <;> simp [coreArithmeticDef_638, matrix_linear_exists_lem]⟩

end Frames

section Weights
variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}

theorem abs_lt_lem_466 (hd : ∀ l, dep l ≤ n) (β : WittSubspaceNs122 dep) : WittSubspaceNs122.coreArithmeticDef_96 β < n := lt_of_lt_of_le β.2 (hd _)

def coreArithmeticDef_2498 (hd : ∀ l, dep l ≤ n) (β : WittSubspaceNs122 dep) : Fin n := ⟨WittSubspaceNs122.coreArithmeticDef_96 β, abs_lt_lem_466 hd β⟩

def IsCoreArithmeticLePred254 (s t : WittSubspaceNs122 dep → ℝ≥0) (α : MatrixLinearNs1586 dep) : ℝ≥0 := if α.2 then t α.1 else s α.1

theorem convex_measure_lt_lem_154 (hd : ∀ l, dep l ≤ n) (s t : WittSubspaceNs122 dep → ℝ≥0) :
    wt dep (n := n) s t = convexMeasureDef_292 (fun α => coreArithmeticDef_2498 hd α.1) (IsCoreArithmeticLePred254 s t) := by
  funext q
  simp [wt, convexMeasureDef_292, artinGaloisDef_1548, coreArithmeticDef_2498, IsCoreArithmeticLePred254, Fin.ext_iff]

theorem convex_measure_eq_lem_6214 (hd : ∀ l, dep l ≤ n) (s t : WittSubspaceNs122 dep → ℝ≥0) (β : WittSubspaceNs122 dep) (j : Fin n) :
    wt dep s t ((β, false), j) = artinGaloisDef_1548 (coreArithmeticDef_2498 hd β) (s β) j := by
  simp [convex_measure_lt_lem_154 hd, convexMeasureDef_292, IsCoreArithmeticLePred254]

theorem convex_measure_eq_lem_356 (hd : ∀ l, dep l ≤ n) (s t : WittSubspaceNs122 dep → ℝ≥0) (β : WittSubspaceNs122 dep) (j : Fin n) :
    wt dep s t ((β, true), j) = artinGaloisDef_1548 (coreArithmeticDef_2498 hd β) (t β) j := by
  simp [convex_measure_lt_lem_154 hd, convexMeasureDef_292, IsCoreArithmeticLePred254]

theorem polynomial_rings_eq_lem_3104 (s s' t t' : WittSubspaceNs122 dep → ℝ≥0) : wt dep (n := n) (s + s') (t + t') = wt dep s t + wt dep s' t' := by
  funext q
  simp only [wt, Pi.add_apply]
  split_ifs <;> simp

theorem convex_measure_iff_lem_16 (ξ : ℝ≥0) (s t : WittSubspaceNs122 dep → ℝ≥0) : wt dep (n := n) (ξ • s) (ξ • t) = ξ • wt dep s t := by
  funext q
  simp only [wt, Pi.smul_apply]
  split_ifs <;> simp

theorem convex_measure_iff_lem_14 (hd : ∀ l, dep l ≤ n) {s t : WittSubspaceNs122 dep → ℝ≥0} : wt dep (n := n) s t = 0 ↔ s = 0 ∧ t = 0 := by
  refine ⟨fun h => ⟨funext fun β => ?_, funext fun β => ?_⟩, ?_⟩
  · simpa [convex_measure_eq_lem_6214 hd, artinGaloisDef_1548] using congrFun h ((β, false), coreArithmeticDef_2498 hd β)
  · simpa [convex_measure_eq_lem_356 hd, artinGaloisDef_1548] using congrFun h ((β, true), coreArithmeticDef_2498 hd β)
  · rintro ⟨rfl, rfl⟩
    funext q
    simp [wt]

def IsCoreArithmeticIffPred106 (ϖ : ι) (h1 : dep ϖ = 1) : WittSubspaceNs122 dep := ⟨(ϖ, 0), show 0 < dep ϖ by omega⟩

theorem core_arithmetic_iff_lem_226 {ϖ : ι} (h1 : dep ϖ = 1) {β : WittSubspaceNs122 dep} : WittSubspaceNs122.core_arithmetic_mem_lem_6 β = ϖ ↔ β = IsCoreArithmeticIffPred106 ϖ h1 := by
  obtain ⟨⟨l, j⟩, hj⟩ := β
  change l = ϖ ↔ _
  constructor
  · rintro rfl
    have hj' : j < dep l := hj
    have : j = 0 := by omega
    subst this
    rfl
  · intro e
    exact congrArg (fun b : WittSubspaceNs122 dep => b.1.1) e

theorem core_arithmetic_prop_lem_2660 (hd : ∀ l, dep l ≤ n) {ϖ : ι} (h1 : dep ϖ = 1) {s : WittSubspaceNs122 dep → ℝ≥0}
    (hs : ∀ β, s β = if WittSubspaceNs122.core_arithmetic_mem_lem_6 β = ϖ then 1 else 0) :
    wt dep (n := n) s 0 = fun p => if p.1 = (IsCoreArithmeticIffPred106 ϖ h1, false) then artinGaloisDef_1548 (coreArithmeticDef_2498 hd (IsCoreArithmeticIffPred106 ϖ h1)) 1 p.2 else 0 := by
  funext ⟨⟨β, b⟩, j⟩
  cases b
  · by_cases hβ : β = IsCoreArithmeticIffPred106 ϖ h1 <;> simp [convex_measure_eq_lem_6214 hd, hs, core_arithmetic_iff_lem_226 h1, hβ, artinGaloisDef_1548]
  · simp [wt]

end Weights

theorem core_arithmetic_prop_of_log_abs_lem {R : ConvexMeasureNs2052} {X : convexMeasureDef_416} (h : R.ConvexMeasureNs40 X R.logDef_22) {u : convexMeasureDef_58} (hu : R.ConvexMeasureNs88 u)
    (h0 : R.matrix_linear_le_lem_4 (fun i => Real.log (max 1 |(u i : ℝ)|)) = 0) : R.ConvexMeasurePermNs (u • X) := fun ε hε => by
  refine ConvexMeasureNs1616.convex_measure_prop_of_abs_lem_28 h.IsPolynomialRingsLePred _ ?_
  filter_upwards [MatrixLinearNs1650.ConvexMeasureFramesNs.exp_abs_eventually_of_tendsto_log_lem (MatrixLinearNs1650.ConvexMeasureFramesNs.tendsto_log_abs_eq_lem hu) (h0.trans_lt hε),
    ConvexMeasureNs2052.tendsto_abs_eventually_lem_2.eventually_ge_atTop 1] with i hi matrix_eq_zero_lem_168
  refine le_trans ?_ hi
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) matrix_eq_zero_lem_168

end Arithmetic2.G
