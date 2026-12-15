import Proofs.CoreArithmetic.GFramesAbsLt332
import Proofs.ConvexMeasure.MatrixLinearNs1650CardProdLePart2

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.G
open PlacedTensorLiouville PlacedTensorLiouville.Heights
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureFramesNs (tendsto_log_abs_eq_lem tendsto_log_abs_eq_lem_6 exp_abs_eventually_of_tendsto_log_lem convex_measure_eq_zero_lem_470 convex_measure_eq_lem_4292
  convex_measure_eq_lem_1566 convex_measure_eq_lem_6306)

variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

def absDef_300 (R : ConvexMeasureNs2052) (τ : ι → ℝ≥0) : MatrixLinearNs1586 dep → ℕ → ℝ
  | (β, false) => fun i => τ (WittSubspaceNs122.core_arithmetic_mem_lem_6 β) * R.J i
  | (_, true) => R.logDef_22

variable {dep} {R : ConvexMeasureNs2052} {τ : ι → ℝ≥0} {Z : MatrixLinearNs1586 dep → convexMeasureDef_416} {y : ι → convexMeasureDef_58}

theorem convex_measure_eq_lem_3474 (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (α : MatrixLinearNs1586 dep) :
    R.ConvexMeasureNs764 (absDef_300 dep R τ α) ∧ R.matrix_linear_le_lem_4 (absDef_300 dep R τ α) = IsCoreArithmeticLePred254 (fun β => τ (WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) 0 α := by
  obtain ⟨β, _ | _⟩ := α
  exacts [convex_measure_eq_lem_4292 (hτ (WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).1 (hτ (WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).2, convex_measure_eq_zero_lem_470]

variable (dep) in
theorem convex_measure_exists_lem_122 (R : ConvexMeasureNs2052) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) : ∃ Z : MatrixLinearNs1586 dep → convexMeasureDef_416, R.ConvexMeasureNs52 Z (absDef_300 dep R τ) := by
  obtain ⟨Z, IsConvexMeasureExistsPred82, -⟩ := ConvexMeasureNs2052.convex_measure_eq_lem_696 (Z := fun e : Empty => e.elim) (fun e => e.elim)
    fun α => (convex_measure_eq_lem_3474 (dep := dep) (R := R) hτ α).1
  exact ⟨Z, IsConvexMeasureExistsPred82⟩

theorem convex_measure_lt_lem_306 (hτ : ∀ l, 0 < τ l) (y : ι → ℤ) : MatrixLinearNs106 R τ fun l => (y l : convexMeasureDef_58) := by
  refine fun l => ⟨ConvexMeasureNs2052.abs_eq_lem_138 _, ?_⟩
  exact (ConvexMeasureNs2052.artin_galois_eventually_lem_6 (tendsto_log_abs_eq_lem_6 (y l))).trans_lt (NNReal.coe_pos.2 (hτ l))

theorem convex_measure_eq_lem_3344 (hτ : ∀ l, 0 < τ l) : MatrixLinearNs106 R τ (0 : ι → convexMeasureDef_58) := convex_measure_lt_lem_306 hτ 0

theorem core_arithmetic_eq_lem_396 (hτ : ∀ l, 0 < τ l) {x : ι → convexMeasureDef_58} (h : IsLogAbsZmodEqZeroPred R x) : MatrixLinearNs106 R τ x :=
  fun l => ⟨(h l).1, (h l).2.trans_lt (NNReal.coe_pos.2 (hτ l))⟩

theorem mvpoly_poly_prop_lem_94 (y : ι → ℤ) : IsLogAbsZmodEqZeroPred R fun l => (y l : convexMeasureDef_58) :=
  fun l => ⟨ConvexMeasureNs2052.abs_eq_lem_138 _, ConvexMeasureNs2052.artin_galois_eventually_lem_6 (tendsto_log_abs_eq_lem_6 (y l))⟩

theorem convex_measure_prop_lem_932 (hy : MatrixLinearNs106 R τ y) {V : MatrixLinearNs1586 dep → convexMeasureDef_416} (h : R.ConvexMeasureNs52 V (absDef_300 dep R τ)) (β : WittSubspaceNs122 dep) :
    R.ConvexMeasureNs52 (ConvexMeasureNs1616.wittSubspaceDef_454 (β, false) (β, true) (y (WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) V) (absDef_300 dep R τ) :=
  ConvexMeasureNs1616.convex_measure_prop_of_exp_abs_lem_4 h (by simp) (exp_abs_eventually_of_tendsto_log_lem (tendsto_log_abs_eq_lem (hy (WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).1) (hy (WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).2)

theorem convex_measure_eq_lem_1368 (h : R.ConvexMeasureNs52 Z (absDef_300 dep R τ)) (hy : MatrixLinearNs106 R τ y) : R.ConvexMeasureNs52 (matrix_linear_exists_lem dep y Z) (absDef_300 dep R τ) :=
  convex_measure_prop_lem_1360 (P := fun V => R.ConvexMeasureNs52 V (absDef_300 dep R τ)) h fun _ β hV => convex_measure_prop_lem_932 hy hV β

theorem convex_measure_eq_lem_3522 {E} (h : R.ConvexMeasureNs1482 Z E) :
    R.ConvexMeasureNs1482 (matrix_linear_exists_lem dep y Z) fun p => matrix_linear_exists_lem dep (IsMvpolyPolyValLePred2 p.1 ((p.2 : ℕ) ^ R.n) y) (E p) := by
  have := ConvexMeasureIndexNs.convex_measure_eq_of_prime_surj_lem h (Z' := matrix_linear_exists_lem dep y Z) (fun p => coreArithmeticDef_638 (IsMvpolyPolyValLePred2 p.1 ((p.2 : ℕ) ^ R.n) y))
    (Eventually.of_forall fun _ => surj_iff_lem_34 _) fun p ω => by
      funext ⟨β, b⟩
      cases b <;> simp [coreArithmeticDef_638, matrix_linear_exists_lem, IsMvpolyPolyValLePred2]
  convert this using 1
  funext p ⟨β, b⟩ ω
  cases b <;> rfl

variable {a b c : ℕ → ℕ} (W : ConvexMeasureNs908 R a b c)

variable (dep) in
def coreArithmeticDef_2142 (Z : MatrixLinearNs1586 dep → convexMeasureDef_416) (y : ι → convexMeasureDef_58) (s t : WittSubspaceNs122 dep → ℝ≥0) : W.X := W.K (matrix_linear_exists_lem dep y Z) (wt dep s t)

variable (dep) in
def IsCoreArithmeticLePred286 (τ : ι → ℝ≥0) (Z : MatrixLinearNs1586 dep → convexMeasureDef_416) (y : ι → convexMeasureDef_58) : W.X := coreArithmeticDef_2142 dep W Z y (fun β => τ (WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) 0

variable {W} (hn : 0 < R.n) (hd : ∀ l, dep l ≤ R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (h : R.ConvexMeasureNs52 Z (absDef_300 dep R τ))
  (hy : MatrixLinearNs106 R τ y)
include hn hd hτ h

section
include hy

theorem convex_measure_eq_lem_5718 (s s' t t' : WittSubspaceNs122 dep → ℝ≥0) :
    coreArithmeticDef_2142 dep W Z y (s + s') (t + t') = coreArithmeticDef_2142 dep W Z y s t ⊞ coreArithmeticDef_2142 dep W Z y s' t' := by
  rw [coreArithmeticDef_2142, polynomial_rings_eq_lem_3104, W.toConvexMeasureNs1562.convex_measure_eq_lem_4970 (.convex_measure_eq_lem_6540 (convex_measure_eq_lem_1368 h hy)), coreArithmeticDef_2142, coreArithmeticDef_2142]

theorem convex_measure_iff_lem_204 (ξ : ℝ≥0) (s t : WittSubspaceNs122 dep → ℝ≥0) : coreArithmeticDef_2142 dep W Z y (ξ • s) (ξ • t) = ξ • coreArithmeticDef_2142 dep W Z y s t := by
  rw [coreArithmeticDef_2142, convex_measure_iff_lem_16, W.toConvexMeasureNs1562.convex_measure_eq_lem_2714 (.convex_measure_eq_lem_6540 (convex_measure_eq_lem_1368 h hy)), coreArithmeticDef_2142]

theorem convex_measure_iff_lem_350 {s t : WittSubspaceNs122 dep → ℝ≥0} : coreArithmeticDef_2142 dep W Z y s t = 0 ↔ s = 0 ∧ t = 0 := by
  rw [← convex_measure_iff_lem_14 hd]
  refine ⟨MatrixLinearNs1650.ConvexMeasureFramesNs.convex_measure_eq_zero_lem_552 W.toConvexMeasureNs1562 (.convex_measure_eq_lem_6540 (convex_measure_eq_lem_1368 h hy)), fun e => ?_⟩
  rw [coreArithmeticDef_2142, e, W.toConvexMeasureNs1562.convex_measure_eq_zero_lem_518 (.convex_measure_eq_lem_6540 (convex_measure_eq_lem_1368 h hy))]

theorem convex_measure_eq_lem_176 {s t : WittSubspaceNs122 dep → ℝ≥0} (hst : ∀ β, s β ≤ t β ∨ y (WittSubspaceNs122.core_arithmetic_mem_lem_6 β) = 0) :
    coreArithmeticDef_2142 dep W Z y s t = coreArithmeticDef_2142 dep W Z 0 s t := by
  rw [coreArithmeticDef_2142, coreArithmeticDef_2142, abs_lt_lem_332]
  refine (convex_measure_prop_lem_1360 (P := fun V => R.ConvexMeasureNs52 V (absDef_300 dep R τ) ∧ W.K V (wt dep s t) = W.K Z (wt dep s t)) ⟨h, rfl⟩
    fun V β ⟨hV, e⟩ => ⟨convex_measure_prop_lem_932 hy hV β, ?_⟩).2
  rw [← e, ConvexMeasureNs1616.wittSubspaceDef_454]
  rcases hst β with le | zero
  · have size := (convex_measure_prop_lem_932 hy hV β).core_arithmetic_prop_lem_3572 (β, false)
    rw [ConvexMeasureNs1616.wittSubspaceDef_454, Function.update_self] at size
    have := W.convex_measure_eq_lem_7280 V (β, false) (β, true) 1 (y (WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) (wt dep s t) (by simp) (ConvexMeasureNs1562.ConvexMeasureNs1988.convex_measure_eq_lem_6540 hV).1
      hV.convex_measure_eq_lem_3992 (ConvexMeasureNs2052.abs_eq_lem_138 1) (hy (WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).1 (by simp) ⟨_, by rwa [one_smul]⟩ fun l => by
        simpa only [convex_measure_eq_lem_6214 hd, convex_measure_eq_lem_356 hd] using convex_measure_le_lem_3680 _ le l
    rwa [one_smul] at this
  · rw [zero, zero_smul, add_zero, Function.update_eq_self]

theorem convex_measure_eq_zero_lem_448 (s t : WittSubspaceNs122 dep → ℝ≥0) : W.D (coreArithmeticDef_2142 dep W Z y s t) = tensorLiouvilleDef_126 (coreArithmeticDef_2142 dep W Z y s t) (IsCoreArithmeticLePred286 dep W τ Z y) := by
  rw [IsCoreArithmeticLePred286, coreArithmeticDef_2142, coreArithmeticDef_2142, convex_measure_lt_lem_154 hd (fun β => τ (WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) 0]
  refine W.convex_measure_eq_lem_3438 hn (convex_measure_eq_lem_1368 h hy) _ (fun α => (convex_measure_eq_lem_3474 hτ α).2.symm) fun α j hj => .inl ?_
  rw [convex_measure_lt_lem_154 hd]
  exact ite_eq_right hj.ne'

theorem convex_measure_eq_zero_lem_662 (s t : WittSubspaceNs122 dep → ℝ≥0) : tensorLiouvilleDef_126 (coreArithmeticDef_2142 dep W Z y s 0) (coreArithmeticDef_2142 dep W Z y 0 t) = 0 := by
  rw [coreArithmeticDef_2142, coreArithmeticDef_2142, W.toConvexMeasureNs1562.convex_measure_prop_of_sum_lem_8 (.convex_measure_eq_lem_6540 (convex_measure_eq_lem_1368 h hy))]
  refine Finset.sum_eq_zero fun ⟨β, b⟩ _ => ?_
  cases b <;> simp [wt]

theorem convex_measure_eq_lem_1272 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (core_arithmetic_prop_of_abs_lem_6 : 𝔭.depth R = 1) : W.toConvexMeasureNs1562.Top 𝔭 (IsCoreArithmeticLePred286 dep W τ Z y) := by
  let e : WittSubspaceNs122 dep ↪ MatrixLinearNs1586 dep := ⟨fun β => (β, false), fun _ _ e => congrArg Prod.fst e⟩
  have lin_indep_exists_lem := ConvexMeasureNs1562.ConvexMeasureNs1988.convex_measure_eq_lem_6540 (convex_measure_eq_lem_1368 h hy)
  have off : ∀ p : MatrixLinearNs1586 dep × Fin R.n, p.1 ∉ Set.range e → wt dep (fun β => τ (WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) 0 p = 0 := by
    rintro ⟨⟨β, _ | _⟩, j⟩ hp
    · exact absurd ⟨β, rfl⟩ hp
    · simp [wt]
  rw [IsCoreArithmeticLePred286, coreArithmeticDef_2142, W.convex_measure_eq_lem_2208 _ e _ lin_indep_exists_lem.1 lin_indep_exists_lem.2 off, convex_measure_lt_lem_154 hd]
  exact W.convex_measure_prop_lem_1546 hn h_step_hyp_14842 core_arithmetic_prop_of_abs_lem_6 ((convex_measure_eq_lem_1368 h hy).comp e) (coreArithmeticDef_2498 hd) (t := fun β => τ (WittSubspaceNs122.core_arithmetic_mem_lem_6 β))
    fun β => ⟨(hτ (WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).1, (convex_measure_eq_lem_3474 hτ (β, false)).2.symm⟩

omit hτ in
theorem convex_measure_prop_lem_1290 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (core_arithmetic_prop_of_abs_lem_6 : 0 < 𝔭.depth R) (s s' t t' : WittSubspaceNs122 dep → ℝ≥0) :
    W.toConvexMeasureNs1562.ConvexMeasureNs108 𝔭 (coreArithmeticDef_2142 dep W Z y s t) (coreArithmeticDef_2142 dep W Z y s' t') :=
  W.toConvexMeasureNs1562.convex_measure_prop_lem_492 h_step_hyp_14842 (.convex_measure_eq_lem_6540 (convex_measure_eq_lem_1368 h hy))
    (W.convex_measure_eq_lem_6154 hn h_step_hyp_14842 core_arithmetic_prop_of_abs_lem_6 _ _ (convex_measure_eq_lem_1368 h hy) fun _ => trivial) _ _

theorem convex_measure_eq_lem_4772 {ϖ : ι} (h1 : dep ϖ = 1) {u : ℕ → ℕ} (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) (hdu : 0 < (CoreArithmeticNs226.fin u).depth R)
    (h2 : 2 * (CoreArithmeticNs226.fin u).depth R < τ ϖ) (e : y ϖ = IsAbelianHeightsLePred24 u) {s : WittSubspaceNs122 dep → ℝ≥0}
    (hs : ∀ β, s β = if WittSubspaceNs122.core_arithmetic_mem_lem_6 β = ϖ then 1 else 0) :
    W.ν (.fin u) (coreArithmeticDef_2142 dep W Z y s 0) = W.ν (.fin u) (coreArithmeticDef_2142 dep W Z 0 s 0) := by
  have small : R.ConvexMeasurePermNs (Z (IsCoreArithmeticIffPred106 ϖ h1, true)) := by simpa using convex_measure_eq_lem_6306 (h.core_arithmetic_prop_lem_3572 (IsCoreArithmeticIffPred106 ϖ h1, true)) 1
  have indep := convex_measure_eq_lem_1566 h (α := (IsCoreArithmeticIffPred106 ϖ h1, false)) (γ := (IsCoreArithmeticIffPred106 ϖ h1, true)) (by simp) 1
  rw [one_smul] at indep
  have := W.convex_measure_eq_lem_628 hu hdu (o := coreArithmeticDef_2498 hd (IsCoreArithmeticIffPred106 ϖ h1)) rfl (h.core_arithmetic_prop_lem_3572 (IsCoreArithmeticIffPred106 ϖ h1, false))
    (h2.trans_eq (convex_measure_eq_lem_3474 hτ (IsCoreArithmeticIffPred106 ϖ h1, false)).2.symm) (h.1 (IsCoreArithmeticIffPred106 ϖ h1, true)) indep small
  rw [coreArithmeticDef_2142, coreArithmeticDef_2142, abs_lt_lem_332, core_arithmetic_prop_lem_2660 hd h1 hs, W.toConvexMeasureNs1562.convex_measure_eq_lem_376 (.convex_measure_eq_lem_6540 (convex_measure_eq_lem_1368 h hy)),
    W.toConvexMeasureNs1562.convex_measure_eq_lem_376 (.convex_measure_eq_lem_6540 h)]
  rw [← e] at this
  exact this

end

theorem convex_measure_prop_lem_1784 (hs : W.toConvexMeasureNs1562.CoreArithmeticNs3364) {u : ℕ → ℕ} (hu : (CoreArithmeticNs226.inf u).ConvexMeasureSitesNs2 R) (hdu : (CoreArithmeticNs226.inf u).depth R = 1)
    (hy : IsLogAbsZmodEqZeroPred R y) : W.ν (.inf u) (IsCoreArithmeticLePred286 dep W τ Z y) = W.ν (.inf u) (IsCoreArithmeticLePred286 dep W τ Z 0) := by
  have hy' : MatrixLinearNs106 R τ y := core_arithmetic_eq_lem_396 (fun l => (hτ l).1) hy
  rw [IsCoreArithmeticLePred286, IsCoreArithmeticLePred286, coreArithmeticDef_2142, coreArithmeticDef_2142, abs_lt_lem_332]
  set w := wt dep (n := R.n) (fun β : WittSubspaceNs122 dep => τ (WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) 0 with hw
  refine (convex_measure_prop_lem_1360 (P := fun V => R.ConvexMeasureNs52 V (absDef_300 dep R τ) ∧ W.ν (.inf u) (W.K V w) = W.ν (.inf u) (W.K Z w))
    ⟨h, rfl⟩ fun V β ⟨hV, e⟩ => ⟨convex_measure_prop_lem_932 hy' hV β, ?_⟩).2
  have one := W.convex_measure_prop_lem_1784 hn hs hu hdu (coreArithmeticDef_2498 hd β) (hV.core_arithmetic_prop_lem_3572 (β, false)) (hτ (WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).1
    (convex_measure_eq_lem_3474 hτ (β, false)).2.ge (fun i => (hV.1 (β, true) i).comp (y (WittSubspaceNs122.core_arithmetic_mem_lem_6 β) i * ·))
    (convex_measure_eq_lem_1566 hV (γ := (β, true)) (by simp) (y (WittSubspaceNs122.core_arithmetic_mem_lem_6 β)))
    (core_arithmetic_prop_of_log_abs_lem (hV.core_arithmetic_prop_lem_3572 (β, true)) (hy (WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).1 (hy (WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).2)
  have all := W.toConvexMeasureNs1562.convex_measure_le_lem_4346 hu (W.convex_measure_eq_lem_6154 hn hu (hdu ▸ one_pos)) (fun _ => trivial) (β, false) hV
    (convex_measure_prop_lem_932 hy' hV β) w (convex_measure_eq_lem_6214 hd _ _ β) (dist_eq_zero.2 one.symm).le
  rw [← e, eq_comm, ConvexMeasureNs1616.wittSubspaceDef_454]
  simpa using all

end Arithmetic2.G
