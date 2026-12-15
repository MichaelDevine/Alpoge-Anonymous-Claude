module

public import Proofs.ConvexMeasure.HeightsAbs
public import Proofs.CoreArithmetic.MatrixLinearNs1650PrimeZmod28
import Proofs.ConvexMeasure.ConvexMeasureFramesNsFramesAbsLt332

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs1650
open Heights ConvexMeasureFramesNs

def card_prod_le_lem_38 (R : ConvexMeasureNs2052) (τ : Fin 7 → ℝ≥0) : MatrixLinearNs1586 R.n → ℕ → ℝ
  | (β, false) => fun i => τ β.core_arithmetic_mem_lem_6 * R.J i
  | (_, true) => R.logDef_22

variable {R : ConvexMeasureNs2052} {τ : Fin 7 → ℝ≥0} {Z : MatrixLinearNs1586 R.n → convexMeasureDef_416} {y : ArtinGaloisNs1088 convexMeasureDef_58}

private theorem convex_measure_eq_lem_3474 (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (α : MatrixLinearNs1586 R.n) :
    R.ConvexMeasureNs764 (card_prod_le_lem_38 R τ α) ∧ R.matrix_linear_le_lem_4 (card_prod_le_lem_38 R τ α) = IsCoreArithmeticExistsPred22 (fun β => τ β.core_arithmetic_mem_lem_6) 0 α := by
  obtain ⟨β, _ | _⟩ := α
  exacts [convex_measure_eq_lem_4292 (hτ β.core_arithmetic_mem_lem_6).1 (hτ β.core_arithmetic_mem_lem_6).2, convex_measure_eq_zero_lem_470]

theorem convex_measure_exists_lem_122 (R : ConvexMeasureNs2052) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) : ∃ Z, R.ConvexMeasureNs52 Z (card_prod_le_lem_38 R τ) := by
  obtain ⟨Z, IsConvexMeasureExistsPred82, -⟩ := ConvexMeasureNs2052.convex_measure_eq_lem_696 (Z := fun e : Empty => e.elim) (fun e => e.elim)
    fun α => (convex_measure_eq_lem_3474 hτ α).1
  exact ⟨Z, IsConvexMeasureExistsPred82⟩

theorem convex_measure_lt_lem_306 (hτ : ∀ l, 0 < τ l) (y : ArtinGaloisNs1088 ℤ) : ConvexMeasureNs1540 R τ fun l => (y l : convexMeasureDef_58) := by
  refine fun l => ⟨ConvexMeasureNs2052.abs_eq_lem_138 _, ?_⟩
  exact (ConvexMeasureNs2052.artin_galois_eventually_lem_6 (tendsto_log_abs_eq_lem_6 (y l))).trans_lt (hτ l)

theorem convex_measure_eq_lem_3344 (hτ : ∀ l, 0 < τ l) : ConvexMeasureNs1540 R τ 0 := convex_measure_lt_lem_306 hτ 0

private theorem convex_measure_prop_lem_932 (hy : ConvexMeasureNs1540 R τ y) {V : MatrixLinearNs1586 R.n → convexMeasureDef_416} (h : R.ConvexMeasureNs52 V (card_prod_le_lem_38 R τ)) (β : WittSubspaceNs122 R.n) :
    R.ConvexMeasureNs52 (ConvexMeasureNs1616.wittSubspaceDef_454 (β, false) (β, true) (y β.core_arithmetic_mem_lem_6) V) (card_prod_le_lem_38 R τ) :=
  ConvexMeasureNs1616.convex_measure_prop_of_exp_abs_lem_4 h (by simp) (exp_abs_eventually_of_tendsto_log_lem (tendsto_log_abs_eq_lem (hy β.core_arithmetic_mem_lem_6).1) (hy β.core_arithmetic_mem_lem_6).2)

theorem convex_measure_eq_lem_1368 (h : R.ConvexMeasureNs52 Z (card_prod_le_lem_38 R τ)) (hy : ConvexMeasureNs1540 R τ y) : R.ConvexMeasureNs52 (matrix_linear_exists_lem y Z) (card_prod_le_lem_38 R τ) :=
  convex_measure_prop_lem_1360 (P := fun V => R.ConvexMeasureNs52 V (card_prod_le_lem_38 R τ)) h fun _ β hV => convex_measure_prop_lem_932 hy hV β

theorem convex_measure_eq_lem_3522 {E} (h : R.ConvexMeasureNs1482 Z E) : R.ConvexMeasureNs1482 (matrix_linear_exists_lem y Z) fun p => matrix_linear_exists_lem (tensor_liouville_le_lem_2 p.1 ((p.2 : ℕ) ^ R.n) y) (E p) := by
  have := ConvexMeasureIndexNs.convex_measure_eq_of_prime_surj_lem h (Z' := matrix_linear_exists_lem y Z) (fun p => convexMeasureDef_576 (tensor_liouville_le_lem_2 p.1 ((p.2 : ℕ) ^ R.n) y))
    (Eventually.of_forall fun _ => surj_iff_lem_34 _) fun p ω => by
      funext ⟨β, b⟩
      cases b <;> simp [convexMeasureDef_576, matrix_linear_exists_lem, tensor_liouville_le_lem_2]
  convert this using 1
  funext p ⟨β, b⟩ ω
  cases b <;> rfl

variable {a b c : ℕ → ℕ} (W : ConvexMeasureNs908 R a b c)

def convexMeasureDef_606 (Z : MatrixLinearNs1586 R.n → convexMeasureDef_416) (y : ArtinGaloisNs1088 convexMeasureDef_58) (s t : WittSubspaceNs122 R.n → ℝ≥0) : W.X := W.K (matrix_linear_exists_lem y Z) (wt s t)

def IsConvexMeasureLtPred (τ : Fin 7 → ℝ≥0) (Z : MatrixLinearNs1586 R.n → convexMeasureDef_416) (y : ArtinGaloisNs1088 convexMeasureDef_58) : W.X := convexMeasureDef_606 W Z y (fun β => τ β.core_arithmetic_mem_lem_6) 0

variable {W} (hn : 0 < R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (h : R.ConvexMeasureNs52 Z (card_prod_le_lem_38 R τ)) (hy : ConvexMeasureNs1540 R τ y)
include hn hτ h

section
include hy

theorem convex_measure_eq_lem_5718 (s s' t t' : WittSubspaceNs122 R.n → ℝ≥0) : convexMeasureDef_606 W Z y (s + s') (t + t') = convexMeasureDef_606 W Z y s t ⊞ convexMeasureDef_606 W Z y s' t' := by
  rw [convexMeasureDef_606, polynomial_rings_eq_lem_3104, W.toConvexMeasureNs1562.convex_measure_eq_lem_4970 (.convex_measure_eq_lem_6540 (convex_measure_eq_lem_1368 h hy)), convexMeasureDef_606, convexMeasureDef_606]

theorem convex_measure_iff_lem_204 (ξ : ℝ≥0) (s t : WittSubspaceNs122 R.n → ℝ≥0) : convexMeasureDef_606 W Z y (ξ • s) (ξ • t) = ξ • convexMeasureDef_606 W Z y s t := by
  rw [convexMeasureDef_606, convex_measure_iff_lem_16, W.toConvexMeasureNs1562.convex_measure_eq_lem_2714 (.convex_measure_eq_lem_6540 (convex_measure_eq_lem_1368 h hy)), convexMeasureDef_606]

theorem convex_measure_iff_lem_350 {s t : WittSubspaceNs122 R.n → ℝ≥0} : convexMeasureDef_606 W Z y s t = 0 ↔ s = 0 ∧ t = 0 := by
  rw [← convex_measure_iff_lem_14 hn]
  refine ⟨convex_measure_eq_zero_lem_552 W.toConvexMeasureNs1562 (.convex_measure_eq_lem_6540 (convex_measure_eq_lem_1368 h hy)), fun e => ?_⟩
  rw [convexMeasureDef_606, e, W.toConvexMeasureNs1562.convex_measure_eq_zero_lem_518 (.convex_measure_eq_lem_6540 (convex_measure_eq_lem_1368 h hy))]

theorem convex_measure_eq_lem_176 {s t : WittSubspaceNs122 R.n → ℝ≥0} (hst : ∀ β, s β ≤ t β ∨ y β.core_arithmetic_mem_lem_6 = 0) : convexMeasureDef_606 W Z y s t = convexMeasureDef_606 W Z 0 s t := by
  rw [convexMeasureDef_606, convexMeasureDef_606, abs_lt_lem_332]
  refine (convex_measure_prop_lem_1360 (P := fun V => R.ConvexMeasureNs52 V (card_prod_le_lem_38 R τ) ∧ W.K V (wt s t) = W.K Z (wt s t)) ⟨h, rfl⟩
    fun V β ⟨hV, e⟩ => ⟨convex_measure_prop_lem_932 hy hV β, ?_⟩).2
  rw [← e, ConvexMeasureNs1616.wittSubspaceDef_454]
  rcases hst β with le | zero
  · have size := (convex_measure_prop_lem_932 hy hV β).core_arithmetic_prop_lem_3572 (β, false)
    rw [ConvexMeasureNs1616.wittSubspaceDef_454, Function.update_self] at size
    have := W.convex_measure_eq_lem_7280 V (β, false) (β, true) 1 (y β.core_arithmetic_mem_lem_6) (wt s t) (by simp) (ConvexMeasureNs1562.ConvexMeasureNs1988.convex_measure_eq_lem_6540 hV).1 hV.convex_measure_eq_lem_3992
      (ConvexMeasureNs2052.abs_eq_lem_138 1) (hy β.core_arithmetic_mem_lem_6).1 (by simp) ⟨_, by rwa [one_smul]⟩ fun l => by
        simpa only [convex_measure_eq_lem_6214 hn, convex_measure_eq_lem_356 hn] using convex_measure_le_lem_3680 _ le l
    rwa [one_smul] at this
  · rw [zero, zero_smul, add_zero, Function.update_eq_self]

theorem convex_measure_eq_zero_lem_448 (s t : WittSubspaceNs122 R.n → ℝ≥0) : W.D (convexMeasureDef_606 W Z y s t) = tensorLiouvilleDef_126 (convexMeasureDef_606 W Z y s t) (IsConvexMeasureLtPred W τ Z y) := by
  rw [IsConvexMeasureLtPred, convexMeasureDef_606, convexMeasureDef_606, convex_measure_lt_lem_154 hn (fun β => τ β.core_arithmetic_mem_lem_6) 0]
  refine W.convex_measure_eq_lem_3438 hn (convex_measure_eq_lem_1368 h hy) _ (fun α => (convex_measure_eq_lem_3474 hτ α).2.symm) fun α j hj => .inl ?_
  rw [convex_measure_lt_lem_154 hn]
  exact ite_eq_right hj.ne'

theorem convex_measure_eq_zero_lem_662 (s t : WittSubspaceNs122 R.n → ℝ≥0) : tensorLiouvilleDef_126 (convexMeasureDef_606 W Z y s 0) (convexMeasureDef_606 W Z y 0 t) = 0 := by
  rw [convexMeasureDef_606, convexMeasureDef_606, W.toConvexMeasureNs1562.convex_measure_prop_of_sum_lem_8 (.convex_measure_eq_lem_6540 (convex_measure_eq_lem_1368 h hy))]
  refine Finset.sum_eq_zero fun ⟨β, b⟩ _ => ?_
  cases b <;> simp [wt]

theorem convex_measure_eq_lem_1272 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (hd : 𝔭.depth R = 1) : W.toConvexMeasureNs1562.Top 𝔭 (IsConvexMeasureLtPred W τ Z y) := by
  let e : WittSubspaceNs122 R.n ↪ MatrixLinearNs1586 R.n := ⟨fun β => (β, false), fun _ _ e => congrArg Prod.fst e⟩
  have lin_indep_exists_lem := ConvexMeasureNs1562.ConvexMeasureNs1988.convex_measure_eq_lem_6540 (convex_measure_eq_lem_1368 h hy)
  have off : ∀ p, p.1 ∉ Set.range e → wt (fun β => τ β.core_arithmetic_mem_lem_6) 0 p = 0 := by
    rintro ⟨⟨β, _ | _⟩, j⟩ hp
    · exact absurd ⟨β, rfl⟩ hp
    · simp [wt]
  rw [IsConvexMeasureLtPred, convexMeasureDef_606, W.convex_measure_eq_lem_2208 _ e _ lin_indep_exists_lem.1 lin_indep_exists_lem.2 off, convex_measure_lt_lem_154 hn]
  exact W.convex_measure_prop_lem_1546 hn h_step_hyp_14842 hd ((convex_measure_eq_lem_1368 h hy).comp e) (nat_deg_exists_lem hn) (t := fun β => τ β.core_arithmetic_mem_lem_6)
    fun β => ⟨(hτ β.core_arithmetic_mem_lem_6).1, (convex_measure_eq_lem_3474 hτ (β, false)).2.symm⟩

omit hτ in
theorem convex_measure_prop_lem_1290 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (hd : 0 < 𝔭.depth R) (s s' t t' : WittSubspaceNs122 R.n → ℝ≥0) :
    W.toConvexMeasureNs1562.ConvexMeasureNs108 𝔭 (convexMeasureDef_606 W Z y s t) (convexMeasureDef_606 W Z y s' t') :=
  W.toConvexMeasureNs1562.convex_measure_prop_lem_492 h_step_hyp_14842 (.convex_measure_eq_lem_6540 (convex_measure_eq_lem_1368 h hy))
    (W.convex_measure_eq_lem_6154 hn h_step_hyp_14842 hd _ _ (convex_measure_eq_lem_1368 h hy) fun _ => trivial) _ _

theorem convex_measure_eq_lem_4772 {u : ℕ → ℕ} (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) (hd : 0 < (CoreArithmeticNs226.fin u).depth R)
    (h2 : 2 * (CoreArithmeticNs226.fin u).depth R < τ 6) (e : y 6 = IsAbelianHeightsLePred24 u) {s : WittSubspaceNs122 R.n → ℝ≥0}
    (hs : ∀ β, s β = if WittSubspaceNs122.core_arithmetic_mem_lem_6 β = 6 then 1 else 0) :
    W.ν (.fin u) (convexMeasureDef_606 W Z y s 0) = W.ν (.fin u) (convexMeasureDef_606 W Z 0 s 0) := by
  have small : R.ConvexMeasurePermNs (Z (none, true)) := by simpa using convex_measure_eq_lem_6306 (h.core_arithmetic_prop_lem_3572 (none, true)) 1
  have indep := convex_measure_eq_lem_1566 h (α := (none, false)) (γ := (none, true)) (by simp) 1
  rw [one_smul] at indep
  have := W.convex_measure_eq_lem_628 hu hd (o := nat_deg_exists_lem hn none) rfl (h.core_arithmetic_prop_lem_3572 (none, false))
    (h2.trans_eq (convex_measure_eq_lem_3474 hτ (none, false)).2.symm) (h.1 (none, true)) indep small
  rw [convexMeasureDef_606, convexMeasureDef_606, abs_lt_lem_332, convex_measure_eq_lem_544 hn hs, W.toConvexMeasureNs1562.convex_measure_eq_lem_376 (.convex_measure_eq_lem_6540 (convex_measure_eq_lem_1368 h hy)),
    W.toConvexMeasureNs1562.convex_measure_eq_lem_376 (.convex_measure_eq_lem_6540 h)]
  rw [← e] at this
  exact this

end

theorem convex_measure_eq_lem_7344 (hs : W.toConvexMeasureNs1562.CoreArithmeticNs3364) {u : ℕ → ℕ} (hu : (CoreArithmeticNs226.inf u).ConvexMeasureSitesNs2 R) (hd : (CoreArithmeticNs226.inf u).depth R = 1)
    (y : ArtinGaloisNs1088 ℤ) : W.ν (.inf u) (IsConvexMeasureLtPred W τ Z fun l => (y l : convexMeasureDef_58)) = W.ν (.inf u) (IsConvexMeasureLtPred W τ Z 0) := by
  have hy := convex_measure_lt_lem_306 (R := R) (fun l => (hτ l).1) y
  rw [IsConvexMeasureLtPred, IsConvexMeasureLtPred, convexMeasureDef_606, convexMeasureDef_606, abs_lt_lem_332]
  set w := wt (fun β : WittSubspaceNs122 R.n => τ β.core_arithmetic_mem_lem_6) 0 with hw
  refine (convex_measure_prop_lem_1360 (P := fun V => R.ConvexMeasureNs52 V (card_prod_le_lem_38 R τ) ∧ W.ν (.inf u) (W.K V w) = W.ν (.inf u) (W.K Z w))
    ⟨h, rfl⟩ fun V β ⟨hV, e⟩ => ⟨convex_measure_prop_lem_932 hy hV β, ?_⟩).2
  have one := W.convex_measure_prop_lem_1784 hn hs hu hd (nat_deg_exists_lem hn β) (hV.core_arithmetic_prop_lem_3572 (β, false)) (hτ β.core_arithmetic_mem_lem_6).1
    (convex_measure_eq_lem_3474 hτ (β, false)).2.ge (fun i => (hV.1 (β, true) i).comp (y β.core_arithmetic_mem_lem_6 * ·))
    (convex_measure_eq_lem_1566 hV (γ := (β, true)) (by simp) (y β.core_arithmetic_mem_lem_6)) (convex_measure_eq_lem_6306 (hV.core_arithmetic_prop_lem_3572 (β, true)) _)
  have all := W.toConvexMeasureNs1562.convex_measure_le_lem_4346 hu (W.convex_measure_eq_lem_6154 hn hu (hd ▸ one_pos)) (fun _ => trivial) (β, false) hV
    (convex_measure_prop_lem_932 hy hV β) w (convex_measure_eq_lem_6214 hn _ _ β) (dist_eq_zero.2 one.symm).le
  rw [← e, eq_comm, ConvexMeasureNs1616.wittSubspaceDef_454]
  simpa using all

end PlacedTensorLiouville.MatrixLinearNs1650
