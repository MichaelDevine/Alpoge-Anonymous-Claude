module

public import Proofs.CoreArithmetic.CoreArithmeticNs2722CoreArithmetic448Part2
import Proofs.CombinatoricsGraph.CoreArithmeticNs2722CardAbsEq
import Proofs.CoreArithmetic.CoreArithmeticNs2722TendstoLogLePart2
import Proofs.CoreArithmetic.CoreArithmeticNs2722CoreArithmeticEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2722CoreArithmeticNePart2
import Proofs.ConvexMeasure.CoreArithmeticNs2722ConvexMeasureLePart2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2722
variable {V X I G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I]
  [Nonempty I] [Group G] [MulAction G I] [MulAction.IsPretransitive G I]
variable (F : Flat) {T : (V → X) → ℚ} {u : V} {c : X → I} {y : V → EuclideanPlaneR2} {a p b : EuclideanPlaneR2}

theorem log_card_le_lem_116 (hG : ConvexMeasureNs1152 G T u c) (h0 : T ≠ 0) (ha : a ∈ segment ℝ (y u) p)
    (hp : p ∈ segment ℝ (y u) b) (mid : p = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) {R : ℕ}
    (hR : Fintype.card I < 2 ^ R) :
    (F.g (coreArithmeticDef_2770 p y) - F.g (coreArithmeticDef_2770 a y)) * Real.log (Fintype.card I) -
        (F.g (coreArithmeticDef_2770 p y) * Real.log 2 + 2 * F.g (coreArithmeticDef_2770 p y) * Real.log R) ≤
      F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_448 T u c) (coreArithmeticDef_2770 b y)) -
        F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_448 T u c) (coreArithmeticDef_2770 p y)) := by
  obtain ⟨m, w, A, h_le_hyp_4158, h_ne_zero_hyp_884, hA, hinj⟩ := card_exists_lem_56 G I
  have hm : 0 < m := by have := Fintype.card_pos (α := I); omega
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have h_exp_le_hyp_16 := (convex_eq_lem_6 F (mvpolyPolyDef_18 w T u c) (coreArithmeticDef_2770 p y)).2 (Set.mem_univ a)
    (Set.mem_univ b) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [← mid, smul_eq_mul] at h_exp_le_hyp_16
  have hmid := log_card_le_lem_108 F.toLogPlacedTensorCost w u c y p A hinj fun j =>
    log_ne_zero_of_card_lem F.toLogPlacedTensorCost u c hG h0 (hA j) hR (coreArithmeticDef_2770 p y)
  have h1 := log_card_le_lem_18 F.toLogPlacedTensorCost w T u c y a p
  have h2 := log_card_le_lem_270 F.toLogPlacedTensorCost w T u c y b p hG
  have h3 := polynomial_rings_le_lem_14 T u c F ha
  have h4 := core_arithmetic_eq_lem_7954 T u c F.toLogPlacedTensorCost y b p
  have h5 := polynomial_rings_le_lem_14 T u c F hp
  rw [Fintype.card_fin] at h1 h2 hmid
  have l1 : Real.log m ≤ Real.log (Fintype.card I) :=
    Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h_ne_zero_hyp_884)
  have sqrtNormIntegralDef : Real.log (Fintype.card I) ≤ Real.log 2 + Real.log m := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast h_le_hyp_4158)
  nlinarith [mul_le_mul_of_nonneg_left l1 (F.log_le_lem_16 (coreArithmeticDef_2770 a y)),
    mul_le_mul_of_nonneg_left sqrtNormIntegralDef (F.log_le_lem_16 (coreArithmeticDef_2770 p y))]

omit [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Nonempty I]
  [MulAction.IsPretransitive G I] in
theorem ConvexMeasureNs1152.tensorPower (hG : ConvexMeasureNs1152 G T u c) (k : ℕ) :
    ConvexMeasureNs1152 (Fin k → G) (tensorPower k T) u fun (x : Fin k → X) n => c (x n) := by
  intro g
  choose r hr hc using fun n => hG (g n)
  exact ⟨fun v x n => r n v (x n), fun x => Fintype.prod_congr _ _ fun n => hr n _,
    fun x => funext fun n => hc n (x n)⟩

omit [Nonempty I] in
theorem core_arithmetic_eq_lem_4612 (T : (V → X) → ℚ) (u : V) (c : X → I) (y' : Option V → EuclideanPlaneR2) (k : ℕ) :
    F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_448 (tensorPower k T) u fun (x : Fin k → X) n => c (x n)) y') =
      k * F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_448 T u c) y') := by
  rw [← F.pow]
  refine (F.congr (CoreArithmeticNs1324.core_arithmetic_prop_lem_14 (fun _ => Equiv.arrowProdEquivProdArrow _ _ _)
    fun x => ?_) y').symm
  simp [tensorPower, coreArithmeticDef_448, Finset.prod_ite_zero, funext_iff]

theorem matrix_linear_eq_lem_192 (hG : ConvexMeasureNs1152 G T u c) (h0 : T ≠ 0) (ha : a ∈ segment ℝ (y u) p)
    (hp : p ∈ segment ℝ (y u) b) (mid : p = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) :
    (F.g (coreArithmeticDef_2770 p y) - F.g (coreArithmeticDef_2770 a y)) * Real.log (Fintype.card I) ≤
      F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_448 T u c) (coreArithmeticDef_2770 b y)) -
        F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_448 T u c) (coreArithmeticDef_2770 p y)) := by
  have gp := F.log_le_lem_16 (coreArithmeticDef_2770 p y)
  suffices h : (F.g (coreArithmeticDef_2770 p y) - F.g (coreArithmeticDef_2770 a y)) * Real.log (Fintype.card I) -
      (F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_448 T u c) (coreArithmeticDef_2770 b y)) -
        F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_448 T u c) (coreArithmeticDef_2770 p y))) ≤ 0 by linarith
  refine tendsto_log_le_lem_2 (C := F.g (coreArithmeticDef_2770 p y) * (Real.log 2 + 2 * Real.log (Fintype.card I)))
    (D := 2 * F.g (coreArithmeticDef_2770 p y)) fun k hk => ?_
  have : MulAction.IsPretransitive (Fin k → G) (Fin k → I) :=
    ⟨fun x z => ⟨fun n => (MulAction.exists_smul_eq G (x n) (z n)).choose,
      funext fun n => (MulAction.exists_smul_eq G (x n) (z n)).choose_spec⟩⟩
  have hR : Fintype.card (Fin k → I) < 2 ^ (Fintype.card I * k) := by
    rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
  have := log_card_le_lem_116 F (hG.tensorPower k) (core_arithmetic_ne_zero_lem_650 h0 k) ha hp mid hR
  rw [core_arithmetic_eq_lem_4612, core_arithmetic_eq_lem_4612, Fintype.card_fun, Fintype.card_fin] at this
  push_cast at this
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity)] at this
  nlinarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2722
