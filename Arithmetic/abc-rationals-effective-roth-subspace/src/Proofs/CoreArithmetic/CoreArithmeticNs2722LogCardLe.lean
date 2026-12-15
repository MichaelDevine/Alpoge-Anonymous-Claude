module

public import Proofs.CoreArithmetic.CoreArithmeticNs2722CoreArithmetic448
import Proofs.CoreArithmetic.CoreArithmeticNs2722CardAbsEq
import Proofs.CoreArithmetic.CoreArithmeticNs2722TendstoLogLe
import Proofs.CoreArithmetic.CoreArithmeticNs2722CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs2722CoreArithmeticNe
import Proofs.ConvexMeasure.CoreArithmeticNs2722ConvexMeasureLe

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2722
variable {V X I G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Nonempty I]
  [Group G] [MulAction G I] [MulAction.IsPretransitive G I]
variable (F : Flat) {T : (V → X) → ℚ} {u : V} {c : X → I} {y : V → EuclideanPlaneR2} {a p b : EuclideanPlaneR2}

theorem log_card_le_lem_116 (hG : ConvexMeasureNs1152 G T u c) (h0 : T ≠ 0) (ha : a ∈ segment ℝ (y u) p) (hp : p ∈ segment ℝ (y u) b)
    (mid : p = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) {R : ℕ} (hR : Fintype.card I < 2 ^ R) :
    (F.g (coreArithmeticDef_2770 p y) - F.g (coreArithmeticDef_2770 a y)) * Real.log (Fintype.card I) -
        (F.g (coreArithmeticDef_2770 p y) * Real.log 2 + 2 * F.g (coreArithmeticDef_2770 p y) * Real.log R) ≤
      F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_448 T u c) (coreArithmeticDef_2770 b y)) - F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_448 T u c) (coreArithmeticDef_2770 p y)) := by
  obtain ⟨m, w, A, hm, hm', hA, hinj⟩ := card_exists_lem_56 G I
  have hN : 0 < Fintype.card I := Fintype.card_pos
  have m0 : 0 < m := by omega
  have : Nonempty (Fin m) := ⟨⟨0, m0⟩⟩
  have start := (log_card_le_lem_18 F.toLogPlacedTensorCost w T u c y a p).trans (add_le_add_left (polynomial_rings_le_lem_14 T u c F ha) _)
  have stop := (log_card_le_lem_270 F.toLogPlacedTensorCost w T u c y b p hG).trans
    (add_le_add_left ((core_arithmetic_eq_lem_7954 T u c F.toLogPlacedTensorCost y b p).trans (polynomial_rings_le_lem_14 T u c F hp)) _)
  have middle := log_card_le_lem_108 F.toLogPlacedTensorCost w u c y p A hinj fun j => log_ne_zero_of_card_lem F.toLogPlacedTensorCost u c hG h0 (hA j) hR (coreArithmeticDef_2770 p y)
  have conv := (convex_eq_lem_6 F (mvpolyPolyDef_18 w T u c) (coreArithmeticDef_2770 p y)).2 (Set.mem_univ a) (Set.mem_univ b)
    one_half_pos.le one_half_pos.le (add_halves 1)
  simp only [← mid, smul_eq_mul] at conv
  rw [Fintype.card_fin] at start stop middle
  have m0' : (0 : ℝ) < m := by exact_mod_cast m0
  have up : Real.log m ≤ Real.log (Fintype.card I) := Real.log_le_log m0' (by exact_mod_cast hm')
  have down : Real.log (Fintype.card I) ≤ Real.log 2 + Real.log m := by
    rw [← Real.log_mul two_ne_zero m0'.ne']
    exact Real.log_le_log (by exact_mod_cast hN) (by exact_mod_cast hm)
  have h₁ := mul_le_mul_of_nonneg_left up (F.log_le_lem_16 (coreArithmeticDef_2770 a y))
  have h₂ := mul_le_mul_of_nonneg_left down (F.log_le_lem_16 (coreArithmeticDef_2770 p y))
  simp only [coreArithmeticDef_588] at start stop middle
  linarith

omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem core_arithmetic_eq_lem_5804 (k : ℕ) : MulAction.IsPretransitive (Fin k → G) (Fin k → I) := ⟨fun i z => by
  choose g hg using fun n => MulAction.exists_smul_eq G (i n) (z n)
  exact ⟨g, funext hg⟩⟩

omit [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Nonempty I]
  [MulAction.IsPretransitive G I] in
theorem ConvexMeasureNs1152.tensorPower (hG : ConvexMeasureNs1152 G T u c) (k : ℕ) : ConvexMeasureNs1152 (Fin k → G) (tensorPower k T) u fun (x : Fin k → X) n => c (x n) := by
  choose r hT hc using hG
  refine fun g => ⟨fun v x n => r (g n) v (x n), fun x => ?_, fun x => funext fun n => hc ..⟩
  exact prod_congr rfl fun n _ => hT (g n) fun v => x v n

omit [Nonempty I] in
theorem core_arithmetic_eq_lem_4612 (T : (V → X) → ℚ) (u : V) (c : X → I) (y' : Option V → EuclideanPlaneR2) (k : ℕ) :
    F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_448 (tensorPower k T) u fun (x : Fin k → X) n => c (x n)) y') =
      k * F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_448 T u c) y') := by
  rw [← F.pow]
  refine F.congr (CoreArithmeticNs1324.core_arithmetic_prop_lem_14 (fun _ => (Equiv.arrowProdEquivProdArrow ..).symm) fun z => ?_) y'
  simp [coreArithmeticDef_448, PlacedTensorLiouville.tensorPower, prod_ite_zero, funext_iff]

theorem matrix_linear_eq_lem_192 (hG : ConvexMeasureNs1152 G T u c) (h0 : T ≠ 0) (ha : a ∈ segment ℝ (y u) p) (hp : p ∈ segment ℝ (y u) b)
    (mid : p = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) :
    (F.g (coreArithmeticDef_2770 p y) - F.g (coreArithmeticDef_2770 a y)) * Real.log (Fintype.card I) ≤
      F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_448 T u c) (coreArithmeticDef_2770 b y)) - F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_448 T u c) (coreArithmeticDef_2770 p y)) := by
  have hN : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  rw [← sub_nonpos]
  refine tendsto_log_le_lem_2 (C := F.g (coreArithmeticDef_2770 p y) * Real.log 2 + 2 * F.g (coreArithmeticDef_2770 p y) * Real.log (Fintype.card I))
    (D := 2 * F.g (coreArithmeticDef_2770 p y)) fun k hk => ?_
  have hR : Fintype.card (Fin k → I) < 2 ^ (Fintype.card I * k) := by
    rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
  have := core_arithmetic_eq_lem_5804 (G := G) (I := I) k
  have h := log_card_le_lem_116 F (hG.tensorPower k) (core_arithmetic_ne_zero_lem_650 h0 k) ha hp mid hR
  have hk' : (k : ℝ) ≠ 0 := by positivity
  rw [core_arithmetic_eq_lem_4612, core_arithmetic_eq_lem_4612, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow,
    Nat.cast_mul, Real.log_mul hN.ne' hk'] at h
  linarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2722
