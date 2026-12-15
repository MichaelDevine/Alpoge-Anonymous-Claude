module
public import Proofs.CoreArithmetic.CoreArithmeticNs2854CoreArithmeticStruct330
import Proofs.MatrixLinear.MatrixLinearNs938MatrixLinearEqPart2

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace AnalyticZeroFree.Field.CoreArithmeticNs2854
open PlacedTensorLiouville

variable {T : Closed2} {ι : Type} [Fintype ι]

theorem core_arithmetic_le_lem_4882 {R B B' : T.Sub ι} (hR : R ∈ T.C ι) (hB : B ∈ T.C ι) (hB' : B' ∈ T.C ι)
    (h_nat_deg_eq_hyp_30 : B ≤ B') (hfin : T.rel (R ⊓ B') B ≠ ⊤) {s : ℝ} (hs : 0 ≤ s) :
    T.rel (R ⊓ B') (T.tensorPower s B') ≤ T.rel (R ⊓ B) (T.tensorPower s B) := by
  have h_le_hyp_8554 : R ⊓ B ∈ T.C ι := (T.C ι).inf_mem hR hB
  have h_eq_hyp_6586 : R ⊓ B' ∈ T.C ι := (T.C ι).inf_mem hR hB'
  have h_le_hyp_15198 : T.tensorPower s B ≤ B := T.polynomial_rings_le_lem_388 s hs B hB
  have h_step_hyp_32850 : T.tensorPower s B' ≤ B' := T.polynomial_rings_le_lem_388 s hs B' hB'
  have h_eq_hyp_7050 : T.tensorPower s B ≤ T.tensorPower s B' := (Closed2.submodule_abs_le_lem_32 s hB hB').2 h_nat_deg_eq_hyp_30
  have h_eq_hyp_1778 : R ≤ T.tensorPower (-s) R := by
    have h := Closed2.convex_measure_le_lem_3892 (S := R) (show -s ≤ 0 by linarith) hR
    rwa [Closed2.convex_measure_mem_lem_46 hR] at h
  have hR' : T.tensorPower s (T.tensorPower (-s) R) = R := by
    rw [← Closed2.core_arithmetic_eq_lem_15122 s (-s) hR, add_neg_cancel, Closed2.convex_measure_mem_lem_46 hR]
  have core_arithmetic_le_lem_5014 : R ⊓ T.tensorPower s B' = T.tensorPower s (T.tensorPower (-s) R ⊓ B') := by
    rw [Closed2.convex_measure_eq_lem_2640 s (T.submodule_lt_lem_10 _ R hR) hB', hR']
  have linear_recurrence_eq_lem_486 : T.rel (R ⊓ B') (R ⊓ B) = T.rel (R ⊓ B') B := by
    rw [← T.prop_fld_2318 (R ⊓ B') B, inf_assoc, inf_eq_right.2 h_nat_deg_eq_hyp_30]
  have linear_recurrence_eq_lem_500 : T.rel (R ⊓ B) (R ⊓ T.tensorPower s B) = T.rel (R ⊓ B) (T.tensorPower s B) := by
    rw [← T.prop_fld_2318 (R ⊓ B) (T.tensorPower s B), inf_assoc, inf_eq_right.2 h_le_hyp_15198]
  have linear_recurrence_eq_lem_320 : T.rel (R ⊓ B') (R ⊓ T.tensorPower s B') = T.rel (R ⊓ B') (T.tensorPower s B') := by
    rw [← T.prop_fld_2318 (R ⊓ B') (T.tensorPower s B'), inf_assoc, inf_eq_right.2 h_step_hyp_32850]
  have linear_recurrence_eq_lem_844 : T.rel (R ⊓ T.tensorPower s B') (R ⊓ T.tensorPower s B) = T.rel (R ⊓ T.tensorPower s B') (T.tensorPower s B) := by
    rw [← T.prop_fld_2318 (R ⊓ T.tensorPower s B') (T.tensorPower s B), inf_assoc, inf_eq_right.2 h_eq_hyp_7050]
  have linear_recurrence_eq_lem_372 : T.rel (R ⊓ B') B ≤ T.rel (R ⊓ T.tensorPower s B') (T.tensorPower s B) := by
    rw [core_arithmetic_le_lem_5014, Closed2.convex_measure_eq_lem_4098 s ((T.C ι).inf_mem (T.submodule_lt_lem_10 _ R hR) hB') hB]
    exact PlacedTensorLiouville.MatrixLinearNs938.convex_measure_le_lem_2076 _ (inf_le_inf_right B' h_eq_hyp_1778) B
  have h1 := T.rel_add (A := R ⊓ B') (B := R ⊓ B) (C := R ⊓ T.tensorPower s B)
    (inf_le_inf_left R h_le_hyp_15198) (inf_le_inf_left R h_nat_deg_eq_hyp_30)
  have h2 := T.rel_add (A := R ⊓ B') (B := R ⊓ T.tensorPower s B') (C := R ⊓ T.tensorPower s B)
    (inf_le_inf_left R h_eq_hyp_7050) (inf_le_inf_left R h_step_hyp_32850)
  rw [linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500] at h1
  rw [linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844] at h2
  have key : T.rel (R ⊓ B') B + T.rel (R ⊓ B') (T.tensorPower s B') ≤
      T.rel (R ⊓ B') B + T.rel (R ⊓ B) (T.tensorPower s B) := by
    rw [← h1, h2, add_comm]
    gcongr
  exact ENNReal.le_of_add_le_add_left hfin key

end AnalyticZeroFree.Field.CoreArithmeticNs2854
