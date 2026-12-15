module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEq1974
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMatrixExists
import Proofs.ConvexMeasure.ConvexMeasureNs56ConvexMeasureMem
import Proofs.MatrixLinear.ConvexMeasureNs266PPMatrixLe164

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs1222
open Closed2 CoreArithmeticNs170.Sub

variable {T : Closed2} {ρ κ : Type} [Fintype ρ] [Fintype κ] {S S' : T.Sub ρ}

theorem matrix_mem_lem_52 : T.o ∈ T.C Unit := CoreArithmeticNs170.Sub.matrix_mem_lem_262 T.o ▸ convex_measure_le_lem_3976

omit [Fintype ρ] in
theorem matrix_mem_lem_40 [DecidableEq ρ] {v : Matrix ρ κ ℤ} (h : IsMatrixMatrixExistsPred18 v) : CoreArithmeticEvalNs v := by
  classical
  choose c hc using h
  refine ⟨Matrix.of fun i j => if i = c j then 1 else 0, fun j j' => ?_⟩
  simp [Matrix.mul_apply, hc]

theorem convex_measure_eq_lem_5858 (t : ℝ) (v : ρ → ℤ) {U : T.Sub Unit} (hU : U ∈ T.C Unit) :
    T.tensorPower t (U.suppSumDef v) = (T.tensorPower t U).suppSumDef v := convex_measure_eq_of_matrix_lem_154 t _ hU

theorem core_arithmetic_subset_lem_8 (hS : S ∈ T.C ρ) (hS' : S' ∈ T.C ρ) (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') : T.IsAbsExistsPred10 S ≤ T.IsAbsExistsPred10 S' :=
  convex_measure_le_lem_1360 hS (tendsto_le_lem_8 hS' ho).1 (le.trans (tendsto_le_lem_8 hS' ho).2.1)

theorem convex_measure_le_lem_226 (h : T.ConvexMeasureNs26 S) : T.IsAbsExistsPred10 S = S := le_antisymm (convex_measure_le_lem_1360 h.1 h le_rfl) (tendsto_le_lem_8 h.1 h.2.1).2.1

theorem convex_measure_le_lem_3724 (hS : S ∈ T.C ρ) (ho : S ≤ T.o.pow ρ) {φ : ℝ} (hφ : 0 < φ) :
    T.coeffAbsSumDef S φ / φ ≤ T.artinGaloisDef_56 (T.IsAbsExistsPred10 S) := by
  obtain ⟨pure, le, -⟩ := tendsto_le_lem_8 hS ho
  rw [div_le_iff₀' hφ, ← (convex_measure_iff_lem_190 pure.1 pure.2.1).1 pure φ hφ.le]
  exact ConvexMeasureNs56.core_arithmetic_le_lem_2394 pure.2.1 le hφ.le

theorem matrix_card_le_lem_14 (ho : S ≤ T.o.pow ρ) : T.artinGaloisDef_56 S ≤ Fintype.card ρ :=
  (ConvexMeasureNs56.core_arithmetic_le_lem_2394 le_rfl ho zero_le_one).trans_eq card_eq_zero_lem_52.2

variable {v : Matrix ρ κ ℤ} {U : κ → T.Sub Unit} (hU : ∀ i, T.ConvexMeasureNs26 (U i))
include hU

theorem sum_le_lem_224 : submodule_abs_le_of_matrix_lem v U ≤ T.o.pow ρ := ConvexMeasureNs266.core_arithmetic_le_of_matrix_lem_36 v fun i => (hU i).2.1.trans (CoreArithmeticNs170.Sub.matrix_mem_lem_262 _).le

theorem sum_le_lem_908 : T.artinGaloisDef_56 (T.IsAbsExistsPred10 (submodule_abs_le_of_matrix_lem v U)) ≤ ∑ i, T.artinGaloisDef_56 (U i) := by
  have h := ConvexMeasureNs266.sum_le_of_matrix_lem_10 v hU (fun _ => convex_measure_eq_zero_lem_876.1) fun _ => bot_le
  have e : submodule_abs_le_of_matrix_lem v (fun _ => (⊥ : T.Sub Unit)) = ⊥ :=
    le_bot_iff.1 ((ConvexMeasureNs266.core_arithmetic_le_of_matrix_lem_36 v fun _ => le_rfl).trans CoreArithmeticNs170.Sub.matrix_linear_eq_zero_lem_454.le)
  simpa only [e, convex_measure_le_lem_226 convex_measure_eq_zero_lem_876.1, convex_measure_eq_zero_lem_876.2, sub_zero] using h

theorem sum_le_lem_1384 [DecidableEq ρ] {c : ρ → κ} (hc : ∀ j j', v j' (c j) = if j' = j then 1 else 0) {φ : ℝ}
    (hφ : 0 < φ) : ∑ j, T.artinGaloisDef_56 (U (c j)) ≤ T.coeffAbsSumDef (submodule_abs_le_of_matrix_lem v U) φ / φ := by
  have nonneg : ∀ i, 0 ≤ φ * (1 - T.artinGaloisDef_56 (U i)) := fun i =>
    mul_nonneg hφ.le (sub_nonneg.2 (by simpa using matrix_card_le_lem_14 (hU i).2.1))
  have coreArithmeticDef_804 : T.rel (T.o.pow ρ) (T.coreArithmeticDef_804 φ (submodule_abs_le_of_matrix_lem v U)) ≤ ENNReal.ofReal (∑ j, φ * (1 - T.artinGaloisDef_56 (U (c j)))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => nonneg _, ← card_eq_lem_486]
    refine (ConvexMeasureNs266.sum_le_of_matrix_lem_18 T.toCoreArithmeticNs3730 1 _ (V := fun j => T.coreArithmeticDef_804 φ (U (c j))) fun j => ?_).trans
      (Finset.sum_le_sum fun j _ => ?_)
    · simp only [Closed2.coreArithmeticDef_804, convex_measure_eq_lem_7308 φ matrix_mem_lem_52, CoreArithmeticNs170.Sub.matrix_mem_lem_262]
      refine (CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2 _ _ _).trans_le (sup_le_sup ?_ (ConvexMeasureNs266.matrix_le_lem_28 _ _))
      simpa only [hc, Matrix.one_apply, suppSumDef] using ConvexMeasureNs266.matrix_le_lem_164 v U (c j)
    · have h := card_eq_zero_lem_52.1.convex_measure_le_lem_4302 (hU (c j)) hφ.le
      rwa [inf_eq_right.2 (hU _).2.1, card_eq_zero_lem_52.2, CoreArithmeticNs170.Sub.matrix_mem_lem_262, Fintype.card_unit, Nat.cast_one] at h
  have split := ConvexMeasureNs56.convex_measure_eq_lem_1932 (sum_le_lem_224 (v := v) hU) φ
  rw [ConvexMeasureNs56.card_eq_lem_480 hφ.le, ← ConvexMeasureNs56.convex_measure_eq_lem_1802 (sum_le_lem_224 hU) hφ.le] at split
  have real := split.le.trans (add_le_add coreArithmeticDef_804 le_rfl)
  rw [← ENNReal.ofReal_add (Finset.sum_nonneg fun j _ => nonneg _) (ConvexMeasureNs56.convex_measure_le_lem_4006 _ _),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (Finset.sum_nonneg fun j _ => nonneg _) (ConvexMeasureNs56.convex_measure_le_lem_4006 _ _)),
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_one] at real
  rw [le_div_iff₀' hφ]
  linarith

omit hU in
theorem convex_measure_le_lem_1164 {A : ℝ → T.Sub Unit} (hA : ∀ b, A b ∈ T.C Unit) {U : T.Sub Unit}
    (h : T.ConvexMeasureNs488 (Set.range fun b => T.tensorPower (-b) (A b)) U) (w : ρ → ℤ) (hS : S ∈ T.C ρ)
    (le : ∀ b, T.tensorPower (-b) ((A b).suppSumDef w) ≤ S) : U.suppSumDef w ≤ S := by
  refine matrix_iff_lem_18.2 ((h.2.2 _ (T.convex_measure_prop_of_matrix_lem_4 _ U h.1 S hS) (Set.forall_mem_range.2 fun b => ?_)).trans inf_le_right)
  exact le_inf (h.2.1 _ ⟨b, rfl⟩) (matrix_iff_lem_18.1 ((convex_measure_eq_lem_5858 (-b) w (hA b)).ge.trans (le b)))

end PlacedTensorLiouville.ConvexMeasureNs1222
