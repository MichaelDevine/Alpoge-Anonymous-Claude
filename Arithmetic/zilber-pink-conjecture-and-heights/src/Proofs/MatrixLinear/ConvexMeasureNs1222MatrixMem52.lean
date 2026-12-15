module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEq1974Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMatrixExistsPart2
import Proofs.ConvexMeasure.ConvexMeasureNs56ConvexMeasureMemPart2
import Proofs.MatrixLinear.ConvexMeasureNs266PPMatrixLe164Part2

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs1222
open Closed2 CoreArithmeticNs170.Sub

variable {T : Closed2} {ρ κ : Type} [Fintype ρ] [Fintype κ] {S S' : T.Sub ρ}

theorem matrix_mem_lem_52 : T.o ∈ T.C Unit := Closed2.matrix_mem_lem_262 T.o ▸ Closed2.convex_measure_le_lem_3976

omit [Fintype ρ] in
theorem matrix_mem_lem_40 [DecidableEq ρ] {v : Matrix ρ κ ℤ} (h : IsMatrixMatrixExistsPred18 v) : CoreArithmeticEvalNs v := by
  classical
  choose c hc using h
  refine ⟨Matrix.of fun i j => if i = c j then 1 else 0, fun j j' => ?_⟩
  simp only [Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, hc j' j]
  split_ifs <;> simp_all

theorem convex_measure_eq_lem_5858 (t : ℝ) (v : ρ → ℤ) {U : T.Sub Unit} (hU : U ∈ T.C Unit) :
    T.tensorPower t (U.suppSumDef v) = (T.tensorPower t U).suppSumDef v :=
  Closed2.convex_measure_eq_of_matrix_lem_154 t (Matrix.of fun i _ => v i) hU

theorem core_arithmetic_subset_lem_8 (hS : S ∈ T.C ρ) (hS' : S' ∈ T.C ρ) (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') : T.IsAbsExistsPred10 S ≤ T.IsAbsExistsPred10 S' :=
  Closed2.convex_measure_le_lem_1360 hS (Closed2.tendsto_le_lem_8 hS' ho).1 (le.trans (Closed2.tendsto_le_lem_8 hS' ho).2.1)

theorem convex_measure_le_lem_226 (h : T.ConvexMeasureNs26 S) : T.IsAbsExistsPred10 S = S :=
  le_antisymm (Closed2.convex_measure_le_lem_1360 h.1 h le_rfl) (Closed2.tendsto_le_lem_8 h.1 h.2.1).2.1

theorem convex_measure_le_lem_3724 (hS : S ∈ T.C ρ) (ho : S ≤ T.o.pow ρ) {φ : ℝ} (hφ : 0 < φ) :
    T.coeffAbsSumDef S φ / φ ≤ T.artinGaloisDef_56 (T.IsAbsExistsPred10 S) :=
  ge_of_tendsto (Closed2.tendsto_le_lem_8 hS ho).2.2 (Filter.eventually_atTop.2 ⟨φ, fun _ hψ =>
    ConvexMeasureNs266.mono_eq_lem_106 hS ho hφ (hφ.trans_le hψ) hψ⟩)

theorem matrix_card_le_lem_14 (ho : S ≤ T.o.pow ρ) : T.artinGaloisDef_56 S ≤ Fintype.card ρ := by
  have h := ConvexMeasureNs56.card_le_lem_1204 ho (φ := 1) zero_le_one
  rw [one_mul] at h
  exact ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg _) h

variable {v : Matrix ρ κ ℤ} {U : κ → T.Sub Unit} (hU : ∀ i, T.ConvexMeasureNs26 (U i))
include hU

theorem sum_le_lem_224 : submodule_abs_le_of_matrix_lem v U ≤ T.o.pow ρ :=
  ConvexMeasureNs266.core_arithmetic_le_of_matrix_lem_36 v fun i => Closed2.matrix_mem_lem_262 T.o ▸ (hU i).2.1

theorem sum_le_lem_908 : T.artinGaloisDef_56 (T.IsAbsExistsPred10 (submodule_abs_le_of_matrix_lem v U)) ≤ ∑ i, T.artinGaloisDef_56 (U i) := by
  have h := ConvexMeasureNs266.sum_le_of_matrix_lem_10 v hU (fun _ => (Closed2.convex_measure_eq_zero_lem_876 (T := T)).1) fun _ => bot_le
  have hb : submodule_abs_le_of_matrix_lem v (fun _ : κ => (⊥ : T.Sub Unit)) = ⊥ := by simp [CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem, CoreArithmeticNs170.Sub.suppSumDef]
  rw [hb, convex_measure_le_lem_226 Closed2.convex_measure_eq_zero_lem_876.1] at h
  simpa [(Closed2.convex_measure_eq_zero_lem_876 (T := T) (ι := ρ)).2, (Closed2.convex_measure_eq_zero_lem_876 (T := T) (ι := Unit)).2] using h

theorem sum_le_lem_1384 [DecidableEq ρ] {c : ρ → κ} (hc : ∀ j j', v j' (c j) = if j' = j then 1 else 0) {φ : ℝ}
    (hφ : 0 < φ) : ∑ j, T.artinGaloisDef_56 (U (c j)) ≤ T.coeffAbsSumDef (submodule_abs_le_of_matrix_lem v U) φ / φ := by
  let e := Equiv.uniqueProd ρ Unit
  have hD : (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j => U (c j)).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 ℤ e) ≤ submodule_abs_le_of_matrix_lem v U := by
    intro x hx
    rw [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_450, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6] at hx
    have hx' : x = ∑ j, fun i => v i (c j) • x j := by
      funext i; simp [Finset.sum_apply, hc]
    rw [hx']
    exact Submodule.sum_mem _ fun j _ => ConvexMeasureNs266.matrix_le_lem_164 v U (c j) (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_1240.2 ⟨x j, hx j, by
      funext i; exact (int_smul_eq_zsmul _ _ _).symm⟩)
  have h_eq_hyp_6708 : T.tensorPower φ (T.o.pow ρ) = (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : ρ => T.tensorPower φ (T.o.pow Unit)).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 ℤ e) := by
    rw [Closed2.convex_measure_eq_lem_7308 φ matrix_mem_lem_52, Closed2.matrix_mem_lem_262]
    exact CoreArithmeticNs170.Sub.ext fun x => by rw [CoreArithmeticNs170.Sub.submodule_iff_lem_6, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_450, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6]; rfl
  have h₁ : IsCoreArithmeticExistsPred526 ℤ e * IsCoreArithmeticExistsPred526 ℤ e.symm = 1 := by rw [matrix_eq_lem_2946, Equiv.symm_comp_self, matrix_eq_lem_1206]
  have h₂ : IsCoreArithmeticExistsPred526 ℤ e.symm * IsCoreArithmeticExistsPred526 ℤ e = 1 := by rw [matrix_eq_lem_2946, Equiv.self_comp_symm, matrix_eq_lem_1206]
  have key : T.coeffAbsSumDef ((CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j => U (c j)).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 ℤ e)) φ = ∑ j, T.coeffAbsSumDef (U (c j)) φ := by
    unfold Closed2.coeffAbsSumDef
    rw [h_eq_hyp_6708, ← CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 h₂ h₁, ← CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 h₂ h₁, CoreArithmeticNs3730.core_arithmetic_eq_of_matrix_lem_112 _ h₁, CoreArithmeticNs3730.sum_eq_lem_2270,
      ENNReal.toReal_sum fun j _ => ConvexMeasureNs56.core_arithmetic_ne_lem_116 (hU (c j)).2.1 hφ.le]
  have hell : ∀ j, T.coeffAbsSumDef (U (c j)) φ = φ * T.artinGaloisDef_56 (U (c j)) := fun j =>
    (Closed2.convex_measure_iff_lem_190 (hU (c j)).1 (hU (c j)).2.1).1 (hU (c j)) φ hφ.le
  calc ∑ j, T.artinGaloisDef_56 (U (c j)) = T.coeffAbsSumDef ((CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j => U (c j)).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 ℤ e)) φ / φ := by
        rw [key, Finset.sum_congr rfl fun j _ => hell j, ← Finset.mul_sum, mul_div_cancel_left₀ _ hφ.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (ConvexMeasureNs266.core_arithmetic_le_lem_2394 (sum_le_lem_224 hU) hD φ) hφ.le

omit hU in
theorem convex_measure_le_lem_1164 {A : ℝ → T.Sub Unit} (hA : ∀ b, A b ∈ T.C Unit) {U : T.Sub Unit}
    (h : T.ConvexMeasureNs488 (Set.range fun b => T.tensorPower (-b) (A b)) U) (w : ρ → ℤ) (hS : S ∈ T.C ρ)
    (le : ∀ b, T.tensorPower (-b) ((A b).suppSumDef w) ≤ S) : U.suppSumDef w ≤ S := by
  obtain ⟨h_det_ne_zero_hyp_60, mvpoly_poly_ideal_exists_lem_42, h_eq_hyp_4524⟩ := h
  have hB := T.convex_measure_prop_of_matrix_lem_4 (Matrix.of fun i (_ : Unit) => w i) U h_det_ne_zero_hyp_60 S hS
  refine CoreArithmeticNs170.Sub.matrix_iff_lem_18.2 ((h_eq_hyp_4524 _ hB ?_).trans inf_le_right)
  rintro _ ⟨b, rfl⟩
  refine le_inf (mvpoly_poly_ideal_exists_lem_42 _ ⟨b, rfl⟩) (CoreArithmeticNs170.Sub.matrix_iff_lem_18.1 ?_)
  rw [← Closed2.convex_measure_eq_of_matrix_lem_154 (-b) _ (hA b)]
  exact le b

end PlacedTensorLiouville.ConvexMeasureNs1222
