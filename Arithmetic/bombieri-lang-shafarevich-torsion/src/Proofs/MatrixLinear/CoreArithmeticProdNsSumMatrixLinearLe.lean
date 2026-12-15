module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleExists
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart8
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart31
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticIffPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart5
import Proofs.CoreArithmetic.ConvexMeasureShiftNsWittSubspaceEq

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticProdNs
open CoreArithmeticNs3666 ConvexMeasureNs826 CoreArithmeticNs170 CoreArithmeticNs170.Sub
variable {K : Type} [Field K] {M N : ConvexMeasureNs826.{0} K} {ι : Type} [Fintype ι] {a b : M.F}

def IsMatrixLinearLePred94 (a b : M.F) (e : M.toCoreArithmeticNs170.matrixLinearDef_1282) : Prop := e * e = e ∧ ∀ U, FilteredRingGrading.ConvexMeasureShiftNs2 a b U → U.matrixLinearDef_58 e ≤ U

def ConvexMeasureNs98 (a b : M.F) (S : M.Sub ι) : Prop := ∀ e, IsMatrixLinearLePred94 a b e → S.matrixLinearDef_58 e ≤ S

theorem matrix_linear_eq_lem_4010 : ConvexMeasureNs98 a b (⊥ : M.Sub ι) := fun e _ => (core_arithmetic_le_lem_1906 e).le

theorem ConvexMeasureNs98.abs_eq_lem_14 {S T : M.Sub ι} (hS : ConvexMeasureNs98 a b S) (hT : ConvexMeasureNs98 a b T) : ConvexMeasureNs98 a b (S ⊔ T) := fun e he =>
  (core_arithmetic_eq_lem_20124 e S T).trans_le (sup_le_sup (hS e he) (hT e he))

theorem matrix_linear_exists_lem_1392 (v : ι → K) {U : M.Sub Unit} (hU : FilteredRingGrading.ConvexMeasureShiftNs2 a b U) : ConvexMeasureNs98 a b (U.suppSumDef v) := fun e he =>
  (matrix_linear_eq_of_matrix_lem_478 e _ U).trans_le (matrix_le_lem_6 _ (he.2 U hU))

theorem matrix_linear_exists_lem_962 (h : FilteredRingGrading.ConvexMeasureShiftNs a b) (t : ℝ) : ∃ e, IsMatrixLinearLePred94 a b e ∧ matrixLinearDef_58 e ⊤ = a.step t := by
  have comm : FilteredRingGrading.ConvexMeasureNs1104 (fun _ : Unit => a) fun _ => b := ⟨fun _ => h, fun _ _ => ⟨h.convex_measure_eq_lem_3640, h.convex_measure_eq_lem_1652⟩⟩
  obtain ⟨C, cell, polynomial_rings_prop_lem_2038⟩ := comm.convex_measure_eq_lem_7418
  obtain ⟨e, -, inter, -, image, schemes_curves_eq_lem_248⟩ := measurable_disjoint_iff_lem C
  have measurable_exp_eq_of_cont_lem_2 : MeasurableSet {p : Unit → ℝ | t ≤ p ()} := measurableSet_le measurable_const (measurable_pi_apply ())
  refine ⟨e _, ⟨?_, fun U hU => (schemes_curves_eq_lem_248 U).1 (polynomial_rings_prop_lem_2038 U fun _ => hU) _ measurable_exp_eq_of_cont_lem_2⟩, (image _ measurable_exp_eq_of_cont_lem_2).trans (cell () t).1⟩
  rw [← inter _ _ measurable_exp_eq_of_cont_lem_2 measurable_exp_eq_of_cont_lem_2, Set.inter_self]

theorem matrix_linear_eq_lem_12352 {c c' : M.Sub Unit} (h : c' ≤ c) {e : M.toCoreArithmeticNs170.matrixLinearDef_1282} (he : e * e = e)
    (image : matrixLinearDef_58 e ⊤ = c') {S T : M.Sub ι} (hS : S.matrixLinearDef_58 e ≤ S) (hT : T.matrixLinearDef_58 e ≤ T) :
    convexMeasureDef_906 h ι S ⊓ convexMeasureDef_906 h ι T = convexMeasureDef_906 h ι (S ⊓ T) := by
  have mem : ∀ {x : ι → M.W}, x ∈ (c'.pow ι).1 ↔ ∀ i, e.1 (x i) = x i := by
    intro x
    simp only [submodule_iff_lem_6, ← image, core_arithmetic_iff_lem_362 he, forall_const]
  have idem : ∀ w, e.1 (e.1 w) = e.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val he) w
  have convex_measure_le_lem_586 : convexMeasureDef_906 h ι T ≤ convexMeasureDef_906 h ι (T ⊓ c.pow ι ⊔ c'.pow ι) :=
    (convex_measure_iff_lem_56 h).2 (le_sup_of_le_left (le_inf le_sup_left inf_le_right))
  refine le_antisymm ((inf_le_inf_left _ convex_measure_le_lem_586).trans ?_) ((convexMeasureDef_906 h ι).mono.map_inf_le S T)
  rw [← convex_measure_eq_lem_7474 h le_sup_right, convex_measure_iff_lem_56]
  rintro x ⟨⟨hxS, h_step_hyp_16180⟩, hxc⟩
  obtain ⟨t, ⟨ht, -⟩, β, hβ, rfl⟩ := Submodule.mem_sup.1 h_step_hyp_16180
  have low : (fun i => e.1 ((t + β) i)) ∈ (c'.pow ι).1 := mem.2 fun i => idem _
  have statement_type_bridge : (t + β - fun i => e.1 ((t + β) i)) = t - fun i => e.1 (t i) := by
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, map_add, mem.1 hβ i, add_sub_add_right_eq_sub]
  refine Submodule.mem_sup.2 ⟨_, ⟨⟨sub_mem hxS (core_arithmetic_iff_lem_532.1 hS _ hxS), ?_⟩,
    sub_mem hxc (matrix_linear_le_lem_1692 h low)⟩, _, low, sub_add_cancel _ _⟩
  rw [statement_type_bridge]
  exact sub_mem ht (core_arithmetic_iff_lem_532.1 hT _ ht)

theorem matrix_linear_eq_lem_11376 (h : FilteredRingGrading.ConvexMeasureShiftNs a b) (C : M.ConvexMeasureClassesNs) (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ t, C.c j = a.step t)
    {S T : M.Sub ι} (hS : ConvexMeasureNs98 a b S) (hT : ConvexMeasureNs98 a b T) : matrixLinearDef_900 (C.convexMeasureDef_832 ι S ⊓ C.convexMeasureDef_832 ι T) = matrixLinearDef_900 (S ⊓ T) := by
  have h_exists_hyp_78 : ∀ j, ∃ e, IsMatrixLinearLePred94 a b e ∧ matrixLinearDef_58 e ⊤ = C.c j := fun j => by
    rcases hC j with e | e | ⟨t, e⟩ <;> rw [e]
    · exact ⟨1, ⟨mul_one 1, fun U _ => (matrix_linear_eq_lem_11784 U).le⟩, matrix_linear_eq_lem_11784 ⊤⟩
    · exact ⟨0, ⟨mul_zero 0, fun U _ => (matrix_linear_le_lem_1668 U).trans_le bot_le⟩, matrix_linear_le_lem_1668 ⊤⟩
    · exact matrix_linear_exists_lem_962 h t
  rw [← C.core_arithmetic_le_of_poly_lem_2.matrix_linear_eq_lem_8036 ι (S ⊓ T), ← inf_idem (C.core_arithmetic_le_of_poly_lem_2.matrixLinearDef_1292 ι (S ⊓ T))]
  refine (C.matrix_linear_eq_lem_11376 S T).trans (Eq.trans ?_ (C.matrix_linear_eq_lem_11376 _ _).symm)
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨e, he, image⟩ := h_exists_hyp_78 j.succ
  rw [inf_idem, matrix_linear_eq_lem_12352 _ he.1 image (hS e he) (hT e he)]

theorem matrix_linear_exists_lem_190 (a : M.F) : ∃ (N : ConvexMeasureNs826.{0} K) (d : ConvexMeasureNs2184 M N) (a' : N.F), TensorLiouvilleNs98 d a a' ∧
    ∀ b, FilteredRingGrading.ConvexMeasureShiftNs a b → ∀ (ι : Type) [Fintype ι] (S T : M.Sub ι), ConvexMeasureNs98 a b S → ConvexMeasureNs98 a b T →
      d.matrixLinearDef_1292 ι (S ⊔ T) = d.matrixLinearDef_1292 ι S ⊔ d.matrixLinearDef_1292 ι T := by
  obtain ⟨C, 𝒰, N, U, a', -, hC, -, matrixLinearDef_1292, -⟩ := tensor_liouville_exists_lem_80 M a (ConvexMeasureNs1594.triv Unit M) fun _ => rfl
  refine ⟨N, _, a', matrixLinearDef_1292, fun b h ι _ S T hS hT => ?_⟩
  set d := U.core_arithmetic_le_of_poly_lem_2 fun i => (C i).core_arithmetic_le_of_poly_lem_2
  have meet : matrixLinearDef_900 (d.matrixLinearDef_1292 ι S ⊓ d.matrixLinearDef_1292 ι T) = matrixLinearDef_900 (S ⊓ T) := by
    rw [U.tensor_liouville_eq_lem_260, U.tensor_liouville_eq_lem_260, ← U.convex_measure_eq_lem_2728, U.surj_eq_lem_26]
    exact (congrArg _ (funext fun i => matrix_linear_eq_lem_11376 h (C i) (hC i) hS hT)).trans (tensor_liouville_eq_lem_642 _)
  refine (ConvexMeasureNs2062.convex_measure_le_lem_460 ((d.matrixLinearDef_1292 ι).mono.le_map_sup S T) ?_).symm
  have := convex_measure_eq_lem_6674 (d.matrixLinearDef_1292 ι S) (d.matrixLinearDef_1292 ι T)
  rw [convex_measure_eq_lem_1920, convex_measure_eq_lem_1920, d.matrix_linear_eq_lem_8036]
  rw [meet, d.matrix_linear_eq_lem_8036, d.matrix_linear_eq_lem_8036] at this
  linarith [convex_measure_eq_lem_6674 S T]

theorem matrix_linear_exists_lem_1148 {v : ι → K} (core_arithmetic_eq_lem_15176 : v ≠ 0) (U : M.Sub Unit) : matrixLinearDef_900 (M := M) (U.suppSumDef v) = matrixLinearDef_900 U := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.1 core_arithmetic_eq_lem_15176
  refine core_arithmetic_prop_of_matrix_lem_88 (core_arithmetic_eq_of_matrix_lem_10 (s := Matrix.of fun _ k => if k = i then (v i)⁻¹ else 0) ?_) U
  ext
  simp [Matrix.mul_apply, inv_mul_cancel₀ hi]

theorem matrix_linear_eq_lem_9936 (d : ConvexMeasureNs2184 M N) (v : ι → K) (U : M.Sub Unit) : d.matrixLinearDef_1292 ι (U.suppSumDef v) = (d.matrixLinearDef_1292 Unit U).suppSumDef v := by
  refine (ConvexMeasureNs2062.convex_measure_le_lem_460 (L := N.Sub ι) (d.map_le _ U) ?_).symm
  rcases eq_or_ne v 0 with rfl | core_arithmetic_eq_lem_15176
  · rw [show (Matrix.of fun i (_ : Unit) => (0 : ι → K) i) = 0 from rfl, matrix_abs_lt_lem_54, matrix_abs_lt_lem_54, d.matrix_eq_lem_420]
  · exact ((d.matrix_linear_eq_lem_8036 ι _).trans ((matrix_linear_exists_lem_1148 core_arithmetic_eq_lem_15176 U).trans ((d.matrix_linear_eq_lem_8036 Unit U).symm.trans (matrix_linear_exists_lem_1148 core_arithmetic_eq_lem_15176 _).symm))).le

section Sum
variable {d : ConvexMeasureNs2184 M N} (sup : ∀ S T : M.Sub ι, ConvexMeasureNs98 a b S → ConvexMeasureNs98 a b T → d.matrixLinearDef_1292 ι (S ⊔ T) = d.matrixLinearDef_1292 ι S ⊔ d.matrixLinearDef_1292 ι T)
include sup

theorem matrix_linear_eq_lem_11644 {κ : Type} [Fintype κ] (v : κ → ι → K) {U : κ → M.Sub Unit} (hU : ∀ i, FilteredRingGrading.ConvexMeasureShiftNs2 a b (U i)) :
    ConvexMeasureNs98 a b (⨆ i, (U i).suppSumDef (v i) : M.Sub ι) ∧
      d.matrixLinearDef_1292 ι (⨆ i, (U i).suppSumDef (v i)) = ⨆ i, ((d.matrixLinearDef_1292 Unit (U i)).suppSumDef (v i) : N.Sub ι) := by
  classical
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => exact ⟨matrix_linear_eq_lem_4010, d.matrix_eq_lem_420⟩
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact ⟨(matrix_linear_exists_lem_1392 _ (hU i)).abs_eq_lem_14 ih.1, by rw [sup _ _ (matrix_linear_exists_lem_1392 _ (hU i)) ih.1, ih.2, matrix_linear_eq_lem_9936]⟩
end Sum

section PolynomialRingsNs712
variable {d : ConvexMeasureNs2184 M N} {a' : N.F} (matrixLinearDef_1292 : TensorLiouvilleNs98 d a a') (h : FilteredRingGrading.ConvexMeasureShiftNs a b)
include matrixLinearDef_1292 h

theorem matrix_linear_eq_lem_13728 : d.convexMeasureDef_370 b = a' := by
  have matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs (d.convexMeasureDef_370 a) (d.convexMeasureDef_370 b) :=
    d.convex_measure_prop_lem_1818 h (FilteredRingGrading.convex_measure_eq_lem_2630 _ _ _ ((convex_measure_eq_lem_500 _ _).trans ((matrixLinearDef_1292.integral_eq_lem_164 b).trans (convex_measure_eq_lem_500 _ _))))
  exact matrixLinearDef_1292.matrix_linear_eq_lem_3368.witt_subspace_prop_lem_2 (matrixLinearDef_1292.polynomial_rings_prop_lem_2038 b) matrixLinearDef_1292.matrix_linear_eq_lem_3368.convex_measure_eq_lem_1652 (Eq.trans matrix_linear_eq_lem_3368.symm (Eq.symm matrixLinearDef_1292.matrix_linear_eq_lem_3368.symm))

theorem matrix_linear_eq_lem_10934 {y : M.F} (hy : FilteredRingGrading.WittSubspacePointsNs4 a b y) : d.convexMeasureDef_370 (y ⊞₂ b) = d.convexMeasureDef_370 y ⊞₂ a' := by
  rw [d.core_arithmetic_eq_lem_24402, matrix_linear_eq_lem_13728 matrixLinearDef_1292 h]
  rw [matrix_linear_eq_lem_13728 matrixLinearDef_1292 h, matrixLinearDef_1292.matrix_linear_eq_lem_3368.core_arithmetic_eq_lem_22350 (matrixLinearDef_1292.polynomial_rings_prop_lem_2038 y), matrixLinearDef_1292.integral_eq_lem_164, h.core_arithmetic_eq_lem_22350 hy]
end PolynomialRingsNs712

theorem convex_measure_prop_of_matrix_lem_34 {a b b' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs a b) (h' : FilteredRingGrading.ConvexMeasureShiftNs a b') {ρ κ κ' : Type} [Fintype ρ] [Fintype κ]
    [Fintype κ'] (x : κ → M.F) (y : κ' → M.F) (hx : ∀ i, FilteredRingGrading.WittSubspacePointsNs4 a b (x i) ∧ FilteredRingGrading.WittSubspacePointsNs4 a b' (x i))
    (hy : ∀ k, FilteredRingGrading.WittSubspacePointsNs4 a b (y k) ∧ FilteredRingGrading.WittSubspacePointsNs4 a b' (y k)) (v : κ → ρ → K) (v' : κ' → ρ → K)
    (α : κ → ℝ) (β : κ' → ℝ) :
    matrixLinearDef_900 (M := M) ((⨆ i, suppSumDef (v i) ((x i).step (α i))) ⊔ (⨆ k, suppSumDef (v' k) ((y k ⊞₂ b).step (β k)))) =
    matrixLinearDef_900 (M := M) ((⨆ i, suppSumDef (v i) ((x i).step (α i))) ⊔ (⨆ k, suppSumDef (v' k) ((y k ⊞₂ b').step (β k)))) := by
  obtain ⟨N, d, a', matrixLinearDef_1292, sup⟩ := matrix_linear_exists_lem_190 a
  have read : ∀ c, FilteredRingGrading.ConvexMeasureShiftNs a c → (∀ i, FilteredRingGrading.WittSubspacePointsNs4 a c (x i)) → (∀ k, FilteredRingGrading.WittSubspacePointsNs4 a c (y k)) →
      matrixLinearDef_900 (M := M) ((⨆ i, suppSumDef (v i) ((x i).step (α i))) ⊔ (⨆ k, suppSumDef (v' k) ((y k ⊞₂ c).step (β k)))) =
      matrixLinearDef_900 (M := N) ((⨆ i, suppSumDef (v i) ((d.convexMeasureDef_370 (x i)).step (α i))) ⊔
        (⨆ k, suppSumDef (v' k) ((d.convexMeasureDef_370 (y k) ⊞₂ a').step (β k)))) := fun c hc card_le_lem_444 matrix_linear_eventually_of_submodule_lem_4 => by
    obtain ⟨h_step_hyp_45052, e₁⟩ := matrix_linear_eq_lem_11644 (sup c hc ρ) v fun i => card_le_lem_444 i (α i)
    obtain ⟨h_step_hyp_33306, e₂⟩ := matrix_linear_eq_lem_11644 (sup c hc ρ) v' fun k => hc.convex_measure_eq_lem_6714 (matrix_linear_eventually_of_submodule_lem_4 k) hc.convex_measure_eq_lem_1652 (β k)
    rw [← d.matrix_linear_eq_lem_8036, sup c hc ρ _ _ h_step_hyp_45052 h_step_hyp_33306, e₁, e₂]
    simp only [← d.convex_measure_eq_lem_1106, matrix_linear_eq_lem_10934 matrixLinearDef_1292 hc (matrix_linear_eventually_of_submodule_lem_4 _)]
  rw [read b h (fun i => (hx i).1) fun k => (hy k).1, read b' h' (fun i => (hx i).2) fun k => (hy k).2]

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticProdNs
