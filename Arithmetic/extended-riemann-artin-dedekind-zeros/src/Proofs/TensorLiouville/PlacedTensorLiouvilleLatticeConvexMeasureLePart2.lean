module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart46
public import Proofs.TensorLiouville.PlacedTensorLiouvilleConvexMeasure2Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u
open CoreArithmeticNs3666

theorem FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_le_lem_1708 {L : Type*} [CoreArithmeticExtendNs4 L] {x x' : FilteredRingGrading L} (h : FilteredRingGrading.ConvexMeasureShiftNs x x') (A : ℝ≥0) :
    dist x' (x'.convex_measure_le_lem_8 A) = dist x (x.convex_measure_le_lem_8 A) := by
  have e : ∀ z : FilteredRingGrading L, dist z (z.convex_measure_le_lem_8 A) = √(∫ a, (max (|a| - A) 0) ^ 2 ∂z.schemes_curves_eq_lem_2) := fun z => by
    rw [← FilteredRingGrading.measurable_abs_integral_le_lem_2, Real.sqrt_sq dist_nonneg]
  rw [e, e, h.schemes_curves_eq_lem_2, integral_map measurable_neg.aemeasurable (by fun_prop)]
  simp [abs_neg]

section Lattice
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CoreArithmeticExtendNs4 (L i)] {N : Type u} [CoreArithmeticExtendNs4 N]
  {x x' : ∀ i, FilteredRingGrading (L i)}

theorem FilteredRingGrading.TensorLiouvilleNs82.matrix_linear_eq_lem_3368 (hx : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x) (h : ∀ i, FilteredRingGrading.ConvexMeasureShiftNs (x i) (x' i)) : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x' :=
  fun ε hε => (hx ε hε).imp fun _ hA => hA.mono fun i hi => by rwa [(h i).convex_measure_le_lem_1708]

theorem FilteredRingGrading.TensorLiouvilleNs82.tensor_liouville_prop_of_tendsto_lem_4 (hx : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x)
    (h : Tendsto (fun i => dist (x i) (x' i)) 𝒰 (𝓝 0)) : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x' :=
  FilteredRingGrading.TensorLiouvilleNs82.tensor_liouville_prop_lem_4 fun _ hε =>
    ⟨x, hx, (h.eventually (ge_mem_nhds hε)).mono fun _ hi => by rwa [dist_comm]⟩

namespace CoreArithmeticExtendNs4.TensorLiouvilleNs12
variable (U : CoreArithmeticExtendNs4.TensorLiouvilleNs12 𝒰 L N)

theorem tensor_liouville_eq_of_tendsto_lem_2 (hx : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x)
    (h : Tendsto (fun i => dist (x i) (x' i)) 𝒰 (𝓝 0)) : U.convexMeasureDef_2 x = U.convexMeasureDef_2 x' :=
  dist_eq_zero.1 (tendsto_nhds_unique (U.tendsto_eq_lem_554 hx (hx.tensor_liouville_prop_of_tendsto_lem_4 h)) h)

theorem tensor_liouville_eq_lem_958 (hx : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x) (h : ∀ i, FilteredRingGrading.ConvexMeasureShiftNs (x i) (x' i)) :
    FilteredRingGrading.ConvexMeasureShiftNs (U.convexMeasureDef_2 x) (U.convexMeasureDef_2 x') := by
  have e := (U.tensor_liouville_eq_lem_670 hx (hx.matrix_linear_eq_lem_3368 h)).2
  rw [show (fun i => x i ⊞₂ x' i) = fun i => (FilteredRingGrading.const 0 : FilteredRingGrading (L i)) from
    funext fun i => (h i).trans FilteredRingGrading.convex_measure_eq_lem_136, (U.tendsto_eq_lem_6 0).2, ← FilteredRingGrading.convex_measure_eq_lem_136] at e
  exact e.symm

theorem tensor_liouville_prop_lem_110 (hx : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x) (hx' : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x') {S : ∀ i, L i}
    (h : ∀ i, FilteredRingGrading.ConvexMeasureShiftNs2 (x i) (x' i) (S i)) :
    FilteredRingGrading.ConvexMeasureShiftNs2 (U.convexMeasureDef_2 x) (U.convexMeasureDef_2 x') (U.cls S) := by
  obtain ⟨hS, hS'⟩ := U.tensor_liouville_eq_lem_94 S
  have t := (U.tendsto_eq_lem_540 hS hx).add (U.tendsto_eq_lem_540 hS hx')
  rw [hS'] at t
  exact tendsto_nhds_unique t (tendsto_const_nhds.congr fun i => Eq.symm (h i))
end CoreArithmeticExtendNs4.TensorLiouvilleNs12
end Lattice

namespace ConvexMeasureNs826
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]

theorem tensor_liouville_eq_lem_538 {M : ConvexMeasureNs826.{u} R} (x : M.F) (A : ℝ≥0) :
    (convexMeasureDef_772 ι x).convex_measure_le_lem_8 A = convexMeasureDef_772 ι (x.convex_measure_le_lem_8 A) :=
  FilteredRingGrading.convex_measure_le_lem_124 dense_univ fun a _ => by
    simp only [FilteredRingGrading.convex_measure_le_lem_2954, convex_measure_eq_lem_3978]
    split_ifs <;> simp

theorem tensor_liouville_eq_lem_824 {M : ConvexMeasureNs826.{u} R} {J : Sort*} (U : J → M.Sub Unit) :
    ((⨅ j, U j).pow ι : M.Sub ι) = ⨅ j, ((U j).pow ι : M.Sub ι) := by
  simp only [CoreArithmeticNs170.Sub.submodule_le_lem_2, ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_6, Finset.inf_eq_iInf, Finset.mem_univ, iInf_true]
  exact iInf_comm

section Pow
variable {I : Type} {𝒰 : Ultrafilter I} {P : I → ConvexMeasureNs826.{u} R} {N : ConvexMeasureNs826.{u} R} {x : ∀ i, (P i).F}

theorem card_lt_lem_8 (hx : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x) : FilteredRingGrading.TensorLiouvilleNs82 𝒰 fun i => convexMeasureDef_772 ι (x i) := by
  intro ε hε
  obtain ⟨A, hA⟩ := hx (ε / (√(Fintype.card ι) + 1)) (div_pos hε (by positivity))
  refine ⟨A, hA.mono fun i hi => ?_⟩
  rw [le_div_iff₀ (by positivity)] at hi
  rw [tensor_liouville_eq_lem_538]
  refine (FilteredRingGrading.convex_measure_le_lem_1036 _ _ _ _ _ _ _).trans ?_
  nlinarith [dist_nonneg (x := x i) (y := (x i).convex_measure_le_lem_8 A)]

theorem TensorLiouvilleNs12.tensor_liouville_eq_lem_386 (U : TensorLiouvilleNs12 𝒰 P N) (hx : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x) :
    convexMeasureDef_772 ι (U.convexMeasureDef_2 x) = (U.tensorLiouvilleDef_124 ι).convexMeasureDef_2 fun i => convexMeasureDef_772 ι (x i) :=
  FilteredRingGrading.convex_measure_le_lem_124 dense_univ fun a _ => by
    simp only [ConvexMeasureNs826.TensorLiouvilleNs12.convexMeasureDef_2, convex_measure_eq_lem_3978, (U.tensorLiouvilleDef_124 Unit).tensor_liouville_mem_lem_18 hx,
      (U.tensorLiouvilleDef_124 ι).tensor_liouville_mem_lem_18 (card_lt_lem_8 hx), tensor_liouville_eq_lem_824, TensorLiouvilleNs12.mono_eq_lem_128, ← U.tensor_liouville_eventually_lem_64]
end Pow

theorem ConvexMeasureNs2184.tensor_liouville_le_lem_238 {M N : ConvexMeasureNs826.{u} R} {d : ConvexMeasureNs2184 M N} {V : M.F} {V' : N.F}
    (matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs (d.convexMeasureDef_370 V) V') (polynomial_rings_prop_lem_2038 : ∀ x, FilteredRingGrading.WittSubspacePointsNs4 (d.convexMeasureDef_370 V) V' (d.convexMeasureDef_370 x))
    (integral_eq_lem_164 : ∀ x, tensorLiouvilleDef_126 (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 V) = tensorLiouvilleDef_126 x V) (x y : M.F) (t : ℝ≥0) :
    dist (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 y) ≤ dist (x ⊞₂ t • V) (y ⊞₂ t • V) := by
  have hb : ∀ z, d.convexMeasureDef_370 (z ⊞₂ t • V) = d.convexMeasureDef_370 z ⊞₂ t • d.convexMeasureDef_370 V := fun z => by
    rw [← d.core_arithmetic_eq_lem_14476]
    exact d.core_arithmetic_eq_lem_24402 (by rw [d.core_arithmetic_eq_lem_14476, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, integral_eq_lem_164])
  rw [← (matrix_linear_eq_lem_3368.smul t).convex_measure_eq_lem_7224 (matrix_linear_eq_lem_3368.convex_measure_eq_lem_2440 (polynomial_rings_prop_lem_2038 x) t) (matrix_linear_eq_lem_3368.convex_measure_eq_lem_2440 (polynomial_rings_prop_lem_2038 y) t), ← hb,
    ← hb]
  simpa using d.convex_measure_le_lem_844.dist_le_mul (x ⊞₂ t • V) (y ⊞₂ t • V)

theorem tendsto_eq_lem_160 {M : ConvexMeasureNs826.{u} R} (V x y : M.F) :
    Tendsto (fun r : ℝ≥0 => dist (r • V ⊞₂ x) (r • V ⊞₂ y)) atTop
      (𝓝 (⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V))) := by
  exact (tendsto_atTop_ciInf (convex_measure_eq_lem_4816 V x y) ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩
    ).congr fun r => by rw [convex_measure_eq_lem_5090 x, convex_measure_eq_lem_5090 y]

private theorem tensor_liouville_eq_lem_110 {I : Type} {𝒰 : Ultrafilter I} {M : ConvexMeasureNs826.{u} R} (C : I → M.ConvexMeasureClassesNs)
    (x : M.F) : FilteredRingGrading.TensorLiouvilleNs82 𝒰 fun i => (C i).convex_measure_eq_lem_2172 x :=
  FilteredRingGrading.TensorLiouvilleNs82.tensor_liouville_prop_lem_118 (μ := x.schemes_curves_eq_lem_2) (Eventually.of_forall fun i => by
    rw [← ConvexMeasureClassesNs.tensor_liouville_eq_lem_750]; exact ConvexMeasureNs2184.convex_measure_eq_lem_4110 _ x)

section Limit
variable {M N : ConvexMeasureNs826.{u} R} {I : Type} {𝒰 : Ultrafilter I} {C : I → M.ConvexMeasureClassesNs}
  (U : TensorLiouvilleNs12 𝒰 (fun i => (C i).matrixLinearDef_1292) N) {V : M.F} {v : ∀ i, Fin (C i).n → ℝ}
  (sum_ne_zero_of_abs_lem : Tendsto (fun i => dist ((C i).convex_measure_eq_lem_2172 V) ((C i).matrixLinearDef_390 (v i))) 𝒰 (𝓝 0))
include sum_ne_zero_of_abs_lem

theorem tensor_liouville_eq_lem_568 : FilteredRingGrading.TensorLiouvilleNs82 𝒰 fun i => (C i).matrixLinearDef_390 (v i) :=
  (tensor_liouville_eq_lem_110 C V).tensor_liouville_prop_of_tendsto_lem_4 sum_ne_zero_of_abs_lem

theorem tensor_liouville_eq_lem_660 : FilteredRingGrading.TensorLiouvilleNs82 𝒰 fun i => (C i).matrixLinearDef_390 fun j => -v i j :=
  (tensor_liouville_eq_lem_568 sum_ne_zero_of_abs_lem).matrix_linear_eq_lem_3368 fun i => (C i).matrix_linear_eq_lem_3322 (v i)

theorem TensorLiouvilleNs12.tensor_liouville_eq_lem_764 :
    (U.core_arithmetic_le_of_poly_lem_2 fun i => (C i).core_arithmetic_le_of_poly_lem_2).convexMeasureDef_370 V = U.convexMeasureDef_2 fun i => (C i).matrixLinearDef_390 (v i) := by
  simpa only [U.tensor_liouville_eq_lem_750, ConvexMeasureClassesNs.tensor_liouville_eq_lem_750] using
    (U.tensorLiouvilleDef_124 Unit).tensor_liouville_eq_of_tendsto_lem_2 (tensor_liouville_eq_lem_110 C V) sum_ne_zero_of_abs_lem

theorem TensorLiouvilleNs12.tensor_liouville_eq_lem_302 (S : M.Sub ι) :
    FilteredRingGrading.ConvexMeasureShiftNs2 (convexMeasureDef_772 ι ((U.core_arithmetic_le_of_poly_lem_2 fun i => (C i).core_arithmetic_le_of_poly_lem_2).convexMeasureDef_370 V))
      (convexMeasureDef_772 ι (U.convexMeasureDef_2 fun i => (C i).matrixLinearDef_390 fun j => -v i j))
      ((U.core_arithmetic_le_of_poly_lem_2 fun i => (C i).core_arithmetic_le_of_poly_lem_2).matrixLinearDef_1292 ι S) := by
  have h1 := tensor_liouville_eq_lem_568 sum_ne_zero_of_abs_lem
  have h2 := tensor_liouville_eq_lem_660 sum_ne_zero_of_abs_lem
  rw [U.tensor_liouville_eq_lem_764 sum_ne_zero_of_abs_lem, U.tensor_liouville_eq_lem_386 h1, U.tensor_liouville_eq_lem_386 h2, U.tensor_liouville_eq_lem_260]
  exact (U.tensorLiouvilleDef_124 ι).tensor_liouville_prop_lem_110 (card_lt_lem_8 h1) (card_lt_lem_8 h2) fun i =>
    (C i).matrix_linear_eq_lem_6536 (v i) S

theorem TensorLiouvilleNs12.tensor_liouville_eq_lem_120 (hC : ∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) :
    TensorLiouvilleNs98 (U.core_arithmetic_le_of_poly_lem_2 fun i => (C i).core_arithmetic_le_of_poly_lem_2) V (U.convexMeasureDef_2 fun i => (C i).matrixLinearDef_390 fun j => -v i j) := by
  have h1 := tensor_liouville_eq_lem_568 sum_ne_zero_of_abs_lem
  have h2 := tensor_liouville_eq_lem_660 sum_ne_zero_of_abs_lem
  have matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs ((U.core_arithmetic_le_of_poly_lem_2 fun i => (C i).core_arithmetic_le_of_poly_lem_2).convexMeasureDef_370 V)
      (U.convexMeasureDef_2 fun i => (C i).matrixLinearDef_390 fun j => -v i j) := by
    rw [U.tensor_liouville_eq_lem_764 sum_ne_zero_of_abs_lem]
    exact (U.tensorLiouvilleDef_124 Unit).tensor_liouville_eq_lem_958 h1 fun i => (C i).matrix_linear_eq_lem_3322 (v i)
  have polynomial_rings_prop_lem_2038 : ∀ x, FilteredRingGrading.WittSubspacePointsNs4 ((U.core_arithmetic_le_of_poly_lem_2 fun i => (C i).core_arithmetic_le_of_poly_lem_2).convexMeasureDef_370 V)
      (U.convexMeasureDef_2 fun i => (C i).matrixLinearDef_390 fun j => -v i j) ((U.core_arithmetic_le_of_poly_lem_2 fun i => (C i).core_arithmetic_le_of_poly_lem_2).convexMeasureDef_370 x) :=
    fun x a => by
      rw [U.tensor_liouville_eq_lem_764 sum_ne_zero_of_abs_lem, ConvexMeasureNs2184.convex_measure_eq_lem_1106, U.tensor_liouville_eq_lem_260]
      exact (U.tensorLiouvilleDef_124 Unit).tensor_liouville_prop_lem_110 h1 h2 fun i => (C i).matrix_linear_eq_lem_2792 (v i) (x.step a)
  have integral_eq_lem_164 : ∀ x, tensorLiouvilleDef_126 ((U.core_arithmetic_le_of_poly_lem_2 fun i => (C i).core_arithmetic_le_of_poly_lem_2).convexMeasureDef_370 x)
      ((U.core_arithmetic_le_of_poly_lem_2 fun i => (C i).core_arithmetic_le_of_poly_lem_2).convexMeasureDef_370 V) = tensorLiouvilleDef_126 x V := fun x => by
    simp only [U.tensor_liouville_eq_lem_750, ConvexMeasureClassesNs.tensor_liouville_eq_lem_750]
    exact tendsto_nhds_unique ((U.tensorLiouvilleDef_124 Unit).tendsto_eq_lem_540 (tensor_liouville_eq_lem_110 C x) (tensor_liouville_eq_lem_110 C V))
      (tendsto_const_nhds.congr fun i => ((C i).abs_le_lem_2006 (hC i) x).symm)
  refine ⟨matrix_linear_eq_lem_3368, polynomial_rings_prop_lem_2038, integral_eq_lem_164, fun x y => ?_⟩
  convert tendsto_eq_lem_160 V x y using 2
  refine le_antisymm (le_ciInf fun t => ConvexMeasureNs2184.tensor_liouville_le_lem_238 matrix_linear_eq_lem_3368 polynomial_rings_prop_lem_2038 integral_eq_lem_164 x y t) ?_
  simp only [U.tensor_liouville_eq_lem_750, ConvexMeasureClassesNs.tensor_liouville_eq_lem_750]
  exact ge_of_tendsto ((U.tensorLiouvilleDef_124 Unit).tendsto_eq_lem_554 (tensor_liouville_eq_lem_110 C x) (tensor_liouville_eq_lem_110 C y))
    (Eventually.of_forall fun i => (C i).convex_measure_le_lem_832 (hC i) x y)
end Limit

theorem tensor_liouville_exists_lem_100 (M : ConvexMeasureNs826.{u} R) (V : M.F) {G : Type} [Group G] (a : ConvexMeasureNs1594 G M)
    (hV : ∀ g, a.convexMeasureDef_370 g V = V) : ∃ (C : ℕ → M.ConvexMeasureClassesNs) (𝒰 : Ultrafilter ℕ) (N : ConvexMeasureNs826.{u} R)
      (U : TensorLiouvilleNs12 𝒰 (fun i => (C i).matrixLinearDef_1292) N) (V' : N.F) (b : ConvexMeasureNs1594 G N),
      (∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) ∧ (𝒰 : Filter ℕ) ≤ atTop ∧
      TensorLiouvilleNs98 (U.core_arithmetic_le_of_poly_lem_2 fun i => (C i).core_arithmetic_le_of_poly_lem_2) V V' ∧ (U.core_arithmetic_le_of_poly_lem_2 fun i => (C i).core_arithmetic_le_of_poly_lem_2).IsConvexMeasureLePred124 a b ∧
      (∀ g, b.convexMeasureDef_370 g V' = V') ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), FilteredRingGrading.ConvexMeasureShiftNs2 (convexMeasureDef_772 ι ((U.core_arithmetic_le_of_poly_lem_2 fun i => (C i).core_arithmetic_le_of_poly_lem_2).convexMeasureDef_370 V))
        (convexMeasureDef_772 ι V') ((U.core_arithmetic_le_of_poly_lem_2 fun i => (C i).core_arithmetic_le_of_poly_lem_2).matrixLinearDef_1292 ι S) := by
  choose C v hC h_step_hyp_47996 using fun n : ℕ =>
    convex_measure_exists_lem_218 V (Nat.one_div_pos_of_nat : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have hle : (𝒰 : Filter ℕ) ≤ atTop := hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop
  obtain ⟨N, ⟨U⟩⟩ := ConvexMeasureStruct94 𝒰 (fun i => (C i).matrixLinearDef_1292) M.mass_2 fun i => (ConvexMeasureNs2184.mass_2 (C i).core_arithmetic_le_of_poly_lem_2).le
  have sum_ne_zero_of_abs_lem : Tendsto (fun i => dist ((C i).convex_measure_eq_lem_2172 V) ((C i).matrixLinearDef_390 (v i))) 𝒰 (𝓝 0) :=
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (h_step_hyp_47996 n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat).mono_left hle
  have complex_analytic_mem_lem_166 : ∀ i g j, (a.hom g).app Unit ((C i).c j) = (C i).c j := fun i g j => by
    rcases hC i j with h | h | ⟨t, h⟩ <;> rw [h]
    exacts [map_top _, map_bot _, by simpa using congrArg (fun z : M.F => z.step t) (hV g)]
  choose matrix_det_ne_zero_of_lin_indep_lem_4 hbe hbl using fun i => (C i).convex_measure_eq_lem_5202 a (complex_analytic_mem_lem_166 i)
  obtain ⟨B, hB⟩ := U.tensor_liouville_eq_lem_528 matrix_det_ne_zero_of_lin_indep_lem_4
  refine ⟨C, 𝒰, N, U, U.convexMeasureDef_2 fun i => (C i).matrixLinearDef_390 fun j => -v i j, B, hC, hle,
    U.tensor_liouville_eq_lem_120 sum_ne_zero_of_abs_lem hC, U.tensor_liouville_prop_lem_54 _ hbe hB, fun g => ?_, fun ι _ S => U.tensor_liouville_eq_lem_302 sum_ne_zero_of_abs_lem S⟩
  rw [U.tensor_liouville_eq_lem_812 (fun i => (matrix_det_ne_zero_of_lin_indep_lem_4 i).convex_measure_eq_lem_6806 g) (fun S => hB g Unit S) (tensor_liouville_eq_lem_660 sum_ne_zero_of_abs_lem)]
  exact congrArg U.convexMeasureDef_2 (funext fun i => (C i).matrix_linear_eq_lem_13592 (complex_analytic_mem_lem_166 i) (hbl i) g _)
end ConvexMeasureNs826

end PlacedTensorLiouville
