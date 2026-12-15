module

public import Proofs.ConvexMeasure.MatrixLinearNs370AlgClosureLoc6
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)}

section Curves
variable (N : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F} (s : OnePoint (ZMod p))
@[simp] theorem zmod_mem_lem_34 (v : OnePoint (ZMod p)) : Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) (linear_recurrence_le_lem p v) = v :=
  Function.leftInverse_invFun (linear_recurrence_le_lem p).injective v
theorem convex_measure_eq_lem_7684 (h : ∀ v ∈ N, z v = z' v) : zmodDef_6 p N z s = zmodDef_6 p N z' s :=
  convex_measure_eq_zero_lem_892 p _ _ _ _ (Finset.forall_mem_map.2 fun v core_arithmetic_eq_lem_15176 => by simpa using h v core_arithmetic_eq_lem_15176)
theorem sum_le_lem_1458 : dist (zmodDef_6 p N z s) (zmodDef_6 p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) :=
  (sum_eq_zero_lem_60 p _ _ _ _).trans_eq (by simp)
theorem matrix_linear_eq_zero_lem_1662 : zmodDef_6 p N (fun _ => (0 : M.F)) s = 0 := sum_eq_zero_lem_204 p _ _
theorem matrix_linear_mem_lem_1990 (s') : norm_integral_eq_of_measurable_lem (zmodDef_6 p N z s) = norm_integral_eq_of_measurable_lem (zmodDef_6 p N z s') := convex_measure_le_lem_3820 p _ _ _ _
variable {n n' : M.F} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (hk : ∀ v ∈ N, ConvexMeasureNs1122 n n' (z v))
include hn hk
theorem convex_measure_prop_lem_1720 : ConvexMeasureNs1122 n n' (zmodDef_6 p N z s) :=
  (hn.polynomial_rings_iff_lem_330 _).1 (convex_measure_prop_lem_498 p _ _ _ hn (Finset.forall_mem_map.2 fun v core_arithmetic_eq_lem_15176 => by
    simpa using (hn.polynomial_rings_iff_lem_330 _).2 (hk v core_arithmetic_eq_lem_15176)))
theorem card_eq_lem_136 (c : ℝ≥0) : zmodDef_6 p N (fun v => z v ⊞₂ c • n) s = zmodDef_6 p N z s ⊞₂ (N.card * c) • n := by
  have := sum_mem_lem_820 p (N.map (linear_recurrence_le_lem p)) (fun v => z (Function.invFun (linear_recurrence_le_lem p) v)) (linear_recurrence_le_lem p s) hn
    (Finset.forall_mem_map.2 fun v core_arithmetic_eq_lem_15176 => by simpa using (hn.polynomial_rings_iff_lem_330 _).2 (hk v core_arithmetic_eq_lem_15176)) fun _ => c
  simpa [zmodDef_6] using this
end Curves

section IsPrimeZmodLtPred8
variable {s t : OnePoint (ZMod p)}
theorem zmod_eq_zero_lem_24 (s : OnePoint (ZMod p)) : absZmodDef_42 s (absZmodDef_34 s) = 0 := matrix_linear_iff_of_zmod_lem_2.2 rfl
theorem lin_indep_zmod_ne_zero_lem (h : s ≠ t) : absZmodDef_42 s (absZmodDef_34 t) ≠ 0 := mt matrix_linear_iff_of_zmod_lem_2.1 h
theorem lin_indep_zmod_eq_lem_14 (h : s ≠ t) : LinearIndependent (ZMod p) ![absZmodDef_34 s, absZmodDef_34 t] :=
  LinearIndependent.pair_iff.2 fun a b e => by
    have h₁ := congrArg (absZmodDef_42 s) e
    have h₂ := congrArg (absZmodDef_42 t) e
    simp only [map_add, _root_.map_smul, zmod_eq_zero_lem_24, smul_eq_mul, mul_zero, zero_add, add_zero, map_zero] at h₁ h₂
    exact ⟨(mul_eq_zero.1 h₂).resolve_right (lin_indep_zmod_ne_zero_lem h.symm), (mul_eq_zero.1 h₁).resolve_right (lin_indep_zmod_ne_zero_lem h)⟩
theorem lin_indep_zmod_eq_lem_12 (h : s ≠ t) : LinearIndependent (ZMod p) ![absZmodDef_42 s, absZmodDef_42 t] :=
  LinearIndependent.pair_iff.2 fun a b e => by
    have h₁ := LinearMap.congr_fun e (absZmodDef_34 s)
    have h₂ := LinearMap.congr_fun e (absZmodDef_34 t)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, zmod_eq_zero_lem_24, smul_eq_mul, mul_zero, zero_add, add_zero,
      LinearMap.zero_apply] at h₁ h₂
    exact ⟨(mul_eq_zero.1 h₂).resolve_right (lin_indep_zmod_ne_zero_lem h), (mul_eq_zero.1 h₁).resolve_right (lin_indep_zmod_ne_zero_lem h.symm)⟩
end IsPrimeZmodLtPred8

variable (B : ConvexMeasureNs198 p M)
abbrev matrix_linear_prop_of_mvpoly_poly_lem_16 (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := B.F γ (absZmodDef_34 s)
abbrev hyp (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := B.H γ (absZmodDef_42 s)
def V (γ : ℝ → ℝ≥0) : M.F := B.F γ (e p 0) ⊞₂ B.F γ (e p 1)
def V' (γ : ℝ → ℝ≥0) : M.F := B.H γ (IsZmodEventuallyPred p 0) ⊞₂ B.H γ (IsZmodEventuallyPred p 1)
def convex_measure_eq_lem_6218 (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := (1 / 2 : ℝ≥0) • (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ s ⊞₂ hyp B γ s)
abbrev matrixLinearDef_862 (x : B.M₀.F) : M.F := ConvexMeasureNs826.matrix_linear_prop_lem_2170 B.φ (B.matrixLinearDef_900 Unit) x
include B in
theorem convex_measure_eq_lem_1214 : M.mass_2 = 1 := by
  rw [← B.mass, ConvexMeasureNs826.mass_2, ConvexMeasureNs826.mass_2, ← B.matrixLinearDef_900 Unit ⊤]
  exact congrArg _ (B.φ.app Unit).map_top'.symm

variable {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ') {s t : OnePoint (ZMod p)}
include hγ
theorem convex_measure_eq_lem_5782 (d) : B.F γ d = matrixLinearDef_862 B ((B.B.convex_measure_ne_zero_lem_166 ⟨γ, hγ⟩).F d) := dite_eq_left hγ
theorem convex_measure_eq_lem_4866 (φ) : B.H γ φ = matrixLinearDef_862 B ((B.B.convex_measure_ne_zero_lem_166 ⟨γ, hγ⟩).H φ) := dite_eq_left hγ
theorem matrix_linear_eq_of_zmod_lem_94 : V B γ = matrixLinearDef_862 B (B.B.convex_measure_ne_zero_lem_166 ⟨γ, hγ⟩).V := by rw [V, convex_measure_eq_lem_5782 B hγ, convex_measure_eq_lem_5782 B hγ, ← convex_measure_eq_lem_1150]; rfl
theorem matrix_linear_eq_lem_5120 : V' B γ = matrixLinearDef_862 B (B.B.convex_measure_ne_zero_lem_166 ⟨γ, hγ⟩).V' := by rw [V', convex_measure_eq_lem_4866 B hγ, convex_measure_eq_lem_4866 B hγ, ← convex_measure_eq_lem_1150]; rfl
theorem matrix_linear_eq_lem_2558 (s) : convex_measure_eq_lem_6218 B γ s = matrixLinearDef_862 B ((B.B.convex_measure_ne_zero_lem_166 ⟨γ, hγ⟩).convex_measure_eq_lem_6218 s) := by
  rw [convex_measure_eq_lem_6218, matrix_linear_prop_of_mvpoly_poly_lem_16, hyp, convex_measure_eq_lem_5782 B hγ, convex_measure_eq_lem_4866 B hγ, ← convex_measure_eq_lem_1150, ← convex_measure_eq_zero_lem_1064]; rfl
theorem matrix_linear_ne_zero_lem_712 : FilteredRingGrading.ConvexMeasureShiftNs (V B γ) (V' B γ) := by
  rw [matrix_linear_eq_of_zmod_lem_94 B hγ, matrix_linear_eq_lem_5120 B hγ]
  exact (convex_measure_eq_lem_2072 _ _).2 (ConvexMeasureNs34.matrix_linear_ne_zero_lem_712 _)
theorem matrix_linear_eq_lem_4380 (h : s ≠ t) : FilteredRingGrading.ConvexMeasureShiftNs (convex_measure_eq_lem_6218 B γ s) (convex_measure_eq_lem_6218 B γ t) := by
  rw [matrix_linear_eq_lem_2558 B hγ, matrix_linear_eq_lem_2558 B hγ]
  exact (convex_measure_eq_lem_2072 _ _).2 (ConvexMeasureNs34.matrix_linear_eq_lem_6532 _ h)
theorem matrix_linear_eq_lem_5148 (s) : convex_measure_eq_lem_6218 B γ s ⊞₂ (1 / 2 : ℝ≥0) • V B γ = matrix_linear_prop_of_mvpoly_poly_lem_16 B γ s ∧
    convex_measure_eq_lem_6218 B γ s ⊞₂ (1 / 2 : ℝ≥0) • V' B γ = hyp B γ s := by
  rw [matrix_linear_eq_lem_2558 B hγ, matrix_linear_eq_of_zmod_lem_94 B hγ, matrix_linear_eq_lem_5120 B hγ, matrix_linear_prop_of_mvpoly_poly_lem_16, hyp, convex_measure_eq_lem_5782 B hγ, convex_measure_eq_lem_4866 B hγ, ← convex_measure_eq_zero_lem_1064, ← convex_measure_eq_zero_lem_1064, ← convex_measure_eq_lem_1150,
    ← convex_measure_eq_lem_1150, (ConvexMeasureNs34.matrix_linear_eq_lem_5148 _ s).1, (ConvexMeasureNs34.matrix_linear_eq_lem_5148 _ s).2]
  exact ⟨rfl, rfl⟩
include hγ' in
theorem matrix_linear_prop_lem_1964 (s) : ConvexMeasureNs1122 (V B γ) (V' B γ) (convex_measure_eq_lem_6218 B γ' s) ∧ ConvexMeasureNs1122 (V B γ) (V' B γ) (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ' s) ∧
    ConvexMeasureNs1122 (V B γ) (V' B γ) (hyp B γ' s) := by
  have h := (B.B.convex_measure_eq_lem_100 ⟨γ', hγ'⟩ ⟨γ, hγ⟩).matrix_linear_prop_lem_852 s
  simp only [ConvexMeasureNs1122, ← (matrix_linear_ne_zero_lem_712 B hγ).polynomial_rings_iff_lem_330]
  rw [matrix_linear_eq_of_zmod_lem_94 B hγ, matrix_linear_eq_lem_5120 B hγ, matrix_linear_eq_lem_2558 B hγ', matrix_linear_prop_of_mvpoly_poly_lem_16, hyp, convex_measure_eq_lem_5782 B hγ', convex_measure_eq_lem_4866 B hγ']
  exact ⟨(convex_measure_prop_lem_716 _ _).2 h.1, (convex_measure_prop_lem_716 _ _).2 h.2.1, (convex_measure_prop_lem_716 _ _).2 h.2.2⟩
theorem matrix_linear_eq_zero_lem_1516 (h : s ≠ t) : V B γ = matrix_linear_prop_of_mvpoly_poly_lem_16 B γ s ⊞₂ matrix_linear_prop_of_mvpoly_poly_lem_16 B γ t ∧ V' B γ = hyp B γ s ⊞₂ hyp B γ t := by
  have o : V B γ ⊞₂ V' B γ = 0 := matrix_linear_ne_zero_lem_712 B hγ
  have o' : V' B γ ⊞₂ V B γ = 0 := (convex_measure_eq_lem_5090 _ _).trans o
  have matrix_linear_mem_lem_2650 : convex_measure_eq_lem_6218 B γ s ⊞₂ convex_measure_eq_lem_6218 B γ t = 0 := matrix_linear_eq_lem_4380 B hγ h
  have sumDef_80 := (matrix_linear_prop_lem_1964 B hγ hγ s).1
  have kt := (matrix_linear_prop_lem_1964 B hγ hγ t).1
  rw [← (matrix_linear_eq_lem_5148 B hγ s).1, ← (matrix_linear_eq_lem_5148 B hγ t).1, ← (matrix_linear_eq_lem_5148 B hγ s).2, ← (matrix_linear_eq_lem_5148 B hγ t).2,
    convex_measure_eq_lem_2372 _ _ _ (ConvexMeasureNs1122.convex_measure_eq_lem_5946 o sumDef_80 kt), convex_measure_eq_lem_2372 _ _ _ (ConvexMeasureNs1122.convex_measure_eq_lem_5946 o' sumDef_80.symm kt.symm), matrix_linear_mem_lem_2650]
  norm_num

section Products
open Classical
include hγ'
theorem integral_eq_lem_74 (s t) :
    tensorLiouvilleDef_126 (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ s) (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ' t) = if s = t then ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m else 0 := by
  split_ifs with h
  exacts [h ▸ B.lin_indep_integral_zmod_eq_zero_lem_2 hγ hγ' (matrix_linear_ne_zero_of_zmod_lem_20 s), B.integral_ne_zero_of_lin_indep_zmod_lem hγ hγ' (lin_indep_zmod_eq_lem_14 h)]
theorem integral_eq_lem_88 (s t) :
    tensorLiouvilleDef_126 (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ s) (hyp B γ' t) = if s = t then 0 else -∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  split_ifs with h
  exacts [B.integral_eq_zero_lem_22 hγ hγ' (matrix_linear_eq_of_zmod_lem_28 t) (matrix_linear_ne_zero_of_zmod_lem_20 s) (matrix_linear_iff_of_zmod_lem_2.2 h.symm),
    B.integral_eq_lem_466 hγ hγ' (matrix_linear_eq_of_zmod_lem_28 t) (lin_indep_zmod_ne_zero_lem (Ne.symm h))]
theorem integral_eq_lem_40 (s t) :
    tensorLiouvilleDef_126 (hyp B γ s) (hyp B γ' t) = if s = t then ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m else 0 := by
  split_ifs with h
  exacts [h ▸ B.lin_indep_integral_zmod_eq_zero_lem hγ hγ' (matrix_linear_eq_of_zmod_lem_28 s),
    B.convex_measure_eq_zero_of_lin_indep_zmod_lem hγ hγ' (matrix_linear_eq_of_zmod_lem_28 s) (matrix_linear_eq_of_zmod_lem_28 t) (lin_indep_zmod_eq_lem_12 h)]
theorem matrix_linear_eq_zero_lem_750 (h0 : ∀ μ, γ μ * γ' μ = 0) (s t) : tensorLiouvilleDef_126 (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ s) (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ' t) = 0 ∧
    tensorLiouvilleDef_126 (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ s) (hyp B γ' t) = 0 ∧ tensorLiouvilleDef_126 (hyp B γ s) (hyp B γ' t) = 0 := by
  have : ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m = 0 := by simp only [← NNReal.coe_mul, h0, NNReal.coe_zero, integral_zero]
  simp [integral_eq_lem_74 B hγ hγ', integral_eq_lem_88 B hγ hγ', integral_eq_lem_40 B hγ hγ', this]
end Products

omit hγ in
def MatrixLinearProductsNs (γ : ℝ → ℝ≥0) (y : M.F) : Prop := ∀ s, 0 ≤ tensorLiouvilleDef_126 y (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ s) ∧ 0 ≤ tensorLiouvilleDef_126 y (hyp B γ s)
variable {B} {y y' : M.F}
theorem matrix_linear_eq_zero_lem_924 (h : B.ConvexMeasureNs1268 y) : MatrixLinearProductsNs B γ y := fun s =>
  ⟨((h.convex_measure_ne_zero_lem_166 hγ).1 _ (matrix_linear_ne_zero_of_zmod_lem_20 s)).ge, ((h.convex_measure_ne_zero_lem_166 hγ).2.1 _ (matrix_linear_eq_of_zmod_lem_28 s)).ge⟩
include hγ' in
theorem matrix_linear_eq_lem_6376 (h0 : ∀ μ, γ μ * γ' μ = 0) (s) : MatrixLinearProductsNs B γ' (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ s) := fun t =>
  ⟨(matrix_linear_eq_zero_lem_750 B hγ hγ' h0 s t).1.ge, (matrix_linear_eq_zero_lem_750 B hγ hγ' h0 s t).2.1.ge⟩
omit hγ in
theorem MatrixLinearProductsNs.box (h : MatrixLinearProductsNs B γ y) (h' : MatrixLinearProductsNs B γ y') : MatrixLinearProductsNs B γ (y ⊞₂ y') := fun s => by
  simp only [convex_measure_eq_lem_500 (y ⊞₂ y')]
  exact ⟨core_arithmetic_le_lem_5054 (convex_measure_eq_lem_500 y _ ▸ (h s).1) (convex_measure_eq_lem_500 y' _ ▸ (h' s).1),
    core_arithmetic_le_lem_5054 (convex_measure_eq_lem_500 y _ ▸ (h s).2) (convex_measure_eq_lem_500 y' _ ▸ (h' s).2)⟩
theorem MatrixLinearProductsNs.matrix_linear_prop_lem_1964 (h : MatrixLinearProductsNs B γ y) : ConvexMeasureNs1122 (V B γ) (V' B γ) y := by
  have pair := matrix_linear_eq_zero_lem_1516 B hγ (OnePoint.coe_ne_infty (0 : ZMod p))
  refine core_arithmetic_le_lem_4096 (matrix_linear_ne_zero_lem_712 B hγ) ?_ ?_
  · rw [pair.1]; exact core_arithmetic_le_lem_5054 (h _).1 (h _).1
  · rw [pair.2]; exact core_arithmetic_le_lem_5054 (h _).2 (h _).2
theorem MatrixLinearProductsNs.tac_step_8 (h : MatrixLinearProductsNs B γ y) (hst : t ≠ s) : ConvexMeasureNs1122 (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ s) (hyp B γ t) y :=
  core_arithmetic_le_lem_4096 (B.matrix_linear_eq_lem_3368 hγ (matrix_linear_eq_of_zmod_lem_28 t) (lin_indep_zmod_ne_zero_lem hst)) (h s).1 (h t).2
theorem MatrixLinearProductsNs.matrix_linear_prop_lem_2008 (h : MatrixLinearProductsNs B γ y) (hst : s ≠ t) : FilteredRingGrading.WittSubspacePointsNs4 (convex_measure_eq_lem_6218 B γ s) (convex_measure_eq_lem_6218 B γ t) y := by
  have pos : ∀ u, 0 ≤ tensorLiouvilleDef_126 y (convex_measure_eq_lem_6218 B γ u) := fun u => by
    rw [convex_measure_eq_lem_6218, convex_measure_eq_lem_5064]
    exact mul_nonneg (NNReal.coe_nonneg _) (core_arithmetic_le_lem_5054 (h u).1 (h u).2)
  exact ((matrix_linear_eq_lem_4380 B hγ hst).polynomial_rings_iff_lem_330 y).2 (core_arithmetic_le_lem_4096 (matrix_linear_eq_lem_4380 B hγ hst) (pos s) (pos t))

theorem matrix_linear_eq_lem_12798 {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) :
    ConvexMeasureNs512 p fun v => convex_measure_eq_lem_6218 B γ (Function.invFun (linear_recurrence_le_lem p) v) where
  matrix_linear_eq_lem_3368 s s' h := by simpa only [zmod_mem_lem_34] using matrix_linear_eq_lem_4380 B hγ h
  injDef_56 s := by
    classical
    let T : Finset (OnePoint (ZMod p)) := {((0 : ZMod p) : OnePoint _), ((1 : ZMod p) : OnePoint _), OnePoint.infty}
    have card : T.card = 3 := Finset.card_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩
    have three := (B.B.prop_fld_442 I ⟨γ, hγ⟩ (congrFun hI)).primeCardDef B.mass T card s
    simp only [zmod_mem_lem_34, matrix_linear_eq_lem_2558 B hγ]
    rw [convex_measure_prop_lem_1358, ← three]
    congr 2
    ext v
    simp [T, linear_recurrence_le_lem]
theorem MatrixLinearProductsNs.zmod_eq_lem_1176 (h : MatrixLinearProductsNs B γ y) : IsConvexMeasureEqPred28 (fun v => convex_measure_eq_lem_6218 B γ (Function.invFun (linear_recurrence_le_lem p) v)) y := by
  have h₀ : ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) = linear_recurrence_le_lem p (0 : ZMod p) := by simp [linear_recurrence_le_lem]
  have h₁ : ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) = linear_recurrence_le_lem p (1 : ZMod p) := by simp [linear_recurrence_le_lem]
  have h₂ : (OnePoint.infty : OnePoint (AlgClosureLoc6 p)) = linear_recurrence_le_lem p OnePoint.infty := by simp [linear_recurrence_le_lem]
  simp only [IsConvexMeasureEqPred28, h₀, h₁]
  rw [h₂]
  simp only [zmod_mem_lem_34]
  exact ⟨h.matrix_linear_prop_lem_2008 hγ (by simp), h.matrix_linear_prop_lem_2008 hγ (by simp), h.matrix_linear_prop_lem_2008 hγ (by simp)⟩

omit hγ in
theorem matrix_linear_eq_lem_1116 {n n' : M.F} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (hy : ConvexMeasureNs1122 n n' y) (hy' : ConvexMeasureNs1122 n n' y') (c : ℝ≥0) :
    y ⊞₂ c • n ⊞₂ y' = y ⊞₂ y' ⊞₂ c • n := by
  rw [convex_measure_eq_lem_5090 _ y', convex_measure_eq_lem_5090 y y', ConvexMeasureNs1122.convex_measure_eq_lem_18 (convex_measure_eq_zero_lem_706 hn c) (hy'.abs_eq_lem_10 c) (hy.abs_eq_lem_10 c)]

theorem card_eq_of_zmod_lem_10 {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0) (N : Finset (OnePoint (ZMod p)))
    {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, MatrixLinearProductsNs B γ (y v)) (s) :
    zmodDef_6 p N (fun v => ω • matrix_linear_prop_of_mvpoly_poly_lem_16 B γ v ⊞₂ y v) s =
      ((N.card * ω - zmodZmodDef_264 N ω) / 2) • V B γ ⊞₂ zmodZmodDef_264 N ω • matrix_linear_prop_of_mvpoly_poly_lem_16 B γ (val_exists_lem N ω s) ⊞₂ zmodDef_6 p N y s := by
  have o := matrix_linear_ne_zero_lem_712 B hγ
  have h_eq_hyp_4270 := fun v => (matrix_linear_prop_lem_1964 B hγ hγ v).1
  have matrix_linear_eventually_of_submodule_lem_4 := fun v core_arithmetic_eq_lem_15176 => (hy v core_arithmetic_eq_lem_15176).matrix_linear_prop_lem_1964 hγ
  have split : ∀ (c : ℝ≥0) v, c • matrix_linear_prop_of_mvpoly_poly_lem_16 B γ v = c • convex_measure_eq_lem_6218 B γ v ⊞₂ (c / 2) • V B γ := fun c v => by
    rw [← (matrix_linear_eq_lem_5148 B hγ v).1, convex_measure_eq_lem_5054, ← mul_smul, mul_one_div]
  have IsConvexMeasureExistsPred58 : ∀ v ∈ N, ω • matrix_linear_prop_of_mvpoly_poly_lem_16 B γ v ⊞₂ y v = ω • convex_measure_eq_lem_6218 B γ v ⊞₂ y v ⊞₂ (ω / 2) • V B γ := fun v core_arithmetic_eq_lem_15176 => by
    rw [split, matrix_linear_eq_lem_1116 o ((h_eq_hyp_4270 v).smul ω) (matrix_linear_eventually_of_submodule_lem_4 v core_arithmetic_eq_lem_15176)]
  have S : zmodDef_6 p N (fun v => ω • convex_measure_eq_lem_6218 B γ v ⊞₂ y v) s = zmodZmodDef_264 N ω • convex_measure_eq_lem_6218 B γ (val_exists_lem N ω s) ⊞₂ zmodDef_6 p N y s := by
    have := convex_measure_eq_of_zmod_lem_234 p (convex_measure_eq_lem_1214 B) (matrix_linear_eq_lem_12798 hγ hI) N (fun v => y (Function.invFun (linear_recurrence_le_lem p) v))
      (fun v core_arithmetic_eq_lem_15176 => by simpa using (hy v core_arithmetic_eq_lem_15176).zmod_eq_lem_1176 hγ) (fun _ => ω) (fun _ => ω) (fun _ _ => rfl) s
    simpa only [zmod_mem_lem_34, zmodDef_6] using this
  have weights : zmodZmodDef_264 N ω / 2 + (N.card * ω - zmodZmodDef_264 N ω) / 2 = N.card * (ω / 2) := by
    rw [← add_div, add_tsub_cancel_of_le (by simpa using sum_le_lem_710 N fun _ => ω), mul_div_assoc]
  rw [convex_measure_eq_lem_7684 N s IsConvexMeasureExistsPred58, card_eq_lem_136 N s o fun v core_arithmetic_eq_lem_15176 => ConvexMeasureNs1122.box o ((h_eq_hyp_4270 v).smul ω) (matrix_linear_eventually_of_submodule_lem_4 v core_arithmetic_eq_lem_15176), S,
    ← matrix_linear_eq_lem_1116 o ((h_eq_hyp_4270 _).smul _) (convex_measure_prop_lem_1720 N s o matrix_linear_eventually_of_submodule_lem_4), split, convex_measure_eq_lem_5090 (_ • V B γ), convex_measure_eq_zero_lem_602, weights]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs
