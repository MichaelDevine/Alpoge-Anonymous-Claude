module

public import Proofs.MatrixLinear.MatrixLinearNs370AlgClosureLoc6

public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticLePart2

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)}

section Curves

variable (N : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F} (s : OnePoint (ZMod p))

@[simp] theorem zmod_mem_lem_34 (v : OnePoint (ZMod p)) :
    Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) (linear_recurrence_le_lem p v) = v :=
  Function.leftInverse_invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p).injective v

theorem convex_measure_eq_lem_7684 (h : ∀ v ∈ N, z v = z' v) : zmodDef_6 p N z s = zmodDef_6 p N z' s := by
  unfold zmodDef_6
  refine convex_measure_eq_zero_lem_892 p _ _ _ _ fun v core_arithmetic_eq_lem_15176 => ?_
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
  simpa only [zmod_mem_lem_34] using h u hu

theorem sum_le_lem_1458 : dist (zmodDef_6 p N z s) (zmodDef_6 p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  unfold zmodDef_6; refine (sum_eq_zero_lem_60 p _ _ _ _).trans_eq ?_; simp only [Finset.sum_map, zmod_mem_lem_34]

theorem matrix_linear_eq_zero_lem_1662 : zmodDef_6 p N (fun _ => (0 : M.F)) s = 0 := by unfold zmodDef_6; exact sum_eq_zero_lem_204 p _ _

theorem matrix_linear_mem_lem_1990 (s') : norm_integral_eq_of_measurable_lem (zmodDef_6 p N z s) = norm_integral_eq_of_measurable_lem (zmodDef_6 p N z s') := by unfold zmodDef_6; exact convex_measure_le_lem_3820 p _ _ _ _

variable {n n' : M.F} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (hk : ∀ v ∈ N, ConvexMeasureNs1122 n n' (z v))

include hn hk

theorem convex_measure_prop_lem_1720 : ConvexMeasureNs1122 n n' (zmodDef_6 p N z s) := by
  refine (hn.polynomial_rings_iff_lem_330 _).1 (convex_measure_prop_lem_498 p _ _ _ hn fun v core_arithmetic_eq_lem_15176 => ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
  rw [zmod_mem_lem_34]; exact (hn.polynomial_rings_iff_lem_330 _).2 (hk u hu)

theorem card_eq_lem_136 (c : ℝ≥0) :
    zmodDef_6 p N (fun v => z v ⊞₂ c • n) s = zmodDef_6 p N z s ⊞₂ (N.card * c) • n := by
  unfold zmodDef_6
  rw [sum_mem_lem_820 p _ _ _ hn (fun v core_arithmetic_eq_lem_15176 => ?_) (fun _ => c), Finset.sum_const, Finset.card_map,
    nsmul_eq_mul]
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
  rw [zmod_mem_lem_34]; exact (hn.polynomial_rings_iff_lem_330 _).2 (hk u hu)

end Curves

section IsPrimeZmodLtPred8

variable {s t : OnePoint (ZMod p)}

theorem zmod_eq_zero_lem_24 (s : OnePoint (ZMod p)) : absZmodDef_42 s (absZmodDef_34 s) = 0 := by
  cases s <;> simp [absZmodDef_42, absZmodDef_34, matrix_linear_eq_lem_896]

theorem lin_indep_zmod_ne_zero_lem (h : s ≠ t) : absZmodDef_42 s (absZmodDef_34 t) ≠ 0 := by
  cases s <;> cases t <;> simp_all [absZmodDef_42, absZmodDef_34, matrix_linear_eq_lem_896, sub_eq_zero, eq_comm]

theorem lin_indep_zmod_eq_lem_14 (h : s ≠ t) : LinearIndependent (ZMod p) ![absZmodDef_34 s, absZmodDef_34 t] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ⟨?_, ?_⟩
  · simpa [zmod_eq_zero_lem_24, lin_indep_zmod_ne_zero_lem h.symm] using congrArg (absZmodDef_42 t) hab
  · simpa [zmod_eq_zero_lem_24, lin_indep_zmod_ne_zero_lem h] using congrArg (absZmodDef_42 s) hab

theorem lin_indep_zmod_eq_lem_12 (h : s ≠ t) : LinearIndependent (ZMod p) ![absZmodDef_42 s, absZmodDef_42 t] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ⟨?_, ?_⟩
  · simpa [zmod_eq_zero_lem_24, lin_indep_zmod_ne_zero_lem h] using LinearMap.congr_fun hab (absZmodDef_34 t)
  · simpa [zmod_eq_zero_lem_24, lin_indep_zmod_ne_zero_lem h.symm] using LinearMap.congr_fun hab (absZmodDef_34 s)

end IsPrimeZmodLtPred8

private theorem core_arithmetic_le_lem_4096 {n n' y : M.F} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (h1 : 0 ≤ tensorLiouvilleDef_126 y n)
    (h2 : 0 ≤ tensorLiouvilleDef_126 y n') : ConvexMeasureNs1122 n n' y := by
  have := hn.convex_measure_iff_lem_230 y; unfold ConvexMeasureNs1122; linarith

variable (B : ConvexMeasureNs198 p M)

abbrev matrix_linear_prop_of_mvpoly_poly_lem_16 (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := B.F γ (absZmodDef_34 s)

abbrev hyp (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := B.H γ (absZmodDef_42 s)

def V (γ : ℝ → ℝ≥0) : M.F := B.F γ (e p 0) ⊞₂ B.F γ (e p 1)

def V' (γ : ℝ → ℝ≥0) : M.F := B.H γ (IsZmodEventuallyPred p 0) ⊞₂ B.H γ (IsZmodEventuallyPred p 1)

def convex_measure_eq_lem_6218 (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := (1 / 2 : ℝ≥0) • (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ s ⊞₂ hyp B γ s)

abbrev matrixLinearDef_862 (x : B.M₀.F) : M.F := ConvexMeasureNs826.matrix_linear_prop_lem_2170 B.φ (B.matrixLinearDef_900 Unit) x

private theorem matrix_linear_eq_lem_986 (x y : B.M₀.F) : matrixLinearDef_862 B (x ⊞₂ y) = matrixLinearDef_862 B x ⊞₂ matrixLinearDef_862 B y :=
  ConvexMeasureNs826.convex_measure_eq_lem_1150 _ _ x y

private theorem matrix_linear_eq_lem_12034 (t : ℝ≥0) (x : B.M₀.F) : matrixLinearDef_862 B (t • x) = t • matrixLinearDef_862 B x :=
  ConvexMeasureNs826.convex_measure_eq_zero_lem_1064 _ _ t x

include B in
theorem convex_measure_eq_lem_1214 : M.mass_2 = 1 := ConvexMeasureNs198.sum_mem_lem_2074 B

variable {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ') {s t : OnePoint (ZMod p)}

include hγ

theorem convex_measure_eq_lem_5782 (d) : B.F γ d = matrixLinearDef_862 B ((B.B.convex_measure_ne_zero_lem_166 ⟨γ, hγ⟩).F d) := by
  unfold ConvexMeasureNs198.F; exact dite_eq_left hγ

theorem convex_measure_eq_lem_4866 (φ) : B.H γ φ = matrixLinearDef_862 B ((B.B.convex_measure_ne_zero_lem_166 ⟨γ, hγ⟩).H φ) := by
  unfold ConvexMeasureNs198.H; exact dite_eq_left hγ

theorem matrix_linear_eq_of_zmod_lem_94 : V B γ = matrixLinearDef_862 B (B.B.convex_measure_ne_zero_lem_166 ⟨γ, hγ⟩).V := by
  rw [V, convex_measure_eq_lem_5782 B hγ, convex_measure_eq_lem_5782 B hγ, ← matrix_linear_eq_lem_986]; rfl

theorem matrix_linear_eq_lem_5120 : V' B γ = matrixLinearDef_862 B (B.B.convex_measure_ne_zero_lem_166 ⟨γ, hγ⟩).V' := by
  rw [V', convex_measure_eq_lem_4866 B hγ, convex_measure_eq_lem_4866 B hγ, ← matrix_linear_eq_lem_986]; rfl

theorem matrix_linear_eq_lem_2558 (s) : convex_measure_eq_lem_6218 B γ s = matrixLinearDef_862 B ((B.B.convex_measure_ne_zero_lem_166 ⟨γ, hγ⟩).convex_measure_eq_lem_6218 s) := by
  rw [convex_measure_eq_lem_6218, ConvexMeasureNs34.convex_measure_eq_lem_6218, matrix_linear_eq_lem_12034, matrix_linear_eq_lem_986, ← convex_measure_eq_lem_5782 B hγ, ← convex_measure_eq_lem_4866 B hγ]

theorem matrix_linear_ne_zero_lem_712 : FilteredRingGrading.ConvexMeasureShiftNs (V B γ) (V' B γ) := by
  rw [matrix_linear_eq_of_zmod_lem_94 B hγ, matrix_linear_eq_lem_5120 B hγ]; exact ConvexMeasureNs826.convex_measure_eq_lem_2072 _ _ (ConvexMeasureNs34.matrix_linear_ne_zero_lem_712 _)

theorem matrix_linear_eq_lem_4380 (h : s ≠ t) : FilteredRingGrading.ConvexMeasureShiftNs (convex_measure_eq_lem_6218 B γ s) (convex_measure_eq_lem_6218 B γ t) := by
  rw [matrix_linear_eq_lem_2558 B hγ, matrix_linear_eq_lem_2558 B hγ]; exact ConvexMeasureNs826.convex_measure_eq_lem_2072 _ _ (ConvexMeasureNs34.matrix_linear_eq_lem_6532 _ h)

theorem matrix_linear_eq_lem_5148 (s) : convex_measure_eq_lem_6218 B γ s ⊞₂ (1 / 2 : ℝ≥0) • V B γ = matrix_linear_prop_of_mvpoly_poly_lem_16 B γ s ∧
    convex_measure_eq_lem_6218 B γ s ⊞₂ (1 / 2 : ℝ≥0) • V' B γ = hyp B γ s := by
  rw [matrix_linear_eq_lem_2558 B hγ, matrix_linear_eq_of_zmod_lem_94 B hγ, matrix_linear_eq_lem_5120 B hγ, matrix_linear_prop_of_mvpoly_poly_lem_16, hyp, convex_measure_eq_lem_5782 B hγ, convex_measure_eq_lem_4866 B hγ, ← matrix_linear_eq_lem_12034, ← matrix_linear_eq_lem_986,
    ← matrix_linear_eq_lem_12034, ← matrix_linear_eq_lem_986, (ConvexMeasureNs34.matrix_linear_eq_lem_5148 _ s).1, (ConvexMeasureNs34.matrix_linear_eq_lem_5148 _ s).2]
  exact ⟨rfl, rfl⟩

include hγ' in
theorem matrix_linear_prop_lem_1964 (s) : ConvexMeasureNs1122 (V B γ) (V' B γ) (convex_measure_eq_lem_6218 B γ' s) ∧ ConvexMeasureNs1122 (V B γ) (V' B γ) (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ' s) ∧
    ConvexMeasureNs1122 (V B γ) (V' B γ) (hyp B γ' s) := by
  obtain ⟨h1, h2, h3⟩ := (B.B.convex_measure_eq_lem_100 ⟨γ', hγ'⟩ ⟨γ, hγ⟩).matrix_linear_prop_lem_852 s
  have k : ∀ {a}, FilteredRingGrading.WittSubspacePointsNs4 (B.B.convex_measure_ne_zero_lem_166 ⟨γ, hγ⟩).V (B.B.convex_measure_ne_zero_lem_166 ⟨γ, hγ⟩).V' a →
      ConvexMeasureNs1122 (V B γ) (V' B γ) (matrixLinearDef_862 B a) := fun h => ((matrix_linear_ne_zero_lem_712 B hγ).polynomial_rings_iff_lem_330 _).1 <| by
    rw [matrix_linear_eq_of_zmod_lem_94 B hγ, matrix_linear_eq_lem_5120 B hγ]; exact (convex_measure_prop_lem_716 B.φ (B.matrixLinearDef_900 Unit)).2 h
  rw [matrix_linear_eq_lem_2558 B hγ', matrix_linear_prop_of_mvpoly_poly_lem_16, hyp, convex_measure_eq_lem_5782 B hγ', convex_measure_eq_lem_4866 B hγ']
  exact ⟨k h1, k h2, k h3⟩

theorem matrix_linear_eq_zero_lem_1516 (h : s ≠ t) :
    V B γ = matrix_linear_prop_of_mvpoly_poly_lem_16 B γ s ⊞₂ matrix_linear_prop_of_mvpoly_poly_lem_16 B γ t ∧ V' B γ = hyp B γ s ⊞₂ hyp B γ t := by
  have pr := fun u => (matrix_linear_prop_lem_1964 B hγ hγ u).1
  have hz : convex_measure_eq_lem_6218 B γ s ⊞₂ convex_measure_eq_lem_6218 B γ t = 0 := matrix_linear_eq_lem_4380 B hγ h
  constructor
  · rw [← (matrix_linear_eq_lem_5148 B hγ s).1, ← (matrix_linear_eq_lem_5148 B hγ t).1, convex_measure_eq_lem_2372 (V B γ) _ _
      (ConvexMeasureNs1122.convex_measure_eq_lem_5946 (matrix_linear_ne_zero_lem_712 B hγ) (pr s) (pr t)), hz, convex_measure_eq_lem_2438, add_halves, one_smul]
  · rw [← (matrix_linear_eq_lem_5148 B hγ s).2, ← (matrix_linear_eq_lem_5148 B hγ t).2, convex_measure_eq_lem_2372 (V' B γ) _ _
      (ConvexMeasureNs1122.convex_measure_eq_lem_5946 ((convex_measure_eq_lem_5090 _ _).trans (matrix_linear_ne_zero_lem_712 B hγ)) (pr s).symm (pr t).symm), hz,
      convex_measure_eq_lem_2438, add_halves, one_smul]

section Products

open Classical

include hγ'

theorem integral_eq_lem_74 (s t) :
    tensorLiouvilleDef_126 (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ s) (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ' t) = if s = t then ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m else 0 := by
  split_ifs with hst
  · subst hst; exact ConvexMeasureNs198.lin_indep_integral_zmod_eq_zero_lem_2 B hγ hγ' (matrix_linear_ne_zero_of_zmod_lem_20 s)
  · exact ConvexMeasureNs198.integral_ne_zero_of_lin_indep_zmod_lem B hγ hγ' (lin_indep_zmod_eq_lem_14 hst)

theorem integral_eq_lem_88 (s t) :
    tensorLiouvilleDef_126 (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ s) (hyp B γ' t) = if s = t then 0 else -∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  split_ifs with hst
  · subst hst; exact ConvexMeasureNs198.integral_eq_zero_lem_22 B hγ hγ' (matrix_linear_eq_of_zmod_lem_28 s) (matrix_linear_ne_zero_of_zmod_lem_20 s) (zmod_eq_zero_lem_24 s)
  · exact ConvexMeasureNs198.integral_eq_lem_466 B hγ hγ' (matrix_linear_eq_of_zmod_lem_28 t) (lin_indep_zmod_ne_zero_lem (Ne.symm hst))

theorem integral_eq_lem_40 (s t) :
    tensorLiouvilleDef_126 (hyp B γ s) (hyp B γ' t) = if s = t then ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m else 0 := by
  split_ifs with hst
  · subst hst; exact ConvexMeasureNs198.lin_indep_integral_zmod_eq_zero_lem B hγ hγ' (matrix_linear_eq_of_zmod_lem_28 s)
  · exact ConvexMeasureNs198.convex_measure_eq_zero_of_lin_indep_zmod_lem B hγ hγ' (matrix_linear_eq_of_zmod_lem_28 s) (matrix_linear_eq_of_zmod_lem_28 t) (lin_indep_zmod_eq_lem_12 hst)

theorem matrix_linear_eq_zero_lem_750 (h0 : ∀ μ, γ μ * γ' μ = 0) (s t) : tensorLiouvilleDef_126 (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ s) (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ' t) = 0 ∧
    tensorLiouvilleDef_126 (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ s) (hyp B γ' t) = 0 ∧ tensorLiouvilleDef_126 (hyp B γ s) (hyp B γ' t) = 0 := by
  have hint : ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m = 0 := by simp [← NNReal.coe_mul, h0]
  rw [integral_eq_lem_74 B hγ hγ', integral_eq_lem_88 B hγ hγ', integral_eq_lem_40 B hγ hγ', hint, neg_zero]
  exact ⟨ite_self 0, ite_self 0, ite_self 0⟩

end Products

omit hγ in
def MatrixLinearProductsNs (γ : ℝ → ℝ≥0) (y : M.F) : Prop := ∀ s, 0 ≤ tensorLiouvilleDef_126 y (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ s) ∧ 0 ≤ tensorLiouvilleDef_126 y (hyp B γ s)

variable {B} {y y' : M.F}

theorem matrix_linear_eq_zero_lem_924 (h : B.ConvexMeasureNs1268 y) : MatrixLinearProductsNs B γ y := fun s =>
  ⟨le_of_eq ((ConvexMeasureNs198.ConvexMeasureNs1268.convex_measure_ne_zero_lem_166 h hγ).1 _ (matrix_linear_ne_zero_of_zmod_lem_20 s)).symm,
    le_of_eq ((ConvexMeasureNs198.ConvexMeasureNs1268.convex_measure_ne_zero_lem_166 h hγ).2.1 _ (matrix_linear_eq_of_zmod_lem_28 s)).symm⟩

include hγ' in
theorem matrix_linear_eq_lem_6376 (h0 : ∀ μ, γ μ * γ' μ = 0) (s) : MatrixLinearProductsNs B γ' (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ s) := fun t =>
  ⟨le_of_eq (matrix_linear_eq_zero_lem_750 B hγ hγ' h0 s t).1.symm,
    le_of_eq (matrix_linear_eq_zero_lem_750 B hγ hγ' h0 s t).2.1.symm⟩

omit hγ in
theorem MatrixLinearProductsNs.box (h : MatrixLinearProductsNs B γ y) (h' : MatrixLinearProductsNs B γ y') : MatrixLinearProductsNs B γ (y ⊞₂ y') := fun s => by
  rw [convex_measure_eq_lem_500, convex_measure_eq_lem_500 _ (hyp B γ s)]
  exact ⟨core_arithmetic_le_lem_5054 (by rw [convex_measure_eq_lem_500]; exact (h s).1) (by rw [convex_measure_eq_lem_500]; exact (h' s).1),
    core_arithmetic_le_lem_5054 (by rw [convex_measure_eq_lem_500]; exact (h s).2) (by rw [convex_measure_eq_lem_500]; exact (h' s).2)⟩

omit hγ in
private theorem matrix_linear_le_of_zmod_lem_10 (h : MatrixLinearProductsNs B γ y) (s : OnePoint (ZMod p)) : 0 ≤ tensorLiouvilleDef_126 y (convex_measure_eq_lem_6218 B γ s) := by
  rw [convex_measure_eq_lem_6218, convex_measure_eq_lem_5064]; exact mul_nonneg (by positivity) (core_arithmetic_le_lem_5054 (h s).1 (h s).2)

omit hγ in
private theorem zmod_eq_lem_590 :
    linear_recurrence_le_lem (K := AlgClosureLoc6 p) p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) := by
  simp [linear_recurrence_le_lem]

omit hγ in
private theorem zmod_eq_lem_232 :
    linear_recurrence_le_lem (K := AlgClosureLoc6 p) p ((1 : ZMod p) : OnePoint (ZMod p)) = ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) := by
  simp [linear_recurrence_le_lem]

omit hγ in
private theorem zmod_eq_lem_388 :
    linear_recurrence_le_lem (K := AlgClosureLoc6 p) p OnePoint.infty = (OnePoint.infty : OnePoint (AlgClosureLoc6 p)) := rfl

theorem MatrixLinearProductsNs.matrix_linear_prop_lem_1964 (h : MatrixLinearProductsNs B γ y) : ConvexMeasureNs1122 (V B γ) (V' B γ) y := by
  obtain ⟨hV, hV'⟩ := matrix_linear_eq_zero_lem_1516 B hγ (OnePoint.coe_ne_infty (0 : ZMod p))
  refine core_arithmetic_le_lem_4096 (matrix_linear_ne_zero_lem_712 B hγ) ?_ ?_
  · rw [hV]; exact core_arithmetic_le_lem_5054 (h _).1 (h _).1
  · rw [hV']; exact core_arithmetic_le_lem_5054 (h _).2 (h _).2

theorem MatrixLinearProductsNs.tac_step_8 (h : MatrixLinearProductsNs B γ y) (hst : t ≠ s) : ConvexMeasureNs1122 (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ s) (hyp B γ t) y :=
  core_arithmetic_le_lem_4096 (ConvexMeasureNs198.matrix_linear_eq_lem_3368 B hγ (matrix_linear_eq_of_zmod_lem_28 t) (lin_indep_zmod_ne_zero_lem hst)) (h s).1 (h t).2

theorem MatrixLinearProductsNs.matrix_linear_prop_lem_2008 (h : MatrixLinearProductsNs B γ y) (hst : s ≠ t) : FilteredRingGrading.WittSubspacePointsNs4 (convex_measure_eq_lem_6218 B γ s) (convex_measure_eq_lem_6218 B γ t) y :=
  (matrix_linear_eq_lem_4380 B hγ hst).convex_measure_iff_lem_44.2
    (core_arithmetic_le_lem_4096 (matrix_linear_eq_lem_4380 B hγ hst) (matrix_linear_le_of_zmod_lem_10 h s) (matrix_linear_le_of_zmod_lem_10 h t))

open Classical in
theorem matrix_linear_eq_lem_12798 {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) :
    ConvexMeasureNs512 p fun v => convex_measure_eq_lem_6218 B γ (Function.invFun (linear_recurrence_le_lem p) v) := by
  refine ⟨fun s s' h => by simpa only [zmod_mem_lem_34] using matrix_linear_eq_lem_4380 B hγ h, fun s => ?_⟩
  have hT : ({((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)), ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)), OnePoint.infty} :
      Finset (OnePoint (AlgClosureLoc6 p))) = Finset.map (linear_recurrence_le_lem p)
        {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)),
          OnePoint.infty} := by
    simp [linear_recurrence_le_lem]
  have h3 := ConvexMeasureNs34.ConvexMeasureNs1760.primeCardDef B.mass (B.B.prop_fld_442 I ⟨γ, hγ⟩ fun μ => congrFun hI μ) _
    (Finset.card_eq_three.2 ⟨_, _, _, by simp, OnePoint.coe_ne_infty 0, OnePoint.coe_ne_infty 1,
      rfl⟩) s
  rw [hT, zmod_mem_lem_34, matrix_linear_eq_lem_2558 B hγ, ← h3]
  simp only [matrix_linear_eq_lem_2558 B hγ]
  exact convex_measure_prop_lem_1358 p _ _ _ B.φ (B.matrixLinearDef_900 Unit)

theorem MatrixLinearProductsNs.zmod_eq_lem_1176 (h : MatrixLinearProductsNs B γ y) : IsConvexMeasureEqPred28 (fun v => convex_measure_eq_lem_6218 B γ (Function.invFun (linear_recurrence_le_lem p) v)) y := by
  have matrix_linear_le_lem_662 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ ((1 : ZMod p) : OnePoint (ZMod p)) :=
    fun e => zero_ne_one (OnePoint.coe_injective e)
  simp only [IsConvexMeasureEqPred28, ← zmod_eq_lem_590, ← zmod_eq_lem_232, ← zmod_eq_lem_388, zmod_mem_lem_34]
  exact ⟨h.matrix_linear_prop_lem_2008 hγ matrix_linear_le_lem_662, h.matrix_linear_prop_lem_2008 hγ (OnePoint.coe_ne_infty 0),
    h.matrix_linear_prop_lem_2008 hγ (OnePoint.coe_ne_infty 1)⟩

omit hγ in
theorem matrix_linear_eq_lem_1116 {n n' : M.F} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (hy : ConvexMeasureNs1122 n n' y) (hy' : ConvexMeasureNs1122 n n' y')
    (c : ℝ≥0) : y ⊞₂ c • n ⊞₂ y' = y ⊞₂ y' ⊞₂ c • n := by
  rw [convex_measure_eq_lem_5090 y y', ConvexMeasureNs1122.convex_measure_eq_lem_18 (convex_measure_eq_zero_lem_706 hn c) (hy'.abs_eq_lem_10 c) (hy.abs_eq_lem_10 c), convex_measure_eq_lem_5090 y']

theorem card_eq_of_zmod_lem_10 {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0)
    (N : Finset (OnePoint (ZMod p))) {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, MatrixLinearProductsNs B γ (y v))
    (s) : zmodDef_6 p N (fun v => ω • matrix_linear_prop_of_mvpoly_poly_lem_16 B γ v ⊞₂ y v) s =
      ((N.card * ω - zmodZmodDef_264 N ω) / 2) • V B γ ⊞₂ zmodZmodDef_264 N ω • matrix_linear_prop_of_mvpoly_poly_lem_16 B γ (val_exists_lem N ω s) ⊞₂ zmodDef_6 p N y s := by
  have matrix_linear_eq_lem_3368 := matrix_linear_ne_zero_lem_712 B hγ
  have contDef_4 := fun v => (matrix_linear_prop_lem_1964 B hγ hγ v).1
  have core_arithmetic_prop_lem_2390 : ∀ v ∈ N, ω • matrix_linear_prop_of_mvpoly_poly_lem_16 B γ v ⊞₂ y v = (ω • convex_measure_eq_lem_6218 B γ v ⊞₂ y v) ⊞₂ (ω * (1 / 2)) • V B γ :=
    fun v core_arithmetic_eq_lem_15176 => by
      rw [← (matrix_linear_eq_lem_5148 B hγ v).1, convex_measure_eq_lem_5054, smul_smul]
      exact matrix_linear_eq_lem_1116 matrix_linear_eq_lem_3368 ((contDef_4 v).smul ω) ((hy v core_arithmetic_eq_lem_15176).matrix_linear_prop_lem_1964 hγ) _
  have core_arithmetic_prop_lem_2588 : zmodDef_6 p N (fun v => ω • convex_measure_eq_lem_6218 B γ v ⊞₂ y v) s =
      zmodZmodDef_264 N ω • convex_measure_eq_lem_6218 B γ (val_exists_lem N ω s) ⊞₂ zmodDef_6 p N y s := by
    have := convex_measure_eq_of_zmod_lem_234 p (convex_measure_eq_lem_1214 B) (matrix_linear_eq_lem_12798 hγ hI) N
      (fun v => y (Function.invFun (linear_recurrence_le_lem p) v))
      (fun v core_arithmetic_eq_lem_15176 => by rw [zmod_mem_lem_34]; exact (hy v core_arithmetic_eq_lem_15176).zmod_eq_lem_1176 hγ) (fun _ => ω) (fun _ => ω)
      (fun _ _ => rfl) s
    rwa [zmod_mem_lem_34] at this
  have hd : zmodZmodDef_264 N ω ≤ N.card * ω := by
    simpa [Finset.sum_const, nsmul_eq_mul] using sum_le_lem_710 N (fun _ => ω)
  have hk : zmodZmodDef_264 N ω * (1 / 2) + (N.card * ω - zmodZmodDef_264 N ω) / 2 = N.card * (ω * (1 / 2)) := by
    apply NNReal.eq; push_cast [NNReal.coe_sub hd]; ring
  rw [convex_measure_eq_lem_7684 N s core_arithmetic_prop_lem_2390,
    card_eq_lem_136 N s matrix_linear_eq_lem_3368 (fun v core_arithmetic_eq_lem_15176 => ConvexMeasureNs1122.box matrix_linear_eq_lem_3368 ((contDef_4 v).smul ω) ((hy v core_arithmetic_eq_lem_15176).matrix_linear_prop_lem_1964 hγ)), core_arithmetic_prop_lem_2588,
    ← (matrix_linear_eq_lem_5148 B hγ _).1, convex_measure_eq_lem_5054, smul_smul, convex_measure_eq_lem_5090 _ (_ • convex_measure_eq_lem_6218 B γ _ ⊞₂ _),
    (((contDef_4 _).smul _).convex_measure_eq_lem_7110 matrix_linear_eq_lem_3368 _ _).1, hk,
    matrix_linear_eq_lem_1116 matrix_linear_eq_lem_3368 ((contDef_4 _).smul _) (convex_measure_prop_lem_1720 N s matrix_linear_eq_lem_3368 fun v core_arithmetic_eq_lem_15176 => (hy v core_arithmetic_eq_lem_15176).matrix_linear_prop_lem_1964 hγ)]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs
