module
public import Proofs.ConvexMeasure.ConvexMeasureFrameNsIntegrableEqZero
public import Proofs.ConvexMeasure.MatrixLinearNs370ZmodMem34
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraph636

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs1284
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs

variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)}

theorem convex_measure_eq_zero_lem_656 {n n' z : M.F} (h : CoreArithmeticNs3666.ConvexMeasureNs1122 n n' z) (h₁ : 0 ≤ tensorLiouvilleDef_126 z n) (h₂ : 0 ≤ tensorLiouvilleDef_126 z n') :
    tensorLiouvilleDef_126 z n = 0 := by
  unfold CoreArithmeticNs3666.ConvexMeasureNs1122 at h; linarith

theorem convex_measure_prop_lem_1626 {n n' x y : M.F} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (hx : CoreArithmeticNs3666.ConvexMeasureNs1122 n n' x) (hy : CoreArithmeticNs3666.ConvexMeasureNs1122 n n' y) :
    CoreArithmeticNs3666.ConvexMeasureNs1122 n n' (x ⊞₂ y) := by
  unfold CoreArithmeticNs3666.ConvexMeasureNs1122 at *
  have h0 : n ⊞₂ n' = 0 := hn
  have h1 := convex_measure_le_lem_3684 (x ⊞₂ y) n n'
  rw [h0, convex_measure_eq_zero_lem_128] at h1
  have h2 := convex_measure_le_lem_3684 n x y
  have h3 := convex_measure_le_lem_3684 n' x y
  rw [convex_measure_eq_lem_500 n x, convex_measure_eq_lem_500 n y, convex_measure_eq_lem_500 n (x ⊞₂ y)] at h2
  rw [convex_measure_eq_lem_500 n' x, convex_measure_eq_lem_500 n' y, convex_measure_eq_lem_500 n' (x ⊞₂ y)] at h3
  linarith

theorem matrix_linear_prop_lem_2034 {n n' x : M.F} (hx : CoreArithmeticNs3666.ConvexMeasureNs1122 n n' x) (a : ℝ≥0) : CoreArithmeticNs3666.ConvexMeasureNs1122 n n' (a • x) := by
  unfold CoreArithmeticNs3666.ConvexMeasureNs1122 at *
  rw [convex_measure_eq_lem_1146, convex_measure_eq_lem_1146, ← mul_add, hx, mul_zero]


section Plane
variable (B : ConvexMeasureNs198 p M) {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) {y : M.F}
include hγ

theorem polynomial_rings_exists_lem_8 (s : OnePoint (ZMod p)) : ∃ t : OnePoint (ZMod p), t ≠ s := by
  by_cases hs : s = OnePoint.infty
  · exact ⟨((0 : ZMod p) : OnePoint (ZMod p)), by rw [hs]; exact OnePoint.coe_ne_infty 0⟩
  · exact ⟨OnePoint.infty, Ne.symm hs⟩

theorem zmod_eq_zero_lem_30 {s t : OnePoint (ZMod p)} (h : t ≠ s) : FilteredRingGrading.ConvexMeasureShiftNs (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ s) (hyp B γ t) :=
  B.matrix_linear_eq_lem_3368 hγ (matrix_linear_eq_of_zmod_lem_28 t) (lin_indep_zmod_ne_zero_lem h)

theorem MatrixLinearProductsNs.matrix_linear_eq_lem_3662 (hy : MatrixLinearProductsNs B γ y) (s : OnePoint (ZMod p)) : tensorLiouvilleDef_126 y (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ s) = 0 ∧ tensorLiouvilleDef_126 y (hyp B γ s) = 0 := by
  obtain ⟨t, ht⟩ := polynomial_rings_exists_lem_8 hγ s
  have h1 := MatrixLinearProductsNs.tac_step_8 hγ hy ht
  have h2 := MatrixLinearProductsNs.tac_step_8 hγ hy (Ne.symm ht)
  exact ⟨convex_measure_eq_zero_lem_656 h1 (hy s).1 (hy t).2,
    by have := convex_measure_eq_zero_lem_656 h2 (hy t).1 (hy s).2; unfold CoreArithmeticNs3666.ConvexMeasureNs1122 at h2; linarith⟩

theorem MatrixLinearProductsNs.convex_measure_eq_lem_4278 (hy : MatrixLinearProductsNs B γ y) : tensorLiouvilleDef_126 y (V B γ) = 0 ∧ tensorLiouvilleDef_126 y (V' B γ) = 0 := by
  have coeff_ne_zero_of_val_lem : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
  obtain ⟨hV, hV'⟩ := matrix_linear_eq_zero_lem_1516 B hγ coeff_ne_zero_of_val_lem
  have h1 := convex_measure_le_lem_3684 y (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ ((0 : ZMod p) : OnePoint (ZMod p))) (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ OnePoint.infty)
  have h2 := convex_measure_le_lem_3684 y (hyp B γ ((0 : ZMod p) : OnePoint (ZMod p))) (hyp B γ OnePoint.infty)
  rw [← hV] at h1; rw [← hV'] at h2
  have hp := MatrixLinearProductsNs.matrix_linear_prop_lem_1964 hγ hy
  unfold CoreArithmeticNs3666.ConvexMeasureNs1122 at hp
  have a0 := hy ((0 : ZMod p) : OnePoint (ZMod p)); have a1 := hy OnePoint.infty
  constructor <;> linarith [a0.1, a0.2, a1.1, a1.2]

variable {N : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F} (hz : ∀ v ∈ N, MatrixLinearProductsNs B γ (z v))
include hz

theorem convex_measure_eq_zero_of_zmod_lem_28 (s u : OnePoint (ZMod p)) : tensorLiouvilleDef_126 (zmodDef_6 p N z s) (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ u) = 0 ∧ tensorLiouvilleDef_126 (zmodDef_6 p N z s) (hyp B γ u) = 0 ∧
    tensorLiouvilleDef_126 (zmodDef_6 p N z s) (V B γ) = 0 ∧ tensorLiouvilleDef_126 (zmodDef_6 p N z s) (V' B γ) = 0 := by
  obtain ⟨t, ht⟩ := polynomial_rings_exists_lem_8 hγ u
  have hlh : matrix_linear_prop_of_mvpoly_poly_lem_16 B γ u ⊞₂ hyp B γ t = 0 := zmod_eq_zero_lem_30 B hγ ht
  have h_step_hyp_30462 : matrix_linear_prop_of_mvpoly_poly_lem_16 B γ t ⊞₂ hyp B γ u = 0 := zmod_eq_zero_lem_30 B hγ (Ne.symm ht)
  have h_exp_le_hyp_62 : V B γ ⊞₂ V' B γ = 0 := matrix_linear_ne_zero_lem_712 B hγ
  refine ⟨ConvexMeasureNs450.convex_measure_eq_zero_of_zmod_lem_44 hlh (fun v core_arithmetic_eq_lem_15176 => ⟨(MatrixLinearProductsNs.matrix_linear_eq_lem_3662 B hγ (hz v core_arithmetic_eq_lem_15176) u).1, (MatrixLinearProductsNs.matrix_linear_eq_lem_3662 B hγ (hz v core_arithmetic_eq_lem_15176) t).2⟩) s,
    ConvexMeasureNs450.convex_measure_eq_zero_of_zmod_lem_44 ((convex_measure_eq_lem_5090 _ _).trans h_step_hyp_30462) (fun v core_arithmetic_eq_lem_15176 => ⟨(MatrixLinearProductsNs.matrix_linear_eq_lem_3662 B hγ (hz v core_arithmetic_eq_lem_15176) u).2,
      (MatrixLinearProductsNs.matrix_linear_eq_lem_3662 B hγ (hz v core_arithmetic_eq_lem_15176) t).1⟩) s,
    ConvexMeasureNs450.convex_measure_eq_zero_of_zmod_lem_44 h_exp_le_hyp_62 (fun v core_arithmetic_eq_lem_15176 => MatrixLinearProductsNs.convex_measure_eq_lem_4278 B hγ (hz v core_arithmetic_eq_lem_15176)) s,
    ConvexMeasureNs450.convex_measure_eq_zero_of_zmod_lem_44 ((convex_measure_eq_lem_5090 _ _).trans h_exp_le_hyp_62) (fun v core_arithmetic_eq_lem_15176 => (MatrixLinearProductsNs.convex_measure_eq_lem_4278 B hγ (hz v core_arithmetic_eq_lem_15176)).symm) s⟩

end Plane


theorem sum_mem_of_zmod_lem {n n' : M.F} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') {N : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hk : ∀ v ∈ N, CoreArithmeticNs3666.ConvexMeasureNs1122 n n' (z v)) (c : OnePoint (ZMod p) → ℝ≥0) (s : OnePoint (ZMod p)) :
    zmodDef_6 p N (fun v => z v ⊞₂ c v • n) s = zmodDef_6 p N z s ⊞₂ (∑ v ∈ N, c v) • n := by
  unfold zmodDef_6
  have h := MatrixLinearNs1650.CoreArithmeticNs196.core_arithmetic_prop_of_zmod_lem_44 (p := p) (N := N.map (linear_recurrence_le_lem p)) (z := fun u => z (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) u)) hn
    (by intro u hu; obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ := Finset.mem_map.1 hu; simpa using hk v core_arithmetic_eq_lem_15176)
    (fun u => c (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) u)) (linear_recurrence_le_lem p s)
  rw [h, Finset.sum_map]
  simp

section ConvexMeasureNs1488
variable (B : ConvexMeasureNs198 p M) {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ)
include hγ

theorem convex_measure_eq_zero_lem_98 {z : M.F} {u t : OnePoint (ZMod p)} (ht : t ≠ u) (hl : tensorLiouvilleDef_126 z (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ u) = 0)
    (hh : tensorLiouvilleDef_126 z (hyp B γ u) = 0) (hl' : tensorLiouvilleDef_126 z (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ t) = 0) (hh' : tensorLiouvilleDef_126 z (hyp B γ t) = 0) : tensorLiouvilleDef_126 z (convex_measure_eq_lem_6218 B γ u) = 0 := by
  have e1 : 0 ≤ tensorLiouvilleDef_126 z (convex_measure_eq_lem_6218 B γ u) := by
    unfold convex_measure_eq_lem_6218; rw [convex_measure_eq_lem_5064]
    have := convex_measure_le_lem_3684 z (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ u) (hyp B γ u); exact mul_nonneg (by positivity) (by linarith)
  have e2 : 0 ≤ tensorLiouvilleDef_126 z (convex_measure_eq_lem_6218 B γ t) := by
    unfold convex_measure_eq_lem_6218; rw [convex_measure_eq_lem_5064]
    have := convex_measure_le_lem_3684 z (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ t) (hyp B γ t); exact mul_nonneg (by positivity) (by linarith)
  have h0 : convex_measure_eq_lem_6218 B γ u ⊞₂ convex_measure_eq_lem_6218 B γ t = 0 := matrix_linear_eq_lem_4380 B hγ (Ne.symm ht)
  have matrix_linear_eq_lem_9940 := convex_measure_le_lem_3684 z (convex_measure_eq_lem_6218 B γ u) (convex_measure_eq_lem_6218 B γ t)
  rw [h0, convex_measure_eq_zero_lem_128] at matrix_linear_eq_lem_9940
  linarith

theorem convex_measure_eq_zero_lem_288 (u : OnePoint (ZMod p)) : tensorLiouvilleDef_126 (convex_measure_eq_lem_6218 B γ u) (V B γ) = 0 ∧ tensorLiouvilleDef_126 (convex_measure_eq_lem_6218 B γ u) (V' B γ) = 0 := by
  obtain ⟨t, ht⟩ := polynomial_rings_exists_lem_8 hγ u
  obtain ⟨hV, hV'⟩ := matrix_linear_eq_zero_lem_1516 B hγ (Ne.symm ht)
  have coreArithmeticDef_1500 := (matrix_linear_prop_lem_1964 B hγ hγ u).1
  unfold CoreArithmeticNs3666.ConvexMeasureNs1122 at coreArithmeticDef_1500
  have h_eq_hyp_2858 := integral_eq_lem_74 B hγ hγ u u
  have h_eq_hyp_2004 := integral_eq_lem_88 B hγ hγ t u
  have h_step_hyp_50580 := integral_eq_lem_88 B hγ hγ u u
  have h_eq_hyp_6212 := integral_eq_lem_88 B hγ hγ u t
  have h_log_height_hyp_38 := integral_eq_lem_40 B hγ hγ u u
  have h_eq_hyp_2226 := integral_eq_lem_40 B hγ hγ u t
  have h_eq_hyp_4980 := integral_eq_lem_74 B hγ hγ u t
  simp only [if_true, ↓reduceIte, if_neg ht, if_neg (Ne.symm ht)] at h_eq_hyp_2858 h_eq_hyp_2004 h_step_hyp_50580 h_eq_hyp_6212 h_log_height_hyp_38 h_eq_hyp_2226 h_eq_hyp_4980
  have a1 : 0 ≤ tensorLiouvilleDef_126 (convex_measure_eq_lem_6218 B γ u) (V B γ) := by
    rw [convex_measure_eq_lem_500]; unfold convex_measure_eq_lem_6218; rw [convex_measure_eq_lem_5064]
    have mvpoly_poly_eq_lem_1986 := convex_measure_le_lem_3684 (V B γ) (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ u) (hyp B γ u)
    have polynomial_rings_eq_lem_4406 := convex_measure_le_lem_3684 (hyp B γ u) (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ u) (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ t)
    rw [← hV] at polynomial_rings_eq_lem_4406
    have polynomial_rings_eq_lem_3516 := convex_measure_le_lem_3684 (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ u) (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ u) (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ t)
    rw [← hV] at polynomial_rings_eq_lem_3516
    rw [convex_measure_eq_lem_500 (V B γ) (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ u), convex_measure_eq_lem_500 (V B γ) (hyp B γ u)] at mvpoly_poly_eq_lem_1986
    rw [convex_measure_eq_lem_500 (hyp B γ u) (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ u), convex_measure_eq_lem_500 (hyp B γ u) (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ t)] at polynomial_rings_eq_lem_4406
    have : 0 ≤ tensorLiouvilleDef_126 (V B γ) (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ u ⊞₂ hyp B γ u) := by linarith
    exact mul_nonneg (by positivity) this
  have a2 : 0 ≤ tensorLiouvilleDef_126 (convex_measure_eq_lem_6218 B γ u) (V' B γ) := by
    rw [convex_measure_eq_lem_500]; unfold convex_measure_eq_lem_6218; rw [convex_measure_eq_lem_5064]
    have mvpoly_poly_eq_lem_1986 := convex_measure_le_lem_3684 (V' B γ) (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ u) (hyp B γ u)
    have polynomial_rings_eq_lem_4406 := convex_measure_le_lem_3684 (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ u) (hyp B γ u) (hyp B γ t)
    rw [← hV'] at polynomial_rings_eq_lem_4406
    have polynomial_rings_eq_lem_3516 := convex_measure_le_lem_3684 (hyp B γ u) (hyp B γ u) (hyp B γ t)
    rw [← hV'] at polynomial_rings_eq_lem_3516
    rw [convex_measure_eq_lem_500 (V' B γ) (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ u), convex_measure_eq_lem_500 (V' B γ) (hyp B γ u)] at mvpoly_poly_eq_lem_1986
    have : 0 ≤ tensorLiouvilleDef_126 (V' B γ) (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ u ⊞₂ hyp B γ u) := by linarith
    exact mul_nonneg (by positivity) this
  constructor <;> linarith

end ConvexMeasureNs1488

end AnalyticZeroFree.Cone.ConvexMeasureNs1284
