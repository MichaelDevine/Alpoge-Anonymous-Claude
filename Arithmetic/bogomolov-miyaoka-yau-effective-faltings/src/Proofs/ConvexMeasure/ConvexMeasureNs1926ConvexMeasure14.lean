module

public import Proofs.ConvexMeasure.MatrixLinearNs370ZmodZmod176
import Proofs.ConvexMeasure.ConvexMeasureNs1926OrderConvexMeasureLe
import Proofs.ConvexMeasure.ConvexMeasureNs1926ZmodNe4

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1926
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 ConvexMeasureNs34
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {X P L : ConvexMeasureNs34 a}

private abbrev convexMeasureDef_14 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] : Finset (OnePoint K) :=
  Finset.univ.map (linear_recurrence_le_lem p)
private abbrev convexMeasureDef_462 (X : ConvexMeasureNs34 a) (v : OnePoint K) : M.F := X.convex_measure_eq_lem_6218 (Function.invFun (linear_recurrence_le_lem p) v)
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem matrix_linear_mem_lem_1694 (s : OnePoint (ZMod p)) : linear_recurrence_le_lem p s ∈ convexMeasureDef_14 K p := Finset.mem_map_of_mem _ (Finset.mem_univ s)
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem card_eq_lem_16 : ((convexMeasureDef_14 K p).card : ℝ) = p + 1 := by rw [card_sum_zmod_mem_lem, Nat.cast_succ]
private theorem convex_measure_exists_lem_312 (X : ConvexMeasureNs34 a) : X.S = norm_integral_eq_of_measurable_lem (submoduleDef p (convexMeasureDef_14 K p) (convexMeasureDef_462 X)) := by rw [convex_measure_iff_lem_252, convex_measure_eq_of_zmod_lem_628]

private theorem convex_measure_ne_zero_lem_152 (h : L.ConvexMeasureNs1760) :
    ∃ w : CurveReduction p M, ConvexMeasureNs1108 (convexMeasureDef_14 K p) (convexMeasureDef_462 L) (norm_integral_eq_of_measurable_lem (L.convex_measure_eq_lem_6218 OnePoint.infty)) w := by
  have star : ConvexMeasureNs1026 (convexMeasureDef_14 K p) (convexMeasureDef_462 L) (norm_integral_eq_of_measurable_lem (L.convex_measure_eq_lem_6218 OnePoint.infty)) := by
    refine ⟨fun u hu v core_arithmetic_eq_lem_15176 ne => L.matrix_linear_eq_lem_6532 ?_, fun _ _ => L.convex_measure_eq_lem_2204 _ _⟩
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hu
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
    rw [zmod_mem_lem_34, zmod_mem_lem_34]
    exact fun e => ne (congrArg _ e)
  refine star.convex_measure_ne_zero_lem_152 ?_ ?_
  · have := (Fact.out : p.Prime).two_le
    rw [card_sum_zmod_mem_lem]
    omega
  · rw [← convex_measure_exists_lem_312, (zmod_iff_lem_60 L).1 h, card_eq_lem_16]
    exact le_of_eq (by ring)

variable [IsAlgClosed K] (hM : M.mass_2 = 1)
include hM
private theorem convex_measure_exists_lem_324 (h : ConvexMeasureNs2172 X P) : ∃ (d : ℝ) (φ : CurveReduction p M),
    ConvexMeasureOrderNs (convexMeasureDef_14 K p) (fun v => (2 / ((p : ℝ≥0) + 1)) • convexMeasureDef_462 P v) (convexMeasureDef_462 X) d φ := by
  have mvpoly_poly_eq_lem_416 := h.injDef_56.convex_measure_eq_zero_lem_560 hM
  rw [convex_measure_exists_lem_312] at mvpoly_poly_eq_lem_416
  simp only [← convex_measure_eq_lem_6080]
  refine ⟨_, tot_deg_ne_zero_of_mvpoly_poly_lem (by simp [card_zmod_eq_lem_24]) mvpoly_poly_eq_lem_416 (fun _ _ => convex_measure_eq_lem_4040 _ _ _ OnePoint.infty) ?_⟩
  have h₂ := CoreArithmeticNs3666.convex_measure_eq_zero_lem ((p : ℝ≥0) + 1) (X.convex_measure_eq_lem_6218 OnePoint.infty) ((2 / ((p : ℝ≥0) + 1)) • P.convex_measure_eq_lem_6218 OnePoint.infty)
  rw [← mul_smul, mul_div_cancel₀ _ (by positivity), NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] at h₂
  rw [← convex_measure_exists_lem_312, h.eq, abelian_heights_eq_lem_3072, h₂, card_eq_lem_16, convex_measure_eq_lem_6080, dist_comm]

theorem convex_measure_le_of_zmod_lem_102 (h : ConvexMeasureNs2172 X P) {s t : OnePoint (ZMod p)} (hst : s ≠ t) (u) :
    -tensorLiouvilleDef_126 (X.convex_measure_eq_lem_6218 u) (P.convex_measure_eq_lem_6218 s ⊞₂ X.convex_measure_eq_lem_6218 t) ≤ (convex_measure_eq_lem_828 P X - convex_measure_eq_lem_828 X X) / 2 := by
  obtain ⟨d, φ, hφ⟩ := convex_measure_exists_lem_324 hM h
  obtain ⟨w, hw⟩ := convex_measure_ne_zero_lem_152 h.injDef_56
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have key := hφ.IsAbsPropPred hw (fun _ _ => P.convex_measure_eq_lem_2204 _ _) (fun _ _ => X.convex_measure_eq_lem_1862 _)
    (fun _ _ => h.compat.symm.convex_measure_eq_zero_lem_296 _) (by rw [card_eq_lem_16]; push_cast; field_simp)
    ((div_lt_one (by positivity)).2 (by rw [← one_add_one_eq_two]; gcongr)) (matrix_linear_mem_lem_1694 s) (matrix_linear_mem_lem_1694 t) (matrix_linear_mem_lem_1694 u)
    ((linear_recurrence_le_lem p).injective.ne hst)
  simp only [convexMeasureDef_462, zmod_mem_lem_34] at key
  rw [convex_measure_eq_lem_828, convex_measure_eq_lem_828, convex_measure_eq_zero_lem_266]
  linarith

theorem convex_measure_le_of_zmod_lem_170 (h : ConvexMeasureNs2172 X ((p : ℝ≥0) • L)) (hc : ConvexMeasureNs92 L X) {s t : OnePoint (ZMod p)} (hst : s ≠ t) (u) :
    -tensorLiouvilleDef_126 (L.convex_measure_eq_lem_6218 u) (X.convex_measure_eq_lem_6218 s ⊞₂ L.convex_measure_eq_lem_6218 t) ≤ (convex_measure_eq_lem_828 X L - convex_measure_eq_lem_828 L L) / 2 := by
  obtain ⟨d, φ, hφ⟩ := convex_measure_exists_lem_324 hM h
  obtain ⟨w, hw⟩ := convex_measure_ne_zero_lem_152 ((convex_measure_iff_lem_272 hM).1 h.injDef_56)
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  simp only [convex_measure_eq_lem_6080, ← mul_smul] at hφ
  have key := hφ.sum_le_lem_4 hw (fun _ _ => L.convex_measure_eq_lem_2204 _ _) (fun _ _ => X.convex_measure_eq_lem_1862 _)
    (fun _ _ => hc.convex_measure_eq_zero_lem_296 _) (by rw [card_eq_lem_16]; push_cast; field_simp; ring)
    (by rw [← NNReal.coe_lt_coe]; push_cast; field_simp; linarith) (matrix_linear_mem_lem_1694 s) (matrix_linear_mem_lem_1694 t) (matrix_linear_mem_lem_1694 u)
    ((linear_recurrence_le_lem p).injective.ne hst)
  simp only [convexMeasureDef_462, zmod_mem_lem_34] at key
  rw [convex_measure_eq_lem_1862] at key
  rw [convex_measure_eq_lem_828, convex_measure_eq_lem_828, convex_measure_eq_zero_lem_266, convex_measure_eq_lem_500 (X.f 0)]
  linarith

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1926
