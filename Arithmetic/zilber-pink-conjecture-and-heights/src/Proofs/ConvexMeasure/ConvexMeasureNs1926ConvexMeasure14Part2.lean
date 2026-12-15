module

public import Proofs.ConvexMeasure.MatrixLinearNs370ZmodZmod176Part2
import Proofs.ConvexMeasure.ConvexMeasureNs1926OrderConvexMeasureLePart2
import Proofs.ConvexMeasure.ConvexMeasureNs1926ZmodNe4Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1926
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 ConvexMeasureNs34
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {X P L : ConvexMeasureNs34 a}
private abbrev convexMeasureDef_14 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] :
    Finset (OnePoint K) :=
  Finset.univ.map (linear_recurrence_le_lem p)
private abbrev convexMeasureDef_462 (X : ConvexMeasureNs34 a) (v : OnePoint K) : M.F := X.convex_measure_eq_lem_6218 (Function.invFun (linear_recurrence_le_lem p) v)
section
omit [Infinite K] [CharP K p] [PerfectRing K p]
private theorem matrix_linear_mem_lem_1694 (s : OnePoint (ZMod p)) : linear_recurrence_le_lem p s ∈ convexMeasureDef_14 K p :=
  Finset.mem_map_of_mem _ (Finset.mem_univ s)
private theorem card_eq_lem_16 : ((convexMeasureDef_14 K p).card : ℝ) = p + 1 := by
  simp only [convexMeasureDef_14, card_sum_zmod_mem_lem, Nat.cast_add, Nat.cast_one]
private theorem convex_measure_mem_lem_352 (X : ConvexMeasureNs34 a) :
    ∀ v ∈ convexMeasureDef_14 K p, norm_integral_eq_of_measurable_lem (convexMeasureDef_462 X v) = norm_integral_eq_of_measurable_lem (X.convex_measure_eq_lem_6218 OnePoint.infty) :=
  Finset.forall_mem_map.2 fun s _ => by simp only [convexMeasureDef_462, zmod_mem_lem_34]; exact ConvexMeasureNs34.convex_measure_eq_lem_2204 X s _
private theorem convex_measure_mem_lem_436 (h : ConvexMeasureNs92 L X) :
    ∀ v ∈ convexMeasureDef_14 K p, tensorLiouvilleDef_126 (convexMeasureDef_462 L v) (convexMeasureDef_462 X v) = convex_measure_eq_lem_828 L X / 2 :=
  Finset.forall_mem_map.2 fun s _ => by simp only [convexMeasureDef_462, zmod_mem_lem_34]; exact h.convex_measure_eq_zero_lem_296 s
end
private theorem convex_measure_exists_lem_312 (X : ConvexMeasureNs34 a) : X.S = norm_integral_eq_of_measurable_lem (submoduleDef p (convexMeasureDef_14 K p) (convexMeasureDef_462 X)) := by
  rw [ConvexMeasureNs34.convex_measure_iff_lem_252, convex_measure_eq_of_zmod_lem_628]
private theorem convex_measure_ne_zero_lem_152 (h : L.ConvexMeasureNs1760) :
    ∃ w : CurveReduction p M, ConvexMeasureNs1108 (convexMeasureDef_14 K p) (convexMeasureDef_462 L) (norm_integral_eq_of_measurable_lem (L.convex_measure_eq_lem_6218 OnePoint.infty)) w := by
  refine ConvexMeasureNs1026.convex_measure_ne_zero_lem_152 ⟨Finset.forall_mem_map.2 fun s _ =>
    Finset.forall_mem_map.2 fun t _ hst => ?_, convex_measure_mem_lem_352 L⟩
    (by simp only [convexMeasureDef_14, card_sum_zmod_mem_lem]; exact Nat.succ_le_succ (Fact.out : p.Prime).two_le) ?_
  · simp only [convexMeasureDef_462, zmod_mem_lem_34]
    exact L.matrix_linear_eq_lem_6532 (ne_of_apply_ne _ hst)
  · rw [card_eq_lem_16, ← convex_measure_exists_lem_312, (zmod_iff_lem_60 L).1 h]
    linarith

variable [IsAlgClosed K] (hM : M.mass_2 = 1)
include hM
private theorem convex_measure_exists_lem_324 (h : ConvexMeasureNs2172 X P) : ∃ (d : ℝ) (φ : CurveReduction p M),
    ConvexMeasureOrderNs (convexMeasureDef_14 K p) (fun v => (2 / ((p : ℝ≥0) + 1)) • convexMeasureDef_462 P v) (convexMeasureDef_462 X) d φ := by
  have e : ((p : ℝ≥0) + 1) • (2 / ((p : ℝ≥0) + 1)) • P.convex_measure_eq_lem_6218 OnePoint.infty =
      (2 : ℝ≥0) • P.convex_measure_eq_lem_6218 OnePoint.infty := by
    rw [← mul_smul, mul_div_cancel₀ _ (by positivity)]
  refine ⟨_, tot_deg_ne_zero_of_mvpoly_poly_lem (Finset.card_pos.2 ⟨_, matrix_linear_mem_lem_1694 OnePoint.infty⟩) ?_
    (Finset.forall_mem_map.2 fun s _ => ?_)
    (d := dist ((2 / ((p : ℝ≥0) + 1)) • P.convex_measure_eq_lem_6218 OnePoint.infty) (X.convex_measure_eq_lem_6218 OnePoint.infty)) ?_⟩
  · simp only [convexMeasureDef_462, ← convex_measure_eq_lem_6080]
    exact (convex_measure_exists_lem_312 _).symm.trans (h.injDef_56.convex_measure_eq_zero_lem_560 hM)
  · simp only [convexMeasureDef_462, zmod_mem_lem_34, ← convex_measure_eq_lem_6080]
    exact ConvexMeasureNs34.convex_measure_eq_lem_4040 _ _ _ _
  · rw [← convex_measure_exists_lem_312, h.eq, abelian_heights_eq_lem_3072, ← e, CoreArithmeticNs3666.convex_measure_eq_zero_lem, card_eq_lem_16, dist_comm]
    push_cast
    ring
theorem convex_measure_le_of_zmod_lem_102 (h : ConvexMeasureNs2172 X P) {s t : OnePoint (ZMod p)} (hst : s ≠ t) (u) :
    -tensorLiouvilleDef_126 (X.convex_measure_eq_lem_6218 u) (P.convex_measure_eq_lem_6218 s ⊞₂ X.convex_measure_eq_lem_6218 t) ≤ (convex_measure_eq_lem_828 P X - convex_measure_eq_lem_828 X X) / 2 := by
  obtain ⟨d, φ, hφ⟩ := convex_measure_exists_lem_324 hM h
  obtain ⟨w, hw⟩ := convex_measure_ne_zero_lem_152 h.injDef_56
  have key := hφ.IsAbsPropPred hw (convex_measure_mem_lem_352 P)
    (fun v core_arithmetic_eq_lem_15176 => by rw [convex_measure_mem_lem_352 X v core_arithmetic_eq_lem_15176]) (convex_measure_mem_lem_436 h.compat.symm)
    (by rw [card_eq_lem_16]; push_cast; field_simp)
    (by rw [div_lt_one (by positivity)]
        exact_mod_cast (Fact.out : p.Prime).two_le.trans_lt (lt_add_one p))
    (matrix_linear_mem_lem_1694 s) (matrix_linear_mem_lem_1694 t) (matrix_linear_mem_lem_1694 u) ((linear_recurrence_le_lem p).injective.ne hst)
  simp only [convexMeasureDef_462, zmod_mem_lem_34] at key
  linarith [ConvexMeasureNs34.convex_measure_eq_lem_1862 X OnePoint.infty, convex_measure_eq_zero_lem_266 (X.f 0)]
theorem convex_measure_le_of_zmod_lem_170 (h : ConvexMeasureNs2172 X ((p : ℝ≥0) • L)) (hc : ConvexMeasureNs92 L X) {s t : OnePoint (ZMod p)}
    (hst : s ≠ t) (u) : -tensorLiouvilleDef_126 (L.convex_measure_eq_lem_6218 u) (X.convex_measure_eq_lem_6218 s ⊞₂ L.convex_measure_eq_lem_6218 t) ≤ (convex_measure_eq_lem_828 X L - convex_measure_eq_lem_828 L L) / 2 := by
  obtain ⟨d, φ, hφ⟩ := convex_measure_exists_lem_324 hM h
  obtain ⟨w, hw⟩ := convex_measure_ne_zero_lem_152 ((convex_measure_iff_lem_272 hM).1 h.injDef_56)
  simp only [convexMeasureDef_462, convex_measure_eq_lem_6080, ← mul_smul] at hφ
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have key := hφ.sum_le_lem_4 hw (convex_measure_mem_lem_352 L) (fun v core_arithmetic_eq_lem_15176 => by rw [convex_measure_mem_lem_352 X v core_arithmetic_eq_lem_15176]) (convex_measure_mem_lem_436 hc)
    (by rw [card_eq_lem_16]; push_cast; field_simp; ring)
    (by rw [← NNReal.coe_lt_coe]; push_cast; rw [div_mul_eq_mul_div, one_lt_div (by positivity)]
        linarith)
    (matrix_linear_mem_lem_1694 s) (matrix_linear_mem_lem_1694 t) (matrix_linear_mem_lem_1694 u) ((linear_recurrence_le_lem p).injective.ne hst)
  simp only [convexMeasureDef_462, zmod_mem_lem_34] at key
  linarith [ConvexMeasureNs34.convex_measure_eq_lem_1862 L OnePoint.infty, convex_measure_eq_zero_lem_266 (L.f 0), convex_measure_eq_lem_500 (X.f 0) (L.f 0)]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1926
