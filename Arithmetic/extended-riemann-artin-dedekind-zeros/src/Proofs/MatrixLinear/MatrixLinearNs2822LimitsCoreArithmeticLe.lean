module

public import Proofs.MatrixLinear.MatrixLinearNs2822SumMem192Part2
public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmeticNs3798
public import Proofs.CoreArithmetic.MatrixLinearNs344ZmodEq362Part2
import Proofs.MatrixLinear.ConvexMeasureNs534ConvexMeasureNe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1130Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart54

@[expose] public section

open Filter Topology
open scoped BigOperators NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearNs2822
open ConvexMeasureNs2026 ConvexMeasureNs826 CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs344

section Limits
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem core_arithmetic_le_of_tendsto_lem {A : M.Sub Unit} {x : ℕ → M.F} {x₀ : M.F} (hx : Tendsto x atTop (𝓝 x₀))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) {a : ℝ}
    (h : ∀ᶠ n in atTop, ConvexMeasureNs2062.rel A ((x n).step a) ≤ ε n) : A ≤ x₀.step a := by
  rw [x₀.left a]
  refine le_iInf₂ fun c hc => ConvexMeasureNs2062.convex_measure_le_lem_1886 ?_
  have lim : Tendsto (fun n => ε n + dist (x n) x₀ ^ 2 / (a - c) ^ 2) atTop (𝓝 0) := by
    simpa using hε.add (((tendsto_iff_dist_tendsto_zero.1 hx).pow 2).div_const _)
  refine ge_of_tendsto lim (h.mono fun n hn => ?_)
  have hs := FilteredRingGrading.convex_measure_le_lem_842 (x n) x₀ a (sub_pos.2 hc)
  rw [sub_sub_cancel, ← le_div_iff₀' (pow_pos (sub_pos.2 hc) 2)] at hs
  linarith [ConvexMeasureNs2062.convex_measure_le_lem_2974 A ((x n).step a) (x₀.step c)]

theorem tendsto_eq_lem_240 {z : M.F} (hz : ∀ a, z.step a = z.step (⌈a⌉ : ℤ)) :
    Tendsto (fun R : ℕ => dist (convex_measure_eq_lem_3002 R z) z) atTop (𝓝 0) := by
  have e (R : ℕ) : convex_measure_eq_lem_3002 R z = z.convex_measure_le_lem_8 R := FilteredRingGrading.ext (funext fun a => by
    have k (m : ℤ) : ((⌈a⌉ : ℤ) : ℝ) ≤ m ↔ a ≤ m := by rw [Int.cast_le, Int.ceil_le]
    simp only [convex_measure_eq_lem_3002, FilteredRingGrading.convex_measure_eq_lem_5548, FilteredRingGrading.convex_measure_le_lem_2954, sub_zero, div_one, one_mul, zero_add,
      NNReal.coe_natCast, ← hz a, ← Int.cast_natCast (R := ℝ), ← Int.cast_neg, k])
  simpa only [e, dist_comm] using FilteredRingGrading.tendsto_abs_integral_eq_lem_2 z

theorem tendsto_eq_lem_492 (G : CoreArithmeticNs506 M) :
    Tendsto (fun R : ℕ => ConvexMeasureNs826.artinGaloisDef_56 (1 - G.card_abs_prod_le_lem (Set.Icc (-R : ℤ) R))) atTop (𝓝 0) := by
  have e (R : ℕ) : G.card_abs_prod_le_lem (Set.Icc (-R : ℤ) R) = ∑ i ∈ Finset.Icc (-R : ℤ) R, G.π i :=
    G.convex_measure_eq_lem_644 fun l => by simp only [G.supp_mem_lem_88, sum_mem_lem_1082, Finset.mem_Icc, Set.mem_Icc]
  simp only [e]
  exact G.tendsto_sum_mem_lem_16.comp (tendsto_atTop_finset_of_monotone
    (fun R S h => Finset.Icc_subset_Icc (by omega) (by omega)) fun i =>
      ⟨i.natAbs, by simp only [Finset.mem_Icc]; omega⟩)

theorem core_arithmetic_le_lem_6258 {u e : M.toCoreArithmeticNs170.matrixLinearDef_1282} {P B : M.Sub Unit}
    (h : ∀ v ∈ linearRecurrenceDef P, e.1 v = v → u.1 v ∈ linearRecurrenceDef B) :
    ConvexMeasureNs2062.rel (P.matrixLinearDef_58 u : M.Sub Unit) B ≤ ConvexMeasureNs826.artinGaloisDef_56 (1 - e) := by
  have h₁ := card_le_lem_862 u (inf_le_left (b := CoreArithmeticNs170.Sub.IsMatrixLinearIffPred130 (1 - e) ⊥)) (P' := B) (B := ⊥) <| by
    rintro _ ⟨x, ⟨hxP, hx⟩, rfl⟩
    have h0 := congrFun ((Submodule.mem_bot K).1 hx) ()
    simp [sub_eq_zero] at h0
    exact le_sup_left (a := B) (matrix_linear_iff_lem_936.2 (h _ (matrix_linear_iff_lem_936.1 hxP) h0.symm))
  have h₃ : matrixLinearDef_900 (P.matrixLinearDef_58 (1 - e) : M.Sub Unit) ≤ ConvexMeasureNs826.artinGaloisDef_56 (1 - e) :=
    core_arithmetic_le_lem_1328 (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 _ le_top)
  linarith [convex_measure_eq_lem_1664 (1 - e) P, convex_measure_eq_zero_lem_754 (M := M) (ι := Unit)]
end Limits

variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)}

@[simp] theorem core_arithmetic_eq_lem_8316 (a b c : M.F) : primeDef_210 a b c ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) = a := by
  simp [primeDef_210]
@[simp] theorem core_arithmetic_eq_lem_11588 (a b c : M.F) : primeDef_210 a b c ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) = b := by
  simp [primeDef_210]
@[simp] theorem core_arithmetic_eq_lem_1450 (a b c : M.F) : primeDef_210 a b c OnePoint.infty = c := by
  simp [primeDef_210]

theorem core_arithmetic_iff_lem_434 {v : OnePoint (AlgClosureLoc6 p)} :
    v ∈ primeDef_168 p ↔ v = (0 : AlgClosureLoc6 p) ∨ v = (1 : AlgClosureLoc6 p) ∨ v = OnePoint.infty := by
  simp [primeDef_168]

theorem sum_mem_lem_578 (f : OnePoint (AlgClosureLoc6 p) → ℝ) :
    ∑ v ∈ primeDef_168 p, f v = f (0 : AlgClosureLoc6 p) + f (1 : AlgClosureLoc6 p) + f OnePoint.infty := by
  simp [primeDef_168, add_assoc]

theorem core_arithmetic_eq_lem_2844 (T : MatrixLinearNs1560 M) (t : AlgClosureLoc6 p) :
    convexMeasureDef_844 p (primeDef_168 p) (primeDef_210 T.x₀ T.x₁ T.x') t = T.matrixLinearDef_14.matrixLinearDef_38.convex_measure_eq_lem_120 (t, 1) := by
  refine convex_measure_eq_lem_7620 p _ _ _ T.matrixLinearDef_14 ![(0 : AlgClosureLoc6 p), OnePoint.infty, (1 : AlgClosureLoc6 p)] (fun v => ?_)
    (fun v => ?_) fun v => ?_
  · simp [core_arithmetic_iff_lem_434, Fin.exists_fin_succ, eq_comm, or_assoc, or_comm, or_left_comm]
  · fin_cases v <;> simp [Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, MatrixLinearNs1560.matrixLinearDef_14, MatrixLinearNs1560.convexMeasureDef_14, IsConvexMeasureExistsPred2]
  · fin_cases v <;> simp [MatrixLinearNs1560.matrixLinearDef_14]

theorem core_arithmetic_le_lem_5078 (a b c a' b' c' : M.F) (s : OnePoint (AlgClosureLoc6 p)) :
    dist (convexMeasureDef_844 p (primeDef_168 p) (primeDef_210 a b c) s) (convexMeasureDef_844 p (primeDef_168 p) (primeDef_210 a' b' c') s) ≤
      dist a a' + dist b b' + dist c c' := by
  exact (sum_eq_zero_lem_60 p _ _ _ s).trans_eq (by simp [sum_mem_lem_578])

theorem core_arithmetic_le_lem_2666 {a b c a' b' c' : M.F} {α β γ : ℝ} (ha : ∀ r, a.step r ≤ a'.step (r - α))
    (hb : ∀ r, b.step r ≤ b'.step (r - β)) (hc : ∀ r, c.step r ≤ c'.step (r - γ))
    (s : OnePoint (AlgClosureLoc6 p)) (r : ℝ) :
    (convexMeasureDef_844 p (primeDef_168 p) (primeDef_210 a b c) s).step r ≤
      (convexMeasureDef_844 p (primeDef_168 p) (primeDef_210 a' b' c') s).step (r - (α + β + γ)) := by
  classical
  let w : OnePoint (AlgClosureLoc6 p) → ℝ := fun v =>
    if v = (0 : AlgClosureLoc6 p) then α else if v = (1 : AlgClosureLoc6 p) then β else γ
  rw [show α + β + γ = ∑ v ∈ primeDef_168 p, w v by simp [sum_mem_lem_578, w], ← FilteredRingGrading.convex_measure_eq_zero_lem_412,
    ← sum_mem_lem_660]
  refine convex_measure_le_lem_1128 _ _ _ _ _ (fun v core_arithmetic_eq_lem_15176 a => ?_) r
  rcases core_arithmetic_iff_lem_434.1 core_arithmetic_eq_lem_15176 with rfl | rfl | rfl <;> simp [w, ha, hb, hc]

theorem core_arithmetic_eq_lem_9350 (a b c : M.F) (e : ℕ) (t : AlgClosureLoc6 p) :
    convexMeasureDef_844 p (primeDef_168 p) (primeDef_210 ((p : ℝ≥0) ^ e • a) ((p : ℝ≥0) ^ e • b) ((p : ℝ≥0) ^ e • c)) t =
      (p : ℝ≥0) ^ e • convexMeasureDef_844 p (primeDef_168 p) (primeDef_210 a b c) (t ^ p ^ e : AlgClosureLoc6 p) := by
  classical
  refine (convex_measure_eq_zero_lem_892 _ _ _ (fun v => (p : ℝ≥0) ^ e • primeDef_210 a b c v) _ fun v _ => ?_).trans ?_
  · unfold primeDef_210; split_ifs <;> rfl
  rw [show primeDef_168 p = Finset.map (linear_recurrence_le_lem p) {↑(0 : ZMod p), ↑(1 : ZMod p), OnePoint.infty} by
    ext v; simp [core_arithmetic_iff_lem_434, linear_recurrence_le_lem], ← ConvexMeasureNs534.artin_galois_eq_lem_1696 p e t, ← convex_measure_eq_of_zmod_lem_584]
  exact congrArg (convexMeasureDef_844 p _ _) (ConvexMeasureNs412.abs_eq_lem_716 _ e _).symm

variable (G : CoreArithmeticNs506 M) {b : M.F} (int : ∀ a, b.step a = b.step (⌈a⌉ : ℤ))
include int

theorem tendsto_eq_lem_174 (t : AlgClosureLoc6 p) :
    Tendsto (fun R => (convexMeasureDef_462 G b R).matrixLinearDef_14.matrixLinearDef_38.convex_measure_eq_lem_120 (t, 1)) atTop
      (𝓝 (convexMeasureDef_844 p (primeDef_168 p) (primeDef_210 (convex_measure_le_lem_54 G) b (matrixLinearDef_832 G)) t)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) (.of_forall fun R => ?_) (by
    simpa using ((tendsto_eq_lem_240 (z := convex_measure_le_lem_54 G) fun a => by simp [matrix_linear_eq_lem_9934]).add
      (tendsto_eq_lem_240 int)).add
      (tendsto_eq_lem_240 (z := matrixLinearDef_832 G) fun a => by simp [matrix_linear_eq_zero_lem_800]))
  rw [← core_arithmetic_eq_lem_2844]
  exact core_arithmetic_le_lem_5078 ..

theorem core_arithmetic_eq_lem_23274
    (low : ∀ n, CoreArithmeticNs1918 (fun l : ℤ => b.step l) n (G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 (AlgClosureLoc6 p) (-1) (-1) n))) {t : AlgClosureLoc6 p}
    (h₀ : t ≠ 0) (h₁ : t ≠ 1) {u : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ} (hu : u.1 = G.polynomial_rings_eq_lem_74 fun H => t⁻¹ ^ H) :
    convexMeasureDef_844 p (primeDef_168 p) (primeDef_210 (convex_measure_le_lem_54 G) b (matrixLinearDef_832 G)) t = convexMeasureDef_570 u b := by
  refine (FilteredRingGrading.convex_measure_le_lem_550 (fun a => ?_) ?_).symm
  · rw [convex_measure_eq_lem_3418, int a]
    refine (core_arithmetic_le_of_tendsto_lem (tendsto_eq_lem_174 G int t) (tendsto_eq_lem_492 G) ?_).trans
      ((convexMeasureDef_844 ..).anti (Int.le_ceil a))
    filter_upwards [eventually_ge_atTop ⌈a⌉.toNat] with R hR
    refine core_arithmetic_le_lem_6258 fun v core_arithmetic_eq_lem_15176 hpr => ?_
    rw [hu]
    exact matrix_linear_mem_lem_368 G low hpr ((Int.self_le_toNat _).trans (by exact_mod_cast hR)) core_arithmetic_eq_lem_15176 h₀ h₁
  · simp only [sum_mem_lem_2038, sum_mem_lem_578, core_arithmetic_eq_lem_8316, core_arithmetic_eq_lem_11588, core_arithmetic_eq_lem_1450]
    unfold convexMeasureDef_570 ConvexMeasureNs826.matrix_linear_prop_lem_2170
    rw [FilteredRingGrading.convex_measure_eq_lem_2214]
    linarith [matrix_linear_eq_zero_lem_1574 G]

end PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearNs2822
