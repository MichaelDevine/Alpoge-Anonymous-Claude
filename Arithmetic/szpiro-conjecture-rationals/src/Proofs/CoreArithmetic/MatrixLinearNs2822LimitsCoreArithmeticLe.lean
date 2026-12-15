module

public import Proofs.MatrixLinear.MatrixLinearNs2822SumMem192
public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmeticNs3798
public import Proofs.CoreArithmetic.MatrixLinearNs344ZmodEq362
import Proofs.ArtinGalois.ConvexMeasureNs534ArtinGaloisNe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1130
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart23

@[expose] public section

open Filter Topology
open scoped BigOperators NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearNs2822
open ConvexMeasureNs2026 ConvexMeasureNs826 CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs344

section Limits
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem core_arithmetic_le_of_tendsto_lem {A : M.Sub Unit} {x : ℕ → M.F} {x₀ : M.F} (hx : Tendsto x atTop (𝓝 x₀)) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) {a : ℝ} (h : ∀ᶠ n in atTop, ConvexMeasureNs2062.rel A ((x n).step a) ≤ ε n) : A ≤ x₀.step a := by
  rw [x₀.left a]
  refine le_iInf₂ fun c hc => ConvexMeasureNs2062.convex_measure_le_lem_1886 ?_
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, c = a - r := ⟨a - c, sub_pos.2 hc, by ring⟩
  have lim : Tendsto (fun n => ε n + dist (x n) x₀ ^ 2 / r ^ 2) atTop (𝓝 0) := by
    simpa using hε.add (((hx.dist (tendsto_const_nhds (x := x₀))).pow 2).div_const (r ^ 2))
  refine ge_of_tendsto lim (h.mono fun n hn => (ConvexMeasureNs2062.convex_measure_le_lem_2974 _ _ _).trans (add_le_add hn ?_))
  exact (le_div_iff₀' (by positivity)).2 (FilteredRingGrading.convex_measure_le_lem_842 (x n) x₀ a hr)

theorem tendsto_eq_lem_240 {z : M.F} (hz : ∀ a, z.step a = z.step (⌈a⌉ : ℤ)) :
    Tendsto (fun R : ℕ => dist (convex_measure_eq_lem_3002 R z) z) atTop (𝓝 0) := by
  refine (FilteredRingGrading.tendsto_abs_integral_eq_lem_2 z).congr fun R => ?_
  rw [dist_comm]
  congr 1
  refine FilteredRingGrading.ext (funext fun a => ?_)
  rw [(convex_measure_eq_lem_1544 R z).1 a, convex_measure_eq_lem_3178, FilteredRingGrading.convex_measure_le_lem_2954, ← hz]
  simp only [Int.ceil_le, NNReal.coe_natCast, Int.cast_neg, Int.cast_natCast]

theorem tendsto_eq_lem_492 (G : CoreArithmeticNs506 M) :
    Tendsto (fun R : ℕ => ConvexMeasureNs826.artinGaloisDef_56 (1 - G.card_abs_prod_le_lem (Set.Icc (-R : ℤ) R))) atTop (𝓝 0) := by
  have lim : Tendsto (fun R : ℕ => Finset.Icc (-R : ℤ) R) atTop atTop :=
    tendsto_atTop_finset_of_monotone (fun R R' h => Finset.Icc_subset_Icc (by omega) (by omega))
      fun i => ⟨i.natAbs, Finset.mem_Icc.2 (by omega)⟩
  refine (G.tendsto_sum_mem_lem_16.comp lim).congr fun R => ?_
  refine congrArg (fun e => ConvexMeasureNs826.artinGaloisDef_56 (1 - e)) (G.convex_measure_eq_lem_644 fun i => ?_)
  rw [sum_mem_lem_1082, G.supp_mem_lem_88]
  simp only [Finset.mem_Icc, Set.mem_Icc]

theorem core_arithmetic_le_lem_6258 {u e : M.toCoreArithmeticNs170.matrixLinearDef_1282} {P B : M.Sub Unit} (h : ∀ v ∈ linearRecurrenceDef P, e.1 v = v → u.1 v ∈ linearRecurrenceDef B) :
    ConvexMeasureNs2062.rel (P.matrixLinearDef_58 u : M.Sub Unit) B ≤ ConvexMeasureNs826.artinGaloisDef_56 (1 - e) := by
  have le : (P ⊓ CoreArithmeticNs170.Sub.IsMatrixLinearIffPred130 (1 - e) ⊥).matrixLinearDef_58 u ≤ B ⊔ ⊥ := by
    rintro _ ⟨x, hx, rfl⟩
    have : (1 - e).1 (x ()) = 0 := congrFun (CoreArithmeticNs170.Sub.submodule_iff_lem_2.1 hx.2) ()
    exact matrix_linear_le_lem_818 le_sup_left (h _ hx.1 (sub_eq_zero.1 this).symm)
  have := card_le_lem_862 u inf_le_left le
  rw [convex_measure_eq_zero_lem_754, convex_measure_eq_lem_1664 (1 - e) P] at this
  linarith [core_arithmetic_le_lem_1328 (convex_measure_le_lem_1290 (1 - e) P), convex_measure_eq_lem_6448 (1 - e)]
end Limits

variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)}

@[simp] theorem core_arithmetic_eq_lem_8316 (a b c : M.F) : primeDef_210 a b c ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) = a := by simp [primeDef_210]
@[simp] theorem core_arithmetic_eq_lem_11588 (a b c : M.F) : primeDef_210 a b c ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) = b := by simp [primeDef_210]
@[simp] theorem core_arithmetic_eq_lem_1450 (a b c : M.F) : primeDef_210 a b c OnePoint.infty = c := by simp [primeDef_210]

theorem core_arithmetic_iff_lem_434 {v : OnePoint (AlgClosureLoc6 p)} :
    v ∈ primeDef_168 p ↔ v = (0 : AlgClosureLoc6 p) ∨ v = (1 : AlgClosureLoc6 p) ∨ v = OnePoint.infty := by simp [primeDef_168]

theorem sum_mem_lem_578 (f : OnePoint (AlgClosureLoc6 p) → ℝ) :
    ∑ v ∈ primeDef_168 p, f v = f (0 : AlgClosureLoc6 p) + f (1 : AlgClosureLoc6 p) + f OnePoint.infty := by
  classical
  rw [primeDef_168, Finset.sum_insert (by simp), Finset.sum_pair (by simp), add_assoc]

theorem core_arithmetic_eq_lem_2844 (T : MatrixLinearNs1560 M) (t : AlgClosureLoc6 p) :
    convexMeasureDef_844 p (primeDef_168 p) (primeDef_210 T.x₀ T.x₁ T.x') t = T.matrixLinearDef_14.matrixLinearDef_38.convex_measure_eq_lem_120 (t, 1) := by
  refine convex_measure_eq_lem_7620 p _ _ _ T.matrixLinearDef_14 ![(0 : AlgClosureLoc6 p), OnePoint.infty, (1 : AlgClosureLoc6 p)] (fun v => ?_) (fun v => ?_) fun v => ?_
  · simp [core_arithmetic_iff_lem_434]
    tauto
  · fin_cases v <;> simp [Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, MatrixLinearNs1560.matrixLinearDef_14, MatrixLinearNs1560.convexMeasureDef_14, IsConvexMeasureExistsPred2]
  · fin_cases v <;> simp [MatrixLinearNs1560.matrixLinearDef_14]

theorem core_arithmetic_le_lem_5078 (a b c a' b' c' : M.F) (s : OnePoint (AlgClosureLoc6 p)) :
    dist (convexMeasureDef_844 p (primeDef_168 p) (primeDef_210 a b c) s) (convexMeasureDef_844 p (primeDef_168 p) (primeDef_210 a' b' c') s) ≤
      dist a a' + dist b b' + dist c c' := by
  simpa [sum_mem_lem_578] using sum_eq_zero_lem_60 p (primeDef_168 p) (primeDef_210 a b c) (primeDef_210 a' b' c') s

theorem core_arithmetic_le_lem_2666 {a b c a' b' c' : M.F} {α β γ : ℝ} (ha : ∀ r, a.step r ≤ a'.step (r - α))
    (hb : ∀ r, b.step r ≤ b'.step (r - β)) (hc : ∀ r, c.step r ≤ c'.step (r - γ)) (s : OnePoint (AlgClosureLoc6 p)) (r : ℝ) :
    (convexMeasureDef_844 p (primeDef_168 p) (primeDef_210 a b c) s).step r ≤ (convexMeasureDef_844 p (primeDef_168 p) (primeDef_210 a' b' c') s).step (r - (α + β + γ)) := by
  classical
  let k : OnePoint (AlgClosureLoc6 p) → ℝ := fun v => if v = (0 : AlgClosureLoc6 p) then α else if v = (1 : AlgClosureLoc6 p) then β else γ
  have sum : ∑ v ∈ primeDef_168 p, k v = α + β + γ := by simp [sum_mem_lem_578, k]
  rw [← FilteredRingGrading.convex_measure_eq_zero_lem_412, ← sum, ← sum_mem_lem_660]
  refine convex_measure_le_lem_1128 p _ _ _ s (fun v core_arithmetic_eq_lem_15176 => ?_) r
  rcases core_arithmetic_iff_lem_434.1 core_arithmetic_eq_lem_15176 with rfl | rfl | rfl <;> simpa [k]

theorem core_arithmetic_eq_lem_9350 (a b c : M.F) (e : ℕ) (t : AlgClosureLoc6 p) :
    convexMeasureDef_844 p (primeDef_168 p) (primeDef_210 ((p : ℝ≥0) ^ e • a) ((p : ℝ≥0) ^ e • b) ((p : ℝ≥0) ^ e • c)) t =
      (p : ℝ≥0) ^ e • convexMeasureDef_844 p (primeDef_168 p) (primeDef_210 a b c) (t ^ p ^ e : AlgClosureLoc6 p) := by
  classical
  have nodes : ({((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} :
      Finset (OnePoint (ZMod p))).map (linear_recurrence_le_lem p) = primeDef_168 p := by
    rw [Finset.map_insert, Finset.map_insert, Finset.map_singleton, zmod_eq_lem_362, zmod_eq_lem_840, core_arithmetic_eq_lem_6088, primeDef_168]
  have h := convex_measure_eq_of_zmod_lem_584 p (primeDef_210 a b c) ((ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p).up e t)
    {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} e
  rw [matrix_linear_exists_of_poly_lem, ConvexMeasureNs412.abs_eq_lem_716, nodes, ConvexMeasureNs534.artin_galois_eq_lem_1696] at h
  rw [← h]
  refine convex_measure_eq_zero_lem_892 p _ _ _ _ fun v core_arithmetic_eq_lem_15176 => ?_
  rcases core_arithmetic_iff_lem_434.1 core_arithmetic_eq_lem_15176 with rfl | rfl | rfl <;> simp

variable (G : CoreArithmeticNs506 M) {b : M.F} (int : ∀ a, b.step a = b.step (⌈a⌉ : ℤ))
include int

theorem tendsto_eq_lem_174 (t : AlgClosureLoc6 p) :
    Tendsto (fun R => (convexMeasureDef_462 G b R).matrixLinearDef_14.matrixLinearDef_38.convex_measure_eq_lem_120 (t, 1)) atTop (𝓝 (convexMeasureDef_844 p (primeDef_168 p) (primeDef_210 (convex_measure_le_lem_54 G) b (matrixLinearDef_832 G)) t)) := by
  have lim := ((tendsto_eq_lem_240 (z := convex_measure_le_lem_54 G) fun a => by rw [matrix_linear_eq_lem_9934, matrix_linear_eq_lem_9934, Int.ceil_intCast]).add
    (tendsto_eq_lem_240 int)).add (tendsto_eq_lem_240 (z := matrixLinearDef_832 G) fun a => by rw [matrix_linear_eq_zero_lem_800, matrix_linear_eq_zero_lem_800, Int.ceil_intCast])
  rw [add_zero, add_zero] at lim
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun R => ?_) lim)
  rw [← core_arithmetic_eq_lem_2844]
  exact core_arithmetic_le_lem_5078 ..

theorem core_arithmetic_eq_lem_23274 (low : ∀ n, CoreArithmeticNs1918 (fun l : ℤ => b.step l) n (G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 (AlgClosureLoc6 p) (-1) (-1) n))) {t : AlgClosureLoc6 p}
    (h₀ : t ≠ 0) (h₁ : t ≠ 1) {u : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ} (hu : u.1 = G.polynomial_rings_eq_lem_74 fun H => t⁻¹ ^ H) :
    convexMeasureDef_844 p (primeDef_168 p) (primeDef_210 (convex_measure_le_lem_54 G) b (matrixLinearDef_832 G)) t = convexMeasureDef_570 u b := by
  have combinatorics_graph_le_of_fin_place_lem_2 : ∀ l : ℤ, (b.step l).matrixLinearDef_58 u.1 ≤ (convexMeasureDef_844 p (primeDef_168 p) (primeDef_210 (convex_measure_le_lem_54 G) b (matrixLinearDef_832 G)) t).step l := fun l => by
    refine core_arithmetic_le_of_tendsto_lem (tendsto_eq_lem_174 G int t) (tendsto_eq_lem_492 G) ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop l] with R hR
    exact core_arithmetic_le_lem_6258 fun v hb core_arithmetic_eq_lem_15176 => hu ▸ matrix_linear_mem_lem_368 G low core_arithmetic_eq_lem_15176 hR hb h₀ h₁
  refine (FilteredRingGrading.convex_measure_le_lem_550 (fun a => ?_) (le_of_eq ?_)).symm
  · rw [convex_measure_eq_lem_3418, int]
    exact (combinatorics_graph_le_of_fin_place_lem_2 _).trans (FilteredRingGrading.anti _ (Int.le_ceil a))
  · rw [sum_mem_lem_2038, sum_mem_lem_578, core_arithmetic_eq_lem_8316, core_arithmetic_eq_lem_11588, core_arithmetic_eq_lem_1450, add_right_comm, matrix_linear_eq_zero_lem_1574, zero_add]
    rw [convexMeasureDef_570, ConvexMeasureNs826.matrix_linear_prop_lem_2170, FilteredRingGrading.convex_measure_eq_lem_2214]

end PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearNs2822
