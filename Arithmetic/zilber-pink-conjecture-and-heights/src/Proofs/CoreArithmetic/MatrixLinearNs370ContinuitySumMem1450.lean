module
public import Proofs.PolynomialRings.MatrixLinearNs370CombinatoricsGraphNs4Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart60
public import Proofs.ConvexMeasure.MatrixLinearNs370CurveReductionPart2
public import Proofs.CombinatoricsGraph.MatrixLinearNs370SumMemZmodPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMapConvexMeasureEq
@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
namespace CoreArithmeticContinuityNs
open CoreArithmeticNs3666 ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
omit [Infinite K] in
private theorem sum_mem_lem_1450 (f : ℕ) : (ConvexMeasureNs412.convexMeasureDef_12 K p).Q f = (p : ℝ≥0) ^ f := Nat.cast_pow p f

theorem sum_mem_lem_1940 {N : Finset (OnePoint K)} {z : OnePoint K → M.F} {n n' : M.F} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n')
    (hk : ∀ v ∈ N, FilteredRingGrading.WittSubspacePointsNs4 n n' (z v)) (s : OnePoint K) : tensorLiouvilleDef_126 (convexMeasureDef_844 p N z s) n' = ∑ v ∈ N, tensorLiouvilleDef_126 (z v) n' := by
  have hh := (hn.polynomial_rings_iff_lem_330 _).1 (convex_measure_prop_lem_498 p N z s hn hk)
  have hsum : ∑ v ∈ N, tensorLiouvilleDef_126 (z v) n' = -∑ v ∈ N, tensorLiouvilleDef_126 (z v) n := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => by linarith [(hn.polynomial_rings_iff_lem_330 _).1 (hk v core_arithmetic_eq_lem_15176)]
  linarith [sum_le_lem_424 p N z s n, sum_le_lem_424 p N z s n']
theorem core_arithmetic_eq_lem_17908 {N : Finset (OnePoint K)} {z : OnePoint K → M.F} {n n' : M.F} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n')
    (hk : ∀ v ∈ N, FilteredRingGrading.WittSubspacePointsNs4 n n' (z v)) (a : ℝ≥0) (s s' : OnePoint K) :
    norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N z s ⊞₂ a • n') ^ 2 = norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N z s' ⊞₂ a • n') ^ 2 := by
  rw [convex_measure_le_lem_3988, convex_measure_le_lem_3988, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, sum_mem_lem_1940 hn hk,
    sum_mem_lem_1940 hn hk, convex_measure_le_lem_3820 p N z s s']

section Continuity
variable {T : Type} [TopologicalSpace T]
private theorem cont_prop_of_sum_lem {ι X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (N : Finset ι) {F : (ι → X) → Y} (h : ∀ z z', dist (F z) (F z') ≤ ∑ v ∈ N, dist (z v) (z' v)) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun z => h z z₀) ?_
  simpa using tendsto_finsetSum N fun v _ =>
    ((continuous_apply v).dist continuous_const).tendsto (f := fun z : ι → X => dist (z v) (z₀ v)) z₀
theorem cont_eq_lem_264 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] : Continuous fun x : X => norm_integral_eq_of_measurable_lem x ^ 2 :=
  (continuous_id.dist continuous_const).pow 2
theorem cont_sum_mem_lem_2 (N : Finset (OnePoint K)) : Continuous fun z : OnePoint K → M.F => submoduleDef p N z :=
  cont_prop_of_sum_lem N fun z z' => (convex_measure_eq_lem_3984 p N z).integral_le_lem (convex_measure_eq_lem_3984 p N z')
theorem convex_measure_eq_of_cont_lem_56 (s : OnePoint K) : Continuous fun ξ : CurveReduction p M => ξ.convex_measure_eq_lem_120 s :=
  (LipschitzWith.of_dist_le_mul fun ξ η => by
    simpa using ConvexMeasureNs1422.core_arithmetic_le_lem_2512 ξ η s : LipschitzWith 1 fun ξ : CurveReduction p M => ξ.convex_measure_eq_lem_120 s).continuous
theorem cont_eq_lem_230 (f : ℕ) (s : OnePoint K) (c : ConvexMeasureNs20 M) : Continuous fun ξ : CurveReduction p M => ξ.convexMeasureDef_436 f s c :=
  (LipschitzWith.of_dist_le_mul fun ξ η => by
    simpa using ConvexMeasureNs1422.convex_measure_le_lem_1392 ξ η f s c : LipschitzWith 1 fun ξ : CurveReduction p M => ξ.convexMeasureDef_436 f s c).continuous
theorem core_arithmetic_eq_of_cont_lem_12 (N : Finset (OnePoint K)) (s : OnePoint K) : Continuous fun z : OnePoint K → M.F => convexMeasureDef_844 p N z s :=
  cont_prop_of_sum_lem N fun z z' => sum_eq_zero_lem_60 p N z z' s
omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem cont_eq_of_zmod_lem [Algebra (ZMod p) K] {y : T → OnePoint (ZMod p) → M.F} (h : ∀ t, Continuous (y · t)) :
    Continuous fun x => zmodZmodDef_100 p (y x) := continuous_pi fun _ => h _
end Continuity

variable [Algebra (ZMod p) K]
def lhs (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) : ℝ :=
  ∑ j, norm_integral_eq_of_measurable_lem (submoduleDef p (zmodZmodDef_272 p K) (zmodZmodDef_222 z₀ z j)) ^ 2 + ∑ a, ∑ b, norm_integral_eq_of_measurable_lem (submoduleDef p (zmodZmodDef_272 p K) (zmodDef_70 z a b)) ^ 2 -
    p * (norm_integral_eq_of_measurable_lem z₀ ^ 2 + ∑ j, ∑ a, norm_integral_eq_of_measurable_lem (z j a) ^ 2)
def zmodZmodDef_122 (f : ℕ) (c : ConvexMeasureNs20 M) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) : M.F :=
  (submoduleDef p (zmodZmodDef_272 p K) (zmodZmodDef_222 (((ConvexMeasureNs412.convexMeasureDef_12 K p).Q f)⁻¹ • c.z) z j)).convexMeasureDef_436 f OnePoint.infty c
def rhs (f : ℕ) (c : ConvexMeasureNs20 M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) : ℝ :=
  norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p (zmodZmodDef_272 p K) (zmodZmodDef_100 p (zmodZmodDef_122 f c z)) s ⊞₂ (p : ℝ≥0) • ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q f)⁻¹ • c.z') ^ 2
theorem zmod_eq_of_cont_lem (z₀ : M.F) (j : OnePoint (ZMod p)) :
    Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => submoduleDef p (zmodZmodDef_272 p K) (zmodZmodDef_222 z₀ z j) := by
  refine (cont_sum_mem_lem_2 (p := p) _).comp (cont_eq_of_zmod_lem
    (y := fun (z : OnePoint (ZMod p) → ZMod p → M.F) t => t.elim z₀ (z j)) fun t => ?_)
  induction t using OnePoint.rec with
  | infty => exact continuous_const
  | coe a => exact (continuous_apply a).comp (continuous_apply j)
theorem zmod_eq_of_cont_lem_2 (a b : ZMod p) :
    Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => submoduleDef p (zmodZmodDef_272 p K) (zmodDef_70 z a b) := by
  refine (cont_sum_mem_lem_2 (p := p) _).comp (cont_eq_of_zmod_lem
    (y := fun (z : OnePoint (ZMod p) → ZMod p → M.F) t => t.elim (z OnePoint.infty b) fun s : ZMod p => z s (a + s * b)) fun t => ?_)
  induction t using OnePoint.rec with
  | infty => exact (continuous_apply b).comp (continuous_apply _)
  | coe s => exact (continuous_apply (a + s * b)).comp (continuous_apply (s : OnePoint (ZMod p)))
theorem cont_eq_lem_126 (z₀ : M.F) : Continuous (lhs (p := p) z₀) :=
  ((continuous_finsetSum _ fun j _ => cont_eq_lem_264.comp (zmod_eq_of_cont_lem z₀ j)).add
    (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      cont_eq_lem_264.comp (zmod_eq_of_cont_lem_2 a b))).sub
    (continuous_const.mul (continuous_const.add (continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun a _ => cont_eq_lem_264.comp ((continuous_apply a).comp (continuous_apply j)))))
theorem cont_eq_lem_64 (f : ℕ) (c : ConvexMeasureNs20 M) (s : OnePoint K) : Continuous (rhs (p := p) f c · s) := by
  have hj (j : OnePoint (ZMod p)) : Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => zmodZmodDef_122 (K := K) f c z j :=
    (cont_eq_lem_230 f OnePoint.infty c).comp (zmod_eq_of_cont_lem _ j)
  have hg : Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => convexMeasureDef_844 p (zmodZmodDef_272 p K) (zmodZmodDef_100 p (zmodZmodDef_122 f c z)) s :=
    (core_arithmetic_eq_of_cont_lem_12 _ s).comp (cont_eq_of_zmod_lem (y := zmodZmodDef_122 f c) hj)
  have := (cont_eq_lem_264 (X := CoreArithmeticNs2402 M)).comp ((convex_measure_le_of_cont_lem_2 (X := CoreArithmeticNs2402 M)).comp
    (hg.prodMk (continuous_const (y := (p : ℝ≥0) • ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q f)⁻¹ • c.z'))))
  exact this
theorem core_arithmetic_eq_of_zmod_lem_228 (f : ℕ) (c : ConvexMeasureNs20 M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s s' : OnePoint K) :
    rhs f c z s = rhs f c z s' := core_arithmetic_eq_lem_17908 (c.matrix_linear_eq_lem_3368.smul _) (fun _ _ => c.matrix_linear_eq_lem_3368.convex_measure_eq_lem_2440 (ConvexMeasureNs1422.convex_measure_eq_zero_lem_156 _ _ _ _) _) _ s s'

section ConvexMeasureNs1194
variable {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, ConvexMeasureNs836 (y t) R) (e : ℕ)
include hy
theorem core_arithmetic_eq_lem_15010 (s : OnePoint K) : convexMeasureDef_844 p (zmodZmodDef_272 p K) (zmodZmodDef_100 p fun t => ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q e)⁻¹ • y t) s =
    ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q e)⁻¹ • cardDef_78 (zmodZmodDef_272 p K) (zmodZmodDef_100 p y) R (matrix_linear_exists_of_poly_lem p e s) := by
  have hQ : (ConvexMeasureNs412.convexMeasureDef_12 K p).Q e ≠ 0 := (ConvexMeasureNs412.core_arithmetic_le_lem_6550 _ e).ne'
  have h1 : convexMeasureDef_844 p (zmodZmodDef_272 p K) (fun v => (p : ℝ≥0) ^ e • zmodZmodDef_100 p (fun t => ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q e)⁻¹ • y t) v)
      (matrix_linear_exists_of_poly_lem p e s) = (p : ℝ≥0) ^ e • convexMeasureDef_844 p (zmodZmodDef_272 p K) (zmodZmodDef_100 p fun t => ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q e)⁻¹ • y t) s :=
    convex_measure_eq_of_zmod_lem_584 p _ s Finset.univ e
  have h2 : (fun v => (p : ℝ≥0) ^ e • zmodZmodDef_100 p (fun t => ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q e)⁻¹ • y t) v) = zmodZmodDef_100 p y := by
    funext v; simp only [zmodZmodDef_100, smul_smul, ← sum_mem_lem_1450 (K := K) e, mul_inv_cancel₀ hQ, one_smul]
  rw [h2, convex_measure_iff_lem_100 p (zmodZmodDef_272 p K) (zmodZmodDef_100 p y) _ fun v _ => hy _] at h1
  rw [h1, ← sum_mem_lem_1450 (K := K) e, smul_smul, inv_mul_cancel₀ hQ, one_smul]
theorem core_arithmetic_eq_lem_15792 : submoduleDef p (zmodZmodDef_272 p K) (zmodZmodDef_100 p fun t => ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q e)⁻¹ • y t) =
    ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q e)⁻¹ • (cardDef_34 (zmodZmodDef_272 p K) (zmodZmodDef_100 p y) R).matrixLinearDef_38.convexMeasureDef_74 (ConvexMeasureNs412.convexMeasureDef_12 K p) e := by
  refine ConvexMeasureNs1422.convex_measure_eq_lem_374 _ _ fun s => ?_
  rw [convex_measure_eq_lem_6696, ConvexMeasureNs1422.convex_measure_le_lem_1786, CoreArithmeticNs2430.convex_measure_eq_lem_1782, core_arithmetic_eq_lem_15010 hy e s]
  rfl
theorem core_arithmetic_eq_lem_15220 : norm_integral_eq_of_measurable_lem (submoduleDef p (zmodZmodDef_272 p K) (zmodZmodDef_100 p fun t => ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q e)⁻¹ • y t)) =
    ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q e)⁻¹ * norm_integral_eq_of_measurable_lem (cardDef_78 (zmodZmodDef_272 p K) (zmodZmodDef_100 p y) R OnePoint.infty) := by
  rw [convex_measure_ne_lem_92 p _ _ OnePoint.infty, core_arithmetic_eq_lem_15010 hy e, convex_measure_eq_lem_6884]
  rfl
end ConvexMeasureNs1194
omit [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem zmod_eq_lem_736 (Λ : ConvexMeasureNs412 K) (i : ℕ) (x : M.F) : Λ.Q (i + 1) • x = (Λ.q : ℝ≥0) • Λ.Q i • x := by
  simp [ConvexMeasureNs412.Q, smul_smul, pow_succ, mul_comm]
omit [Algebra (ZMod p) K] in
theorem core_arithmetic_eq_lem_644 {Λ : ConvexMeasureNs412 K} (ξ : ConvexMeasureNs1422 Λ M) (f : ℕ) (s : OnePoint K) (c : ConvexMeasureNs20 M) (i : ℕ) (c' : ConvexMeasureNs20 M)
    (hz : c'.z = Λ.Q i • c.z) (hz' : c'.z' = Λ.Q i • c.z') : ξ.convexMeasureDef_436 (f + i) s c' = ξ.convexMeasureDef_436 f s c := by
  induction i generalizing c' with
  | zero =>
    exact ξ.convex_measure_eq_lem_4138 f s c c' 0 (by simp [hz, ConvexMeasureNs412.Q, FilteredRingGrading.convex_measure_eq_lem_2798]) (by simp [hz', ConvexMeasureNs412.Q, FilteredRingGrading.convex_measure_eq_lem_2798])
  | succ i ih =>
    rw [← add_assoc, ξ.convex_measure_eq_lem_4138 (f + i + 1) s ((c.smul (Λ.q ^ i)).smul Λ.q) c' 0
      (by rw [hz, zmod_eq_lem_736, Int.cast_zero, FilteredRingGrading.convex_measure_eq_lem_2798]; rfl)
      (by rw [hz', zmod_eq_lem_736, Int.cast_zero, neg_zero, FilteredRingGrading.convex_measure_eq_lem_2798]; rfl),
      ξ.convex_measure_eq_lem_7470, ih _ rfl rfl]
omit [Infinite K] [Algebra (ZMod p) K] in
private theorem convex_measure_eq_lem_7272 (f i : ℕ) (x : M.F) :
    ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q f)⁻¹ • x = ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i))⁻¹ • (ConvexMeasureNs412.convexMeasureDef_12 K p).Q i • x := by
  have hi : (p : ℝ≥0) ^ i ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [smul_smul, sum_mem_lem_1450, sum_mem_lem_1450, sum_mem_lem_1450, pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ hi, mul_one]
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem core_arithmetic_eq_of_zmod_lem_90 (t : ℝ≥0) (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) :
    zmodZmodDef_222 (t • z₀) (fun j a => t • z j a) j = zmodZmodDef_100 p fun u => t • u.elim z₀ (z j) := by
  unfold zmodZmodDef_222; congr 1 with u; induction u using OnePoint.rec <;> rfl
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem core_arithmetic_eq_of_zmod_lem_138 (t : ℝ≥0) (z : OnePoint (ZMod p) → ZMod p → M.F) (a b : ZMod p) :
    zmodDef_70 (fun j a => t • z j a) a b = zmodZmodDef_100 p fun u => t • u.elim (z OnePoint.infty b) fun s => z s (a + s * b) := by
  unfold zmodDef_70; congr 1 with u; induction u using OnePoint.rec <;> rfl
omit [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem sum_eq_of_zmod_lem_18 (P : Plane p M) (j t : OnePoint (ZMod p)) : ConvexMeasureNs836 (t.elim P.c.z (P.z j)) P.c.R := by
  cases t using OnePoint.rec <;> first | exact P.c.int | exact P.int j _
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem core_arithmetic_eq_of_zmod_lem_34 (P : Plane p M) (a b : ZMod p) (t : OnePoint (ZMod p)) :
    ConvexMeasureNs836 (t.elim (P.z OnePoint.infty b) fun s => P.z s (a + s * b)) P.c.R := by
  cases t using OnePoint.rec <;> exact P.int _ _
omit [Infinite K] in
private theorem core_arithmetic_eq_lem_22098 {f i : ℕ} {c : ConvexMeasureNs20 M} {P : Plane p M} (hz : P.c.z = (ConvexMeasureNs412.convexMeasureDef_12 K p).Q i • c.z) (j) :
    zmodZmodDef_222 (((ConvexMeasureNs412.convexMeasureDef_12 K p).Q f)⁻¹ • c.z) (fun j a => ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i))⁻¹ • P.z j a) j =
      zmodZmodDef_100 p fun u => ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i))⁻¹ • u.elim P.c.z (P.z j) := by
  rw [convex_measure_eq_lem_7272 f i c.z, ← hz, core_arithmetic_eq_of_zmod_lem_90]
section Plane
variable {f i : ℕ} {c : ConvexMeasureNs20 M} {P : Plane p M} (hz : P.c.z = (ConvexMeasureNs412.convexMeasureDef_12 K p).Q i • c.z)
  (hz' : P.c.z' = (ConvexMeasureNs412.convexMeasureDef_12 K p).Q i • c.z')
include hz in
theorem sum_eq_lem_1722 : lhs (((ConvexMeasureNs412.convexMeasureDef_12 K p).Q f)⁻¹ • c.z) (fun j a => ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i))⁻¹ • P.z j a) =
    (((ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i))⁻¹ : ℝ≥0) ^ 2 * (∑ j, norm_integral_eq_of_measurable_lem (P.zmodZmodDef_14 j) ^ 2 + ∑ a, ∑ b, norm_integral_eq_of_measurable_lem (P.zmodZmodDef_144 a b) ^ 2 -
      p * (norm_integral_eq_of_measurable_lem P.c.z ^ 2 + ∑ j, ∑ a, norm_integral_eq_of_measurable_lem (P.z j a) ^ 2)) := by
  have hs (j : OnePoint (ZMod p)) : norm_integral_eq_of_measurable_lem (submoduleDef p (zmodZmodDef_272 p K) (zmodZmodDef_222 (((ConvexMeasureNs412.convexMeasureDef_12 K p).Q f)⁻¹ • c.z)
      (fun j a => ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i))⁻¹ • P.z j a) j)) = ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i))⁻¹ * norm_integral_eq_of_measurable_lem (P.zmodZmodDef_14 j) := by
    rw [core_arithmetic_eq_lem_22098 hz j]; exact core_arithmetic_eq_lem_15220 (sum_eq_of_zmod_lem_18 P j) (f + i)
  have ho (a b : ZMod p) : norm_integral_eq_of_measurable_lem (submoduleDef p (zmodZmodDef_272 p K) (zmodDef_70 (fun j a => ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i))⁻¹ • P.z j a) a b)) =
      ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i))⁻¹ * norm_integral_eq_of_measurable_lem (P.zmodZmodDef_144 a b) := by
    rw [core_arithmetic_eq_of_zmod_lem_138]; exact core_arithmetic_eq_lem_15220 (core_arithmetic_eq_of_zmod_lem_34 P a b) (f + i)
  have h0 : norm_integral_eq_of_measurable_lem (((ConvexMeasureNs412.convexMeasureDef_12 K p).Q f)⁻¹ • c.z) = ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i))⁻¹ * norm_integral_eq_of_measurable_lem P.c.z := by
    rw [convex_measure_eq_lem_7272 f i c.z, ← hz, convex_measure_eq_lem_6884]
  unfold lhs
  simp only [hs, ho, h0, convex_measure_eq_lem_6884, mul_pow, ← Finset.mul_sum]
  push_cast
  ring
include hz hz' in
theorem core_arithmetic_eq_of_zmod_lem_150 (j : OnePoint (ZMod p)) : zmodZmodDef_122 f c (fun j a => ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i))⁻¹ • P.z j a) j =
    ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i))⁻¹ • P.H j := by
  unfold zmodZmodDef_122; rw [core_arithmetic_eq_lem_22098 hz j, core_arithmetic_eq_lem_15792 (sum_eq_of_zmod_lem_18 P j) (f + i),
    ← core_arithmetic_eq_lem_644 _ f OnePoint.infty c i P.c hz hz', ConvexMeasureNs1422.convex_measure_eq_lem_6036, CoreArithmeticNs2430.convex_measure_eq_lem_6366]; rfl
include hz hz' in
theorem core_arithmetic_eq_lem_4464 (hH : ∀ j, ConvexMeasureNs836 (P.H j) ((p + 1) * P.c.R)) :
    rhs f c (fun j a => ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i))⁻¹ • P.z j a) OnePoint.infty =
      (((ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i))⁻¹ : ℝ≥0) ^ 2 * norm_integral_eq_of_measurable_lem P.ConvexMeasureNs86 ^ 2 := by
  have hc : (p : ℝ≥0) • ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q f)⁻¹ • c.z' = ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i))⁻¹ • (p : ℝ≥0) • P.c.z' := by
    rw [convex_measure_eq_lem_7272 f i c.z', ← hz', smul_smul, smul_smul, mul_comm]
  unfold rhs; rw [funext (core_arithmetic_eq_of_zmod_lem_150 (f := f) hz hz'), core_arithmetic_eq_lem_15010 hH (f + i), hc, ← convex_measure_eq_lem_5054, convex_measure_eq_lem_6884, mul_pow]; rfl
end Plane

omit [Infinite K] [Algebra (ZMod p) K] in
theorem tendsto_eq_lem_240 (f A : ℕ) (x : M.F) : Tendsto (fun i => ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i))⁻¹ •
    convex_measure_eq_lem_3002 (p ^ (f + i) * (A + i)) ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i) • x)) atTop (𝓝 x) := by
  have hle (i : ℕ) : dist (((ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i))⁻¹ • convex_measure_eq_lem_3002 (p ^ (f + i) * (A + i)) ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i) • x)) x
      ≤ ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i))⁻¹ * √(mass_2 (AbelianHeightsNs22 M)) + dist (x.convex_measure_le_lem_8 ((A : ℝ≥0) + i)) x := by
    have hQ : (ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i) ≠ 0 := (ConvexMeasureNs412.core_arithmetic_le_lem_6550 _ _).ne'
    have hR : ((p ^ (f + i) * (A + i) : ℕ) : ℝ≥0) = (ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i) * ((A : ℝ≥0) + i) := by
      rw [sum_mem_lem_1450]
      push_cast
      ring
    rw [convex_measure_eq_lem_3002, hR, FilteredRingGrading.convex_measure_lt_lem_384 hQ]
    set q := (ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i)
    set w := x.convex_measure_le_lem_8 ((A : ℝ≥0) + i)
    have hr : dist (q⁻¹ • (q • w).convex_measure_prop_lem 1 0 one_pos) w ≤ q⁻¹ * √(mass_2 (AbelianHeightsNs22 M)) := calc
      _ = dist (q⁻¹ • (q • w).convex_measure_prop_lem 1 0 one_pos) (q⁻¹ • q • w) := by rw [smul_smul, inv_mul_cancel₀ hQ, one_smul]
      _ ≤ _ := by
        rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm]
        gcongr
        exact (FilteredRingGrading.convex_measure_le_lem_3330 one_pos _).trans (one_mul _).le
    exact (dist_triangle _ w x).trans (by linarith)
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h_step_hyp_45786 : Tendsto (fun i : ℕ => ((((ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i))⁻¹ : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simp only [sum_mem_lem_1450, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_natCast]
    exact tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop_atTop_of_one_lt hp).comp
      (tendsto_atTop_mono (fun i => Nat.le_add_left i f) tendsto_id))
  have hc : Tendsto (fun i : ℕ => dist (x.convex_measure_le_lem_8 ((A : ℝ≥0) + i)) x) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 ((FilteredRingGrading.tendsto_abs_integral_eq_lem x).comp
      (tendsto_atTop_mono (fun i => le_add_self) tendsto_natCast_atTop_atTop))
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) hle ?_
  simpa using (h_step_hyp_45786.mul_const √(mass_2 (AbelianHeightsNs22 M))).add hc
def approx (f : ℕ) (c : ConvexMeasureNs20 M) (z : OnePoint (ZMod p) → ZMod p → M.F) (i : ℕ) : Plane p M where
  c := ⟨(c.smul (p ^ i)).z, (c.smul (p ^ i)).z', p ^ (f + i) * (c.R + i), (c.smul (p ^ i)).matrix_linear_eq_lem_3368,
    (c.smul (p ^ i)).int.mono (Nat.mul_le_mul (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_add_left i f))
      (Nat.le_add_right c.R i))⟩
  z j a := convex_measure_eq_lem_3002 (p ^ (f + i) * (c.R + i)) ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i) • z j a)
  int _ _ := convex_measure_eq_lem_1544 _ _
theorem core_arithmetic_le_of_sum_zmod_lem (count : ∀ P : Plane p M, ∑ j, norm_integral_eq_of_measurable_lem (P.zmodZmodDef_14 j) ^ 2 + ∑ a, ∑ b, norm_integral_eq_of_measurable_lem (P.zmodZmodDef_144 a b) ^ 2 -
      p * (norm_integral_eq_of_measurable_lem P.c.z ^ 2 + ∑ j, ∑ a, norm_integral_eq_of_measurable_lem (P.z j a) ^ 2) ≤ norm_integral_eq_of_measurable_lem P.ConvexMeasureNs86 ^ 2)
    (hH : ∀ (P : Plane p M) j, ConvexMeasureNs836 (P.H j) ((p + 1) * P.c.R))
    (f : ℕ) (c : ConvexMeasureNs20 M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) :
    lhs (((ConvexMeasureNs412.convexMeasureDef_12 K p).Q f)⁻¹ • c.z) z ≤ rhs f c z s := by
  have hle (i : ℕ) : lhs (((ConvexMeasureNs412.convexMeasureDef_12 K p).Q f)⁻¹ • c.z) (fun j a => ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i))⁻¹ • (approx f c z i).z j a)
      ≤ rhs f c (fun j a => ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i))⁻¹ • (approx f c z i).z j a) OnePoint.infty := by
    rw [sum_eq_lem_1722 (P := approx f c z i) rfl, core_arithmetic_eq_lem_4464 rfl rfl (hH _)]; exact mul_le_mul_of_nonneg_left (count _) (by positivity)
  have hw : Tendsto (fun i j a => ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i))⁻¹ • (approx f c z i).z j a) atTop (𝓝 z) :=
    tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun a => tendsto_eq_lem_240 f c.R (z j a)
  rw [core_arithmetic_eq_of_zmod_lem_228 f c z s OnePoint.infty]; exact le_of_tendsto_of_tendsto' (((cont_eq_lem_126 _).tendsto z).comp hw)
    (((cont_eq_lem_64 f c OnePoint.infty).tendsto z).comp hw) hle
end CoreArithmeticContinuityNs
end PlacedTensorLiouville.MatrixLinearNs370
