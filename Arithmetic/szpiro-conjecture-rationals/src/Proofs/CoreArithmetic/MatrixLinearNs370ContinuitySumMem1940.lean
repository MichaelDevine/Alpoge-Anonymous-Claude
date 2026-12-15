module

public import Proofs.PolynomialRings.MatrixLinearNs370CombinatoricsGraphNs4
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart12
public import Proofs.ConvexMeasure.MatrixLinearNs370CurveReduction
public import Proofs.CombinatoricsGraph.MatrixLinearNs370SumMemZmod
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMapConvexMeasure1792

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
namespace CoreArithmeticContinuityNs
open CoreArithmeticNs3666 ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem sum_mem_lem_1940 {N : Finset (OnePoint K)} {z : OnePoint K → M.F} {n n' : M.F} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n')
    (hk : ∀ v ∈ N, FilteredRingGrading.WittSubspacePointsNs4 n n' (z v)) (s : OnePoint K) : tensorLiouvilleDef_126 (convexMeasureDef_844 p N z s) n' = ∑ v ∈ N, tensorLiouvilleDef_126 (z v) n' := by
  have sum : ∑ v ∈ N, tensorLiouvilleDef_126 (z v) n + ∑ v ∈ N, tensorLiouvilleDef_126 (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun v core_arithmetic_eq_lem_15176 => (hn.polynomial_rings_iff_lem_330 _).1 (hk v core_arithmetic_eq_lem_15176)
  linarith [sum_le_lem_424 p N z s n, sum_le_lem_424 p N z s n', hn.convex_measure_iff_lem_230 (convexMeasureDef_844 p N z s)]

theorem core_arithmetic_eq_lem_17908 {N : Finset (OnePoint K)} {z : OnePoint K → M.F} {n n' : M.F} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n')
    (hk : ∀ v ∈ N, FilteredRingGrading.WittSubspacePointsNs4 n n' (z v)) (a : ℝ≥0) (s s' : OnePoint K) :
    norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N z s ⊞₂ a • n') ^ 2 = norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N z s' ⊞₂ a • n') ^ 2 := by
  rw [convex_measure_le_lem_3988, convex_measure_le_lem_3988, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, sum_mem_lem_1940 hn hk, sum_mem_lem_1940 hn hk,
    convex_measure_le_lem_3820 p N z s s']

section Continuity
variable {T : Type} [TopologicalSpace T]

theorem cont_eq_lem_264 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] : Continuous fun x : X => norm_integral_eq_of_measurable_lem x ^ 2 :=
  (continuous_id.dist continuous_const).pow 2

theorem cont_sum_mem_lem_2 (N : Finset (OnePoint K)) : Continuous fun z : OnePoint K → M.F => submoduleDef p N z := by
  refine continuous_iff_continuousAt.2 fun z => tendsto_iff_dist_tendsto_zero.2 ?_
  have lim : Continuous fun z' : OnePoint K → M.F => ∑ v ∈ N, dist (z' v) (z v) := by fun_prop
  refine squeeze_zero (fun _ => dist_nonneg) (fun z' => (convex_measure_eq_lem_3984 p N z').integral_le_lem (convex_measure_eq_lem_3984 p N z)) ?_
  simpa using lim.tendsto z

theorem convex_measure_eq_of_cont_lem_56 (s : OnePoint K) : Continuous fun ξ : CurveReduction p M => ξ.convex_measure_eq_lem_120 s :=
  (LipschitzWith.mk_one fun ξ η => ConvexMeasureNs1422.core_arithmetic_le_lem_2512 ξ η s).continuous

theorem cont_eq_lem_230 (f : ℕ) (s : OnePoint K) (c : ConvexMeasureNs20 M) : Continuous fun ξ : CurveReduction p M => ξ.convexMeasureDef_436 f s c :=
  (LipschitzWith.mk_one fun ξ η => ConvexMeasureNs1422.convex_measure_le_lem_1392 ξ η f s c).continuous

theorem core_arithmetic_eq_of_cont_lem_12 (N : Finset (OnePoint K)) (s : OnePoint K) :
    Continuous fun z : OnePoint K → M.F => convexMeasureDef_844 p N z s := by
  simp only [← convex_measure_eq_lem_6696]
  exact (convex_measure_eq_of_cont_lem_56 s).comp (cont_sum_mem_lem_2 N)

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
    Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => submoduleDef p (zmodZmodDef_272 p K) (zmodZmodDef_222 z₀ z j) :=
  (cont_sum_mem_lem_2 _).comp (cont_eq_of_zmod_lem fun t => by cases t; exacts [continuous_const, continuous_apply_apply _ _])

theorem zmod_eq_of_cont_lem_2 (a b : ZMod p) :
    Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => submoduleDef p (zmodZmodDef_272 p K) (zmodDef_70 z a b) :=
  (cont_sum_mem_lem_2 _).comp (cont_eq_of_zmod_lem fun t => by cases t <;> exact continuous_apply_apply _ _)

theorem cont_eq_lem_126 (z₀ : M.F) : Continuous (lhs (p := p) z₀) :=
  ((continuous_finsetSum _ fun j _ => cont_eq_lem_264.comp (zmod_eq_of_cont_lem z₀ j)).add
    (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      cont_eq_lem_264.comp (zmod_eq_of_cont_lem_2 a b))).sub
    (continuous_const.mul (continuous_const.add (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun a _ =>
      cont_eq_lem_264.comp (continuous_apply_apply j a))))

theorem cont_eq_lem_64 (f : ℕ) (c : ConvexMeasureNs20 M) (s : OnePoint K) : Continuous (rhs (p := p) f c · s) := by
  have h : Continuous fun z => convexMeasureDef_844 p (zmodZmodDef_272 p K) (zmodZmodDef_100 p (zmodZmodDef_122 f c z)) s := (core_arithmetic_eq_of_cont_lem_12 _ s).comp
    (cont_eq_of_zmod_lem fun j => (cont_eq_lem_230 f _ c).comp (zmod_eq_of_cont_lem _ j))
  have box := convex_measure_le_of_cont_lem_2.comp
    (h.prodMk (continuous_const (y := (p : ℝ≥0) • ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q f)⁻¹ • c.z')))
  exact cont_eq_lem_264.comp box

theorem core_arithmetic_eq_of_zmod_lem_228 (f : ℕ) (c : ConvexMeasureNs20 M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s s' : OnePoint K) :
    rhs f c z s = rhs f c z s' := by
  simp only [rhs, smul_smul]
  exact core_arithmetic_eq_lem_17908 c.matrix_linear_eq_lem_3368 (fun v _ => ConvexMeasureNs1422.convex_measure_eq_zero_lem_156 _ f _ c) _ s s'

section ConvexMeasureNs1194
variable {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, ConvexMeasureNs836 (y t) R) (e : ℕ)
include hy

theorem core_arithmetic_eq_lem_15010 (s : OnePoint K) : convexMeasureDef_844 p (zmodZmodDef_272 p K) (zmodZmodDef_100 p fun t => ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q e)⁻¹ • y t) s =
    ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q e)⁻¹ • cardDef_78 (zmodZmodDef_272 p K) (zmodZmodDef_100 p y) R (matrix_linear_exists_of_poly_lem p e s) := by
  have hQ : (ConvexMeasureNs412.convexMeasureDef_12 K p).Q e = (p : ℝ≥0) ^ e := Nat.cast_pow p e
  have ne := ((ConvexMeasureNs412.convexMeasureDef_12 K p).core_arithmetic_le_lem_6550 e).ne'
  have fr := convex_measure_eq_of_zmod_lem_584 p (zmodZmodDef_100 p fun t => ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q e)⁻¹ • y t) s Finset.univ e
  simp only [← hQ, zmodZmodDef_100, smul_inv_smul₀ ne] at fr
  rw [← convex_measure_iff_lem_100 p _ (zmodZmodDef_100 p y) _ fun v _ => hy _, eq_inv_smul_iff₀ ne]
  exact fr.symm

theorem core_arithmetic_eq_lem_15792 : submoduleDef p (zmodZmodDef_272 p K) (zmodZmodDef_100 p fun t => ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q e)⁻¹ • y t) =
    ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q e)⁻¹ • (cardDef_34 (zmodZmodDef_272 p K) (zmodZmodDef_100 p y) R).matrixLinearDef_38.convexMeasureDef_74 (ConvexMeasureNs412.convexMeasureDef_12 K p) e :=
  ConvexMeasureNs1422.convex_measure_eq_lem_374 _ _ fun s => by rw [convex_measure_eq_lem_6696, core_arithmetic_eq_lem_15010 hy, ConvexMeasureNs1422.convex_measure_le_lem_1786]; rfl

theorem core_arithmetic_eq_lem_15220 : norm_integral_eq_of_measurable_lem (submoduleDef p (zmodZmodDef_272 p K) (zmodZmodDef_100 p fun t => ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q e)⁻¹ • y t)) =
    ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q e)⁻¹ * norm_integral_eq_of_measurable_lem (cardDef_78 (zmodZmodDef_272 p K) (zmodZmodDef_100 p y) R OnePoint.infty) := by
  rw [convex_measure_ne_lem_92 p _ _ OnePoint.infty, core_arithmetic_eq_lem_15010 hy, convex_measure_eq_lem_6884]
  rfl
end ConvexMeasureNs1194

omit [Algebra (ZMod p) K] in
theorem core_arithmetic_eq_lem_644 {Λ : ConvexMeasureNs412 K} (ξ : ConvexMeasureNs1422 Λ M) (f : ℕ) (s : OnePoint K) (c : ConvexMeasureNs20 M) (i : ℕ) (c' : ConvexMeasureNs20 M)
    (hz : c'.z = Λ.Q i • c.z) (hz' : c'.z' = Λ.Q i • c.z') : ξ.convexMeasureDef_436 (f + i) s c' = ξ.convexMeasureDef_436 f s c := by
  induction i generalizing c' with
  | zero => exact ξ.convex_measure_eq_lem_4138 f s c c' 0 (by simpa [ConvexMeasureNs412.Q] using hz) (by simpa [ConvexMeasureNs412.Q] using hz')
  | succ i ih =>
    have step : ∀ x : M.F, Λ.Q (i + 1) • x = (Λ.q : ℝ≥0) • ((Λ.q ^ i : ℕ) : ℝ≥0) • x := fun x => by
      rw [smul_smul, ConvexMeasureNs412.Q, pow_succ', Nat.cast_mul]
    rw [← ih (c.smul (Λ.q ^ i)) rfl rfl, ← ξ.convex_measure_eq_lem_7470 (f + i)]
    refine ξ.convex_measure_eq_lem_4138 _ s _ c' 0 ?_ ?_
    · simpa [ConvexMeasureNs20.smul, step] using hz
    · simpa [ConvexMeasureNs20.smul, step] using hz'

section Plane
variable {f i : ℕ} {c : ConvexMeasureNs20 M} {P : Plane p M} (hz : P.c.z = (ConvexMeasureNs412.convexMeasureDef_12 K p).Q i • c.z)
  (hz' : P.c.z' = (ConvexMeasureNs412.convexMeasureDef_12 K p).Q i • c.z')

omit [Infinite K] [Algebra (ZMod p) K] in
private theorem convex_measure_eq_lem_7272 (f i : ℕ) (x : M.F) :
    ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q f)⁻¹ • x = ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i))⁻¹ • (ConvexMeasureNs412.convexMeasureDef_12 K p).Q i • x := by
  rw [smul_smul, show (ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i) = (ConvexMeasureNs412.convexMeasureDef_12 K p).Q f * (ConvexMeasureNs412.convexMeasureDef_12 K p).Q i by
    simp [ConvexMeasureNs412.Q, pow_add], mul_inv, inv_mul_cancel_right₀ ((ConvexMeasureNs412.convexMeasureDef_12 K p).core_arithmetic_le_lem_6550 i).ne']

omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem core_arithmetic_eq_of_zmod_lem_90 (t : ℝ≥0) (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) :
    zmodZmodDef_222 (t • z₀) (fun j a => t • z j a) j = zmodZmodDef_100 p fun u => t • u.elim z₀ (z j) :=
  congrArg (zmodZmodDef_100 p) (funext fun u => by cases u <;> rfl)

omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem core_arithmetic_eq_of_zmod_lem_138 (t : ℝ≥0) (z : OnePoint (ZMod p) → ZMod p → M.F) (a b : ZMod p) :
    zmodDef_70 (fun j a => t • z j a) a b = zmodZmodDef_100 p fun u => t • u.elim (z OnePoint.infty b) fun s => z s (a + s * b) :=
  congrArg (zmodZmodDef_100 p) (funext fun u => by cases u <;> rfl)

omit [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem sum_eq_of_zmod_lem_18 (P : Plane p M) (j t : OnePoint (ZMod p)) : ConvexMeasureNs836 (t.elim P.c.z (P.z j)) P.c.R := by
  cases t
  exacts [P.c.int, P.int j _]

include hz in
theorem sum_eq_lem_1722 : lhs (((ConvexMeasureNs412.convexMeasureDef_12 K p).Q f)⁻¹ • c.z) (fun j a => ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i))⁻¹ • P.z j a) =
    (((ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i))⁻¹ : ℝ≥0) ^ 2 * (∑ j, norm_integral_eq_of_measurable_lem (P.zmodZmodDef_14 j) ^ 2 + ∑ a, ∑ b, norm_integral_eq_of_measurable_lem (P.zmodZmodDef_144 a b) ^ 2 -
      p * (norm_integral_eq_of_measurable_lem P.c.z ^ 2 + ∑ j, ∑ a, norm_integral_eq_of_measurable_lem (P.z j a) ^ 2)) := by
  have star := fun j => (congrArg (norm_integral_eq_of_measurable_lem <| submoduleDef p (zmodZmodDef_272 p K) ·) (core_arithmetic_eq_of_zmod_lem_90 _ P.c.z P.z j)).trans
    (core_arithmetic_eq_lem_15220 (sum_eq_of_zmod_lem_18 P j) (f + i))
  have off := fun a b => (congrArg (norm_integral_eq_of_measurable_lem <| submoduleDef p (zmodZmodDef_272 p K) ·) (core_arithmetic_eq_of_zmod_lem_138 _ P.z a b)).trans
    (core_arithmetic_eq_lem_15220 (R := P.c.R) (fun t => by cases t <;> exact P.int _ _) (f + i))
  rw [convex_measure_eq_lem_7272 f i, ← hz, lhs]
  simp only [star, off, convex_measure_eq_lem_6884, mul_pow, ← Finset.mul_sum, Plane.zmodZmodDef_14, Plane.zmodZmodDef_144]
  simp only [zmodZmodDef_222, zmodDef_70, NNReal.coe_inv]
  ring

include hz hz' in
theorem core_arithmetic_eq_of_zmod_lem_150 (j : OnePoint (ZMod p)) : zmodZmodDef_122 f c (fun j a => ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i))⁻¹ • P.z j a) j =
    ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i))⁻¹ • P.H j := by
  rw [zmodZmodDef_122, convex_measure_eq_lem_7272 f i, ← hz, core_arithmetic_eq_of_zmod_lem_90, core_arithmetic_eq_lem_15792 (sum_eq_of_zmod_lem_18 P j), ConvexMeasureNs1422.convex_measure_eq_lem_6036,
    ← core_arithmetic_eq_lem_644 _ f _ c i P.c hz hz', CoreArithmeticNs2430.convex_measure_eq_lem_6366]
  rfl

include hz hz' in
theorem core_arithmetic_eq_lem_4464 (hH : ∀ j, ConvexMeasureNs836 (P.H j) ((p + 1) * P.c.R)) :
    rhs f c (fun j a => ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i))⁻¹ • P.z j a) OnePoint.infty =
      (((ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i))⁻¹ : ℝ≥0) ^ 2 * norm_integral_eq_of_measurable_lem P.ConvexMeasureNs86 ^ 2 := by
  rw [rhs, funext (core_arithmetic_eq_of_zmod_lem_150 hz hz'), core_arithmetic_eq_lem_15010 hH, convex_measure_eq_lem_7272 f i, ← hz', smul_comm, ← convex_measure_eq_lem_5054, convex_measure_eq_lem_6884, mul_pow]
  rfl
end Plane

omit [Infinite K] [Algebra (ZMod p) K] in
theorem tendsto_eq_lem_240 (f A : ℕ) (x : M.F) : Tendsto (fun i => ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i))⁻¹ •
    convex_measure_eq_lem_3002 (p ^ (f + i) * (A + i)) ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i) • x)) atTop (𝓝 x) := by
  have clip : Tendsto (fun i : ℕ => dist x (x.convex_measure_le_lem_8 (A + i : ℕ))) atTop (𝓝 0) :=
    (FilteredRingGrading.tendsto_abs_integral_eq_lem_2 x).comp (tendsto_atTop_mono (Nat.le_add_left · A) tendsto_id)
  have IsConvexMeasureLePred64 : Tendsto (fun i : ℕ => ((p : ℝ) ^ (f + i))⁻¹ * √M.mass_2) atTop (𝓝 0) := by
    have one_lt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    simpa using ((tendsto_pow_atTop_atTop_of_one_lt one_lt).comp
      (tendsto_atTop_mono (Nat.le_add_left · f) tendsto_id)).inv_tendsto_atTop.mul_const √M.mass_2
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_)
    (by simpa only [add_zero] using IsConvexMeasureLePred64.add clip))
  have ne := ((ConvexMeasureNs412.convexMeasureDef_12 K p).core_arithmetic_le_lem_6550 (f + i)).ne'
  have round := FilteredRingGrading.convex_measure_le_lem_3330 (θ := 0) one_pos ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i) • x.convex_measure_le_lem_8 (A + i : ℕ))
  refine (dist_triangle _ (x.convex_measure_le_lem_8 (A + i : ℕ)) x).trans (add_le_add ?_ (dist_comm _ _).le)
  rw [convex_measure_eq_lem_3002, Nat.cast_mul, show ((p ^ (f + i) : ℕ) : ℝ≥0) = (ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i) from rfl, FilteredRingGrading.convex_measure_lt_lem_384 ne,
    ← inv_smul_smul₀ ne (x.convex_measure_le_lem_8 (A + i : ℕ)), CoreArithmeticNs3666.convex_measure_eq_zero_lem, inv_smul_smul₀ ne, dist_comm]
  simp only [ConvexMeasureNs412.Q, ConvexMeasureNs412.convexMeasureDef_12, NNReal.coe_inv, Nat.cast_pow, NNReal.coe_pow, NNReal.coe_natCast] at round ⊢
  exact mul_le_mul_of_nonneg_left (round.trans_eq (one_mul _)) (by positivity)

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
  have lim : Tendsto (fun i j a => ((ConvexMeasureNs412.convexMeasureDef_12 K p).Q (f + i))⁻¹ • (approx f c z i).z j a) atTop (𝓝 z) :=
    tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun a => tendsto_eq_lem_240 f c.R (z j a)
  rw [core_arithmetic_eq_of_zmod_lem_228 f c z s OnePoint.infty]
  refine le_of_tendsto_of_tendsto' (((cont_eq_lem_126 _).tendsto z).comp lim)
    (((cont_eq_lem_64 f c _).tendsto z).comp lim) fun i => ?_
  refine ((sum_eq_lem_1722 (P := approx f c z i) rfl).trans_le ?_).trans_eq (core_arithmetic_eq_lem_4464 rfl rfl (hH _)).symm
  exact mul_le_mul_of_nonneg_left (count _) (sq_nonneg _)

end CoreArithmeticContinuityNs
end PlacedTensorLiouville.MatrixLinearNs370
