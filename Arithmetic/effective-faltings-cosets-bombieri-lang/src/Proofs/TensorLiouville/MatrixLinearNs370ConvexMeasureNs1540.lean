module

public import Proofs.ConvexMeasure.MatrixLinearNs370SumZmodExists
import Proofs.TensorLiouville.TensorLiouvilleNs48TensorLiouvilleEq
import Proofs.TensorLiouville.TensorLiouvilleNs48ToF

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {Γ : Type} [Group Γ]

def ConvexMeasureNs1540 (V x : ℕ → M.F) : Prop :=
  ∀ ε > 0, ∃ A : ℝ, ∀ᶠ d in atTop, ∫ t, (max (|t| - A) 0) ^ 2 ∂convexMeasureDef_448 (x d) (V d) ≤ ε

structure TensorLiouvilleNs186 (a : ConvexMeasureNs1594 Γ M) (V : ℕ → M.F) where
  N : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)
  mass : N.mass_2 = 1
  U : Ultrafilter ℕ
  hU : (U : Filter ℕ) ≤ atTop
  matrixLinearDef_1292 : ConvexMeasureNs826.ConvexMeasureNs2184 M N
  low : (ℕ → M.F) → N.F
  prop_fld_2042 : ∀ x y, ConvexMeasureNs1540 V x → ConvexMeasureNs1540 V y → dist (low x) (low y) = tendstoDef_26 U fun d => convexMeasureDef_746 (V d) (x d) (y d)
  log_height_finrank_ne_zero_of_mvpoly_poly_lem : ∀ u, matrixLinearDef_1292.convexMeasureDef_370 u = low fun d => u ⊞₂ V d
  b : ConvexMeasureNs1594 Γ N
  prop_fld_298 : ∀ g x, ConvexMeasureNs1540 V x → b.convexMeasureDef_370 g (low x) = low fun d => a.convexMeasureDef_370 g (x d)
  prop_fld_1676 : ∀ g (ι : Type) [Fintype ι] (S : M.Sub ι), (b.hom g).app ι (matrixLinearDef_1292.matrixLinearDef_1292 ι S) = matrixLinearDef_1292.matrixLinearDef_1292 ι ((a.hom g).app ι S)
  bot : ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
    (∀ᶠ d in atTop, tensorLiouvilleDef_126 (V d) (zmodDef_6 p C z s) ≤ ∑ v ∈ C, tensorLiouvilleDef_126 (V d) (z v)) →
    matrixLinearDef_1292.convexMeasureDef_370 (zmodDef_6 p C z s) = zmodDef_6 p C (fun v => matrixLinearDef_1292.convexMeasureDef_370 (z v)) s

private theorem ConvexMeasureNs1540.tensor_liouville_eq_lem_620 {V x : ℕ → M.F} (hx : ConvexMeasureNs1540 V x) {N : ℕ → ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {matrixLinearDef_1292 : ∀ d, ConvexMeasureNs826.ConvexMeasureNs2184 M (N d)}
    {V' : ∀ d, (N d).F} (h : ∀ d, ConvexMeasureNs826.TensorLiouvilleNs98 (matrixLinearDef_1292 d) (V d) (V' d)) {𝒰 : Ultrafilter ℕ}
    (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) : FilteredRingGrading.TensorLiouvilleNs82 𝒰 fun d => (matrixLinearDef_1292 d).convexMeasureDef_370 (x d) ⊞₂ V' d := fun ε hε => by
  obtain ⟨A, hA⟩ := hx (ε ^ 2) (by positivity)
  exact ⟨A.toNNReal, h𝒰 <| hA.mono fun d hd =>
    (pow_le_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ((TensorLiouvilleNs48.abs_integral_le_lem_10 (h d) (x d) A).trans hd)⟩

theorem tensor_liouville_nonempty_lem (hM : M.mass_2 = 1) (a : ConvexMeasureNs1594 Γ M) (V : ℕ → M.F) (h : ∀ g, ∀ᶠ d in atTop, a.convexMeasureDef_370 g (V d) = V d) :
    Nonempty (TensorLiouvilleNs186 a V) := by
  let H : ℕ → Subgroup Γ := fun d => @MulAction.stabilizer Γ M.F _ (TensorLiouvilleNs48.toF a).convexMeasureDef_44 (V d)
  choose N matrixLinearDef_1292 V' b mvpolyPolyDerivDef_50 fix zmod_eq_lem_226 bot using fun d => sum_zmod_exists_lem_6 (a.comp (H d).subtype) (V d) fun g => g.2
  have h𝒰 : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨Ω, ⟨U⟩⟩ := ConvexMeasureNs826.ConvexMeasureStruct94 (hyperfilter ℕ) N M.mass_2 fun d => (matrixLinearDef_1292 d).mass_2.le
  obtain ⟨B, π, hπ, hB⟩ := TensorLiouvilleNs48.tensor_liouville_eventually_lem_70 U H (fun g => h𝒰 (h g)) fun d => TensorLiouvilleNs48.toF (b d)
  have h_eventually_hyp_4 : ∀ g, ∀ᶠ d in (hyperfilter ℕ : Filter ℕ), ∀ (ι : Type) [Fintype ι] (S : M.Sub ι),
      ((b d).hom (π g d)).app ι ((matrixLinearDef_1292 d).matrixLinearDef_1292 ι S) = (matrixLinearDef_1292 d).matrixLinearDef_1292 ι ((a.hom g).app ι S) :=
    fun g => (hπ g).mono fun d hd ι _ S =>
      (zmod_eq_lem_226 d (π g d) ι S).trans (congrArg (fun γ => (matrixLinearDef_1292 d).matrixLinearDef_1292 ι ((a.hom γ).app ι S)) hd)
  refine ⟨{
    N := Ω
    mass := (U.core_arithmetic_le_of_poly_lem_2 matrixLinearDef_1292).mass_2.trans hM
    U := hyperfilter ℕ
    hU := h𝒰
    matrixLinearDef_1292 := U.core_arithmetic_le_of_poly_lem_2 matrixLinearDef_1292
    low := fun x => U.convexMeasureDef_2 fun d => (matrixLinearDef_1292 d).convexMeasureDef_370 (x d) ⊞₂ V' d
    prop_fld_2042 := fun x y hx hy => ?_
    log_height_finrank_ne_zero_of_mvpoly_poly_lem := fun u => ?_
    b := TensorLiouvilleNs48.primeSumZmodDef_2 B
    prop_fld_298 := fun g x hx => ?_
    prop_fld_1676 := fun g ι _ S => (hB g ι _).trans (U.core_arithmetic_eq_lem_25524 ((h_eventually_hyp_4 g).mono fun d hd => hd ι S))
    bot := fun C z s hz => TensorLiouvilleNs48.tensor_liouville_eq_lem_520 C z s U matrixLinearDef_1292 (h𝒰 (hz.mono fun d hd => bot d C z s hd)) }⟩
  · refine (tensor_liouville_eq_lem_350 ?_).symm
    simpa only [TensorLiouvilleNs48.convex_measure_eq_of_zmod_lem_116 (mvpolyPolyDerivDef_50 _)] using (U.tensorLiouvilleDef_124 Unit).tendsto_eq_lem_554 (hx.tensor_liouville_eq_lem_620 mvpolyPolyDerivDef_50 h𝒰) (hy.tensor_liouville_eq_lem_620 mvpolyPolyDerivDef_50 h𝒰)
  · simp only [TensorLiouvilleNs48.tensor_liouville_eq_lem_422 (mvpolyPolyDerivDef_50 _), U.tensor_liouville_eq_lem_750]
  · refine (U.tensor_liouville_eq_lem_812 (b := B) (fun d => (b d).matrixLinearDef_900 (π g d)) (hB g Unit) (hx.tensor_liouville_eq_lem_620 mvpolyPolyDerivDef_50 h𝒰)).trans ?_
    refine (U.tensorLiouvilleDef_124 Unit).artin_galois_eventually_lem_74 ((h_eventually_hyp_4 g).mono fun d hd => ?_)
    rw [ConvexMeasureNs826.convex_measure_eq_lem_1150]
    exact congrArg₂ _ (FilteredRingGrading.ext (funext fun c => hd Unit _)) (fix d (π g d))

theorem tensor_liouville_prop_lem_126 {V x : ℕ → M.F} {y y' : M.F} (h : ∀ᶠ d in atTop, convexMeasureDef_448 (x d) (V d) = convexMeasureDef_448 y y') :
    ConvexMeasureNs1540 V x := fun ε hε => by
  obtain ⟨A, hA⟩ := ((TensorLiouvilleNs48.tendsto_eq_lem_94 (TensorLiouvilleNs48.integral_eq_lem_28 y y')).eventually_le_const hε).exists
  exact ⟨A, h.mono fun d hd => by rwa [hd]⟩
theorem tensor_liouville_eventually_lem_46 (V : ℕ → M.F) (u : M.F) : ConvexMeasureNs1540 V fun d => u ⊞₂ V d :=
  tensor_liouville_prop_lem_126 (.of_forall fun d => TensorLiouvilleNs48.convex_measure_le_lem_3438 (V d) u)
theorem ConvexMeasureNs1540.congr {V x y : ℕ → M.F} (h : ConvexMeasureNs1540 V x) (e : ∀ᶠ d in atTop, x d = y d) : ConvexMeasureNs1540 V y := fun ε hε => by
  obtain ⟨A, hA⟩ := h ε hε
  exact ⟨A, (hA.and e).mono fun d hd => hd.2 ▸ hd.1⟩

private theorem tensor_liouville_eventually_lem_52 (V : ℕ → M.F) : ConvexMeasureNs1540 V V := by simpa only [convex_measure_eq_lem_2438] using tensor_liouville_eventually_lem_46 V 0

private theorem ConvexMeasureNs1540.core_arithmetic_eq_lem_244 {V x : ℕ → M.F} (h : ConvexMeasureNs1540 V x) : ∃ C, ∀ᶠ d in atTop, dist (x d) (V d) ≤ C := by
  obtain ⟨A, hA⟩ := h 1 one_pos
  refine ⟨√(2 * 1 + 2 * A ^ 2 * M.mass_2), hA.mono fun d hd => Real.le_sqrt_of_sq_le ?_⟩
  linarith [TensorLiouvilleNs48.abs_integral_le_lem_18 (x d) (V d) A]

namespace TensorLiouvilleNs186
variable {a : ConvexMeasureNs1594 Γ M} {V : ℕ → M.F} (T : TensorLiouvilleNs186 a V)

private theorem tendsto_eq_lem_554 {x y : ℕ → M.F} (hx : ConvexMeasureNs1540 V x) (hy : ConvexMeasureNs1540 V y) :
    Tendsto (fun d => convexMeasureDef_746 (V d) (x d) (y d)) T.U (𝓝 (dist (T.low x) (T.low y))) := by
  obtain ⟨C, hC⟩ := hx.core_arithmetic_eq_lem_244
  obtain ⟨D, hD⟩ := hy.core_arithmetic_eq_lem_244
  rw [T.prop_fld_2042 x y hx hy]
  refine tendsto_eq_lem_214 (C := C + D) _ (T.hU ((hC.and hD).mono fun d hd => ?_))
  rw [abs_of_nonneg (convex_measure_le_lem_3508 _ _ _)]
  linarith [convex_measure_le_lem_3152 (V d) (x d) (y d), dist_triangle_right (x d) (y d) (V d), hd.1, hd.2]

private theorem artin_galois_eventually_lem_6 {f : ℕ → ℝ} {r s : ℝ} (h : Tendsto f T.U (𝓝 s)) (e : ∀ᶠ d in atTop, f d = r) : s = r :=
  tendsto_nhds_unique h (tendsto_const_nhds.congr' (T.hU (e.mono fun _ hd => hd.symm)))

private theorem artin_galois_le_lem_10 {f g : ℕ → ℝ} {r s : ℝ} (h : Tendsto f T.U (𝓝 r)) (h' : Tendsto g T.U (𝓝 s))
    (e : ∀ᶠ d in atTop, f d ≤ g d) : r ≤ s := le_of_tendsto_of_tendsto h h' (T.hU e)

theorem abs_eq_zero_lem_146 {x y : ℕ → M.F} (h : ConvexMeasureNs1540 V x) (e : ∀ᶠ d in atTop, x d = y d) : T.low x = T.low y :=
  dist_eq_zero.1 <| T.artin_galois_eventually_lem_6 (T.tendsto_eq_lem_554 h (h.congr e)) <| e.mono fun d hd =>
    le_antisymm (by simpa only [hd, dist_self] using convex_measure_le_lem_3152 (V d) (y d) (y d)) (convex_measure_le_lem_3508 _ _ _)
theorem tensor_liouville_eq_zero_lem_74 : T.low V = 0 := by simpa only [convex_measure_eq_lem_2438, ConvexMeasureNs826.ConvexMeasureNs2184.convex_measure_eq_zero_lem_500] using (T.log_height_finrank_ne_zero_of_mvpoly_poly_lem 0).symm
theorem tendsto_eq_lem_162 (g : Γ) (u : M.F) : T.b.convexMeasureDef_370 g (T.matrixLinearDef_1292.convexMeasureDef_370 u) = T.matrixLinearDef_1292.convexMeasureDef_370 (a.convexMeasureDef_370 g u) :=
  FilteredRingGrading.ext (funext fun c => T.prop_fld_1676 g Unit (u.step c))

private theorem tendsto_eq_lem_524 {x : ℕ → M.F} (h : ConvexMeasureNs1540 V x) :
    Tendsto (fun d => dist (x d) (V d)) T.U (𝓝 (norm_integral_eq_of_measurable_lem (T.low x))) := by
  simpa only [TensorLiouvilleNs48.convex_measure_eq_lem_7274, T.tensor_liouville_eq_zero_lem_74, norm_integral_eq_of_measurable_lem] using T.tendsto_eq_lem_554 h (tensor_liouville_eventually_lem_52 V)

theorem tensor_liouville_eq_lem_952 {x : ℕ → M.F} (h : ConvexMeasureNs1540 V x) {r : ℝ} (e : ∀ᶠ d in atTop, dist (x d) (V d) = r) :
    norm_integral_eq_of_measurable_lem (T.low x) = r := T.artin_galois_eventually_lem_6 (T.tendsto_eq_lem_524 h) e

private theorem tendsto_eq_lem_540 {x : ℕ → M.F} (hx : ConvexMeasureNs1540 V x) (u : M.F) :
    Tendsto (fun d => (dist (x d) (V d) ^ 2 + norm_integral_eq_of_measurable_lem u ^ 2 - convexMeasureDef_746 (V d) (x d) (u ⊞₂ V d) ^ 2) / 2) T.U
      (𝓝 (tensorLiouvilleDef_126 (T.low x) (T.matrixLinearDef_1292.convexMeasureDef_370 u))) := by
  rw [tensorLiouvilleDef_126, ConvexMeasureNs826.ConvexMeasureNs2184.convex_measure_eq_lem_6048, T.log_height_finrank_ne_zero_of_mvpoly_poly_lem]
  exact ((((T.tendsto_eq_lem_524 hx).pow 2).add_const _).sub ((T.tendsto_eq_lem_554 hx (tensor_liouville_eventually_lem_46 V u)).pow 2)).div_const 2

theorem tensor_liouville_le_lem_168 {x : ℕ → M.F} (hx : ConvexMeasureNs1540 V x) (u : M.F) {r : ℝ}
    (h : ∀ᶠ d in atTop, r ≤ tensorLiouvilleDef_126 (x d) u - tensorLiouvilleDef_126 (V d) u) : r ≤ tensorLiouvilleDef_126 (T.low x) (T.matrixLinearDef_1292.convexMeasureDef_370 u) :=
  T.artin_galois_le_lem_10 tendsto_const_nhds (T.tendsto_eq_lem_540 hx u) (h.mono fun _ hd => hd.trans (TensorLiouvilleNs48.convex_measure_le_lem_888 _ _ _))
theorem tensor_liouville_eq_lem_508 {x : ℕ → M.F} (h : ConvexMeasureNs1540 V x) {r : ℝ} (e : ∀ᶠ d in atTop, (x d).integrable_integral_eq_of_tendsto_lem - (V d).integrable_integral_eq_of_tendsto_lem = r) :
    (T.low x).integrable_integral_eq_of_tendsto_lem = r := by
  have key : ∀ c : ℝ, c * r ≤ c * (T.low x).integrable_integral_eq_of_tendsto_lem := fun c => by
    have := T.tensor_liouville_le_lem_168 h (FilteredRingGrading.const c) (r := c * r) <| e.mono fun d hd => by
      rw [convex_measure_eq_lem_500, convex_measure_eq_lem_500 (V d), FilteredRingGrading.convex_measure_eq_lem_1096, FilteredRingGrading.convex_measure_eq_lem_1096, ← hd, mul_sub]
    rwa [ConvexMeasureNs826.ConvexMeasureNs2184.convexMeasureDef_370, FilteredRingGrading.convex_measure_eq_lem_3900, convex_measure_eq_lem_500, FilteredRingGrading.convex_measure_eq_lem_1096] at this
  linarith [key 1, key (-1)]
theorem tensor_liouville_eq_lem_688 {u u' : M.F} (h : ∀ᶠ d in atTop, tensorLiouvilleDef_126 (V d) (u ⊞₂ u') = tensorLiouvilleDef_126 (V d) u + tensorLiouvilleDef_126 (V d) u') :
    dist (T.matrixLinearDef_1292.convexMeasureDef_370 u) (T.matrixLinearDef_1292.convexMeasureDef_370 u') = dist u u' ∧ T.matrixLinearDef_1292.convexMeasureDef_370 (u ⊞₂ u') = T.matrixLinearDef_1292.convexMeasureDef_370 u ⊞₂ T.matrixLinearDef_1292.convexMeasureDef_370 u' := by
  have iso : dist (T.matrixLinearDef_1292.convexMeasureDef_370 u) (T.matrixLinearDef_1292.convexMeasureDef_370 u') = dist u u' := by
    rw [T.log_height_finrank_ne_zero_of_mvpoly_poly_lem, T.log_height_finrank_ne_zero_of_mvpoly_poly_lem]
    exact T.artin_galois_eventually_lem_6 (T.tendsto_eq_lem_554 (tensor_liouville_eventually_lem_46 V u) (tensor_liouville_eventually_lem_46 V u')) (h.mono fun _ => TensorLiouvilleNs48.convex_measure_eq_lem_6494)
  exact ⟨iso, FilteredRingGrading.convex_measure_eq_lem_4706 _ _ _ iso⟩
theorem convex_measure_mem_lem_444 (c : ℝ≥0) (u : M.F) : T.matrixLinearDef_1292.convexMeasureDef_370 (c • u) = c • T.matrixLinearDef_1292.convexMeasureDef_370 u := T.matrixLinearDef_1292.core_arithmetic_eq_lem_14476 c u
theorem convex_measure_eq_of_zmod_lem_116 {x y : ℕ → M.F} (hx : ConvexMeasureNs1540 V x) (hy : ConvexMeasureNs1540 V y) {r : ℝ}
    (h : ∀ᶠ d in atTop, tensorLiouvilleDef_126 (V d) (x d ⊞₂ y d) = tensorLiouvilleDef_126 (V d) (x d) + tensorLiouvilleDef_126 (V d) (y d) ∧ dist (x d) (y d) = r) :
    dist (T.low x) (T.low y) = r :=
  T.artin_galois_eventually_lem_6 (T.tendsto_eq_lem_554 hx hy) (h.mono fun _ hd => (TensorLiouvilleNs48.convex_measure_eq_lem_342 hd.1).trans hd.2)
theorem tensor_liouville_le_lem_234 {x y : ℕ → M.F} (hx : ConvexMeasureNs1540 V x) (hy : ConvexMeasureNs1540 V y) {r : ℝ}
    (h : ∀ᶠ d in atTop, dist (x d) (y d) ≤ r) : dist (T.low x) (T.low y) ≤ r :=
  T.artin_galois_le_lem_10 (T.tendsto_eq_lem_554 hx hy) tendsto_const_nhds (h.mono fun _ hd => (convex_measure_le_lem_3152 _ _ _).trans hd)
theorem tensor_liouville_eq_lem_422 {x y z : ℕ → M.F} (hx : ConvexMeasureNs1540 V x) (hy : ConvexMeasureNs1540 V y) (hz : ConvexMeasureNs1540 V z)
    (h : ∀ᶠ d in atTop, tensorLiouvilleDef_126 (V d) (x d ⊞₂ y d) = tensorLiouvilleDef_126 (V d) (x d) + tensorLiouvilleDef_126 (V d) (y d) ∧ x d ⊞₂ y d = z d ⊞₂ V d) :
    T.low x ⊞₂ T.low y = T.low z := by
  have norm : norm_integral_eq_of_measurable_lem (T.low z) ^ 2 = norm_integral_eq_of_measurable_lem (T.low x ⊞₂ T.low y) ^ 2 := by
    have lim := ((((T.tendsto_eq_lem_524 hx).pow 2).const_mul 2).add (((T.tendsto_eq_lem_524 hy).pow 2).const_mul 2)).sub
      ((T.tendsto_eq_lem_554 hx hy).pow 2)
    have := tendsto_nhds_unique_of_eventuallyEq ((T.tendsto_eq_lem_524 hz).pow 2) lim <| T.hU <| h.mono fun d hd => by
      simp only [TensorLiouvilleNs48.convex_measure_eq_lem_342 hd.1]
      exact TensorLiouvilleNs48.convex_measure_eq_lem_720 hd.1 hd.2
    rw [this, convex_measure_le_lem_3988, abs_le_lem_16]
    ring
  have h₁ : dist (T.low z) (T.low x) ≤ norm_integral_eq_of_measurable_lem (T.low y) :=
    T.artin_galois_le_lem_10 (T.tendsto_eq_lem_554 hz hx) (T.tendsto_eq_lem_524 hy) (h.mono fun _ hd => TensorLiouvilleNs48.convex_measure_le_lem_1820 hd.2)
  have h₂ : dist (T.low z) (T.low y) ≤ norm_integral_eq_of_measurable_lem (T.low x) :=
    T.artin_galois_le_lem_10 (T.tendsto_eq_lem_554 hz hy) (T.tendsto_eq_lem_524 hx)
      (h.mono fun _ hd => TensorLiouvilleNs48.convex_measure_le_lem_1820 ((convex_measure_eq_lem_5090 _ _).trans hd.2))
  refine (convex_measure_eq_lem_7478 ?_ ?_).symm
  · exact (pow_left_inj₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) two_ne_zero).1 norm |>.le
  · have h₃ := pow_le_pow_left₀ dist_nonneg h₁ 2
    have h₄ := pow_le_pow_left₀ dist_nonneg h₂ 2
    rw [abs_le_lem_16] at h₃ h₄
    linarith
theorem tensor_liouville_eq_lem_222 {x : ℕ → M.F} {u : M.F} (hx : ConvexMeasureNs1540 V x) (hz : ConvexMeasureNs1540 V fun d => x d ⊞₂ u)
    (h : ∀ᶠ d in atTop, tensorLiouvilleDef_126 (V d) (x d ⊞₂ u) = tensorLiouvilleDef_126 (V d) (x d) + tensorLiouvilleDef_126 (V d) u) :
    T.low x ⊞₂ T.matrixLinearDef_1292.convexMeasureDef_370 u = T.low fun d => x d ⊞₂ u := by
  rw [T.log_height_finrank_ne_zero_of_mvpoly_poly_lem]
  refine T.tensor_liouville_eq_lem_422 hx (tensor_liouville_eventually_lem_46 V u) hz (h.mono fun d hd => ?_)
  have e : x d ⊞₂ (u ⊞₂ V d) = x d ⊞₂ u ⊞₂ V d := by
    simpa only [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_eq_lem_2852, zero_add, one_smul] using convex_measure_eq_lem_2372 (V d) (x d) u hd 0 1
  exact ⟨by rw [e, TensorLiouvilleNs48.convex_measure_eq_lem_2582, TensorLiouvilleNs48.convex_measure_eq_lem_2582, hd, add_assoc], e⟩
theorem tensor_liouville_eventually_lem_72 {n n' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs n n') (hk : ∀ᶠ d in atTop, FilteredRingGrading.WittSubspacePointsNs4 n n' (V d)) :
    FilteredRingGrading.ConvexMeasureShiftNs (T.matrixLinearDef_1292.convexMeasureDef_370 n) (T.matrixLinearDef_1292.convexMeasureDef_370 n') ∧ (∀ u, FilteredRingGrading.WittSubspacePointsNs4 n n' u → FilteredRingGrading.WittSubspacePointsNs4 (T.matrixLinearDef_1292.convexMeasureDef_370 n) (T.matrixLinearDef_1292.convexMeasureDef_370 n') (T.matrixLinearDef_1292.convexMeasureDef_370 u)) ∧
    ∀ x, ConvexMeasureNs1540 V x → (∀ᶠ d in atTop, FilteredRingGrading.WittSubspacePointsNs4 n n' (x d)) → FilteredRingGrading.WittSubspacePointsNs4 (T.matrixLinearDef_1292.convexMeasureDef_370 n) (T.matrixLinearDef_1292.convexMeasureDef_370 n') (T.low x) := by
  have zero : n ⊞₂ n' = 0 := h
  have matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs (T.matrixLinearDef_1292.convexMeasureDef_370 n) (T.matrixLinearDef_1292.convexMeasureDef_370 n') := by
    have := (T.tensor_liouville_eq_lem_688 (u := n) (u' := n') <| hk.mono fun d hd => by
      rw [zero, convex_measure_eq_zero_lem_128, (h.polynomial_rings_iff_lem_330 _).1 hd]).2
    rw [zero, ConvexMeasureNs826.ConvexMeasureNs2184.convex_measure_eq_zero_lem_500] at this
    exact this.symm
  refine ⟨matrix_linear_eq_lem_3368, fun u hu => (matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).2 (le_antisymm (matrix_linear_eq_lem_3368.convex_measure_iff_lem_230 _) ?_),
    fun x hx hx' => (matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).2 (le_antisymm (matrix_linear_eq_lem_3368.convex_measure_iff_lem_230 _) ?_)⟩
  · linarith [(h.polynomial_rings_iff_lem_330 _).1 hu, T.matrixLinearDef_1292.convex_measure_iff_lem_230 u n, T.matrixLinearDef_1292.convex_measure_iff_lem_230 u n']
  · refine T.artin_galois_le_lem_10 tendsto_const_nhds ((T.tendsto_eq_lem_540 hx n).add (T.tendsto_eq_lem_540 hx n')) ?_
    filter_upwards [hk, hx'] with d h₁ h₂
    linarith [(h.polynomial_rings_iff_lem_330 _).1 h₁, (h.polynomial_rings_iff_lem_330 _).1 h₂, TensorLiouvilleNs48.convex_measure_le_lem_888 (V d) (x d) n, TensorLiouvilleNs48.convex_measure_le_lem_888 (V d) (x d) n']
end TensorLiouvilleNs186

end PlacedTensorLiouville.MatrixLinearNs370
