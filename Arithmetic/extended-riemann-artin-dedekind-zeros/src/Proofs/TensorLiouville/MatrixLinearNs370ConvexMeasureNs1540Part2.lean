module

public import Proofs.ConvexMeasure.MatrixLinearNs370SumZmodExistsPart2
import Proofs.TensorLiouville.TensorLiouvilleNs48TensorLiouvilleEqPart2
import Proofs.TensorLiouville.TensorLiouvilleNs48ToFPart2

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
  prop_fld_2042 : ∀ x y, ConvexMeasureNs1540 V x → ConvexMeasureNs1540 V y →
    dist (low x) (low y) = tendstoDef_26 U fun d => convexMeasureDef_746 (V d) (x d) (y d)
  log_height_finrank_ne_zero_of_mvpoly_poly_lem : ∀ u, matrixLinearDef_1292.convexMeasureDef_370 u = low fun d => u ⊞₂ V d
  b : ConvexMeasureNs1594 Γ N
  prop_fld_298 : ∀ g x, ConvexMeasureNs1540 V x → b.convexMeasureDef_370 g (low x) = low fun d => a.convexMeasureDef_370 g (x d)
  prop_fld_1676 : ∀ g (ι : Type) [Fintype ι] (S : M.Sub ι),
    (b.hom g).app ι (matrixLinearDef_1292.matrixLinearDef_1292 ι S) = matrixLinearDef_1292.matrixLinearDef_1292 ι ((a.hom g).app ι S)
  bot : ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
    (∀ᶠ d in atTop, tensorLiouvilleDef_126 (V d) (zmodDef_6 p C z s) ≤ ∑ v ∈ C, tensorLiouvilleDef_126 (V d) (z v)) →
    matrixLinearDef_1292.convexMeasureDef_370 (zmodDef_6 p C z s) = zmodDef_6 p C (fun v => matrixLinearDef_1292.convexMeasureDef_370 (z v)) s

theorem tensor_liouville_nonempty_lem (hM : M.mass_2 = 1) (a : ConvexMeasureNs1594 Γ M) (V : ℕ → M.F)
    (h : ∀ g, ∀ᶠ d in atTop, a.convexMeasureDef_370 g (V d) = V d) : Nonempty (TensorLiouvilleNs186 a V) := by
  let H : ℕ → Subgroup Γ := fun d =>
    @MulAction.stabilizer Γ M.F _ (TensorLiouvilleNs48.toF a).convexMeasureDef_44 (V d)
  choose N matrixLinearDef_1292 V' b mvpolyPolyDerivDef_50 fix zmod_eq_lem_226 bot using fun d =>
    sum_zmod_exists_lem_6 (a.comp (H d).subtype) (V d) fun g => g.2
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨Ω, ⟨U⟩⟩ := ConvexMeasureNs826.ConvexMeasureStruct94 𝒰 N M.mass_2 fun d => (matrixLinearDef_1292 d).mass_2.le
  obtain ⟨B, π, hπ, hB⟩ :=
    TensorLiouvilleNs48.tensor_liouville_eventually_lem_70 U H (fun g => h𝒰 (h g)) fun d => TensorLiouvilleNs48.toF (b d)
  have tensor_liouville_eq_lem_620 : ∀ x, ConvexMeasureNs1540 V x → FilteredRingGrading.TensorLiouvilleNs82 𝒰 fun d => (matrixLinearDef_1292 d).convexMeasureDef_370 (x d) ⊞₂ V' d := fun x hx ε hε => by
    obtain ⟨A, hA⟩ := hx (ε ^ 2) (by positivity)
    refine ⟨A.toNNReal,
      h𝒰 (hA.mono fun d hd => (pow_le_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ?_)⟩
    rw [FilteredRingGrading.measurable_abs_integral_le_lem_2, TensorLiouvilleNs48.tensor_liouville_eq_lem_130 (mvpolyPolyDerivDef_50 d)]
    exact (integral_mono (TensorLiouvilleNs48.integrable_abs_eq_lem (TensorLiouvilleNs48.integral_eq_lem_28 _ _) _)
      (TensorLiouvilleNs48.integrable_abs_eq_lem (TensorLiouvilleNs48.integral_eq_lem_28 _ _) A) fun t =>
        pow_le_pow_left₀ (le_max_right _ _)
          (max_le_max (by linarith [Real.le_coe_toNNReal A]) le_rfl) 2).trans hd
  refine ⟨{ N := Ω
            mass := tendsto_nhds_unique U.tendsto_eq_lem_452
              (tendsto_const_nhds.congr fun d => ((matrixLinearDef_1292 d).mass_2.trans hM).symm)
            U := 𝒰, hU := h𝒰, matrixLinearDef_1292 := U.core_arithmetic_le_of_poly_lem_2 matrixLinearDef_1292
            low := fun x => U.convexMeasureDef_2 fun d => (matrixLinearDef_1292 d).convexMeasureDef_370 (x d) ⊞₂ V' d
            prop_fld_2042 := fun x y hx hy => ((((U.tensorLiouvilleDef_124 Unit).tendsto_eq_lem_554 (tensor_liouville_eq_lem_620 x hx) (tensor_liouville_eq_lem_620 y hy)).congr
              fun d => TensorLiouvilleNs48.convex_measure_eq_of_zmod_lem_116 (mvpolyPolyDerivDef_50 d) (x d) (y d)).limUnder_eq).symm
            log_height_finrank_ne_zero_of_mvpoly_poly_lem := fun u => (U.tensor_liouville_eq_lem_750 matrixLinearDef_1292 u).trans
              (congrArg U.convexMeasureDef_2 (funext fun d => (TensorLiouvilleNs48.tensor_liouville_eq_lem_422 (mvpolyPolyDerivDef_50 d) u).symm))
            b := ⟨B.toConvexMeasureNs1594, B.matrixLinearDef_900⟩
            prop_fld_298 := fun g x hx => ?_
            prop_fld_1676 := fun g ι _ S => ?_
            bot := fun C z s hV => TensorLiouvilleNs48.tensor_liouville_eq_lem_520 C z s U matrixLinearDef_1292
              (h𝒰 (hV.mono fun d hd => bot d C z s hd)) }⟩
  · refine (U.tensor_liouville_eq_lem_812 (b := B) (φ := fun d => (b d).hom (π g d)) (fun d => (b d).matrixLinearDef_900 _)
      (hB g Unit) (tensor_liouville_eq_lem_620 x hx)).trans
        ((U.tensorLiouvilleDef_124 Unit).artin_galois_eventually_lem_74 ((hπ g).mono fun d hd => ?_))
    generalize π g d = k at hd ⊢; subst hd
    rw [ConvexMeasureNs826.convex_measure_eq_lem_1150]
    exact congrArg₂ (· ⊞₂ ·) (FilteredRingGrading.ext (funext fun c => zmod_eq_lem_226 d k Unit _)) (fix d k)
  · rw [U.tensor_liouville_eq_lem_260, U.tensor_liouville_eq_lem_260]
    refine (hB g ι _).trans (U.core_arithmetic_eq_lem_25524 ((hπ g).mono fun d hd => ?_))
    generalize π g d = k at hd ⊢; subst hd
    exact zmod_eq_lem_226 d k ι S

theorem tensor_liouville_prop_lem_126 {V x : ℕ → M.F} {y y' : M.F}
    (h : ∀ᶠ d in atTop, convexMeasureDef_448 (x d) (V d) = convexMeasureDef_448 y y') : ConvexMeasureNs1540 V x := fun ε hε => by
  obtain ⟨A, hA⟩ := ((TensorLiouvilleNs48.tendsto_eq_lem_94 (TensorLiouvilleNs48.integral_eq_lem_28 y y')).eventually
    (ge_mem_nhds hε)).exists
  exact ⟨A, h.mono fun d hd => hd ▸ hA⟩

theorem tensor_liouville_eventually_lem_46 (V : ℕ → M.F) (u : M.F) : ConvexMeasureNs1540 V fun d => u ⊞₂ V d :=
  tensor_liouville_prop_lem_126 (Eventually.of_forall fun d => TensorLiouvilleNs48.convex_measure_le_lem_3438 (V d) u)

theorem ConvexMeasureNs1540.congr {V x y : ℕ → M.F} (h : ConvexMeasureNs1540 V x) (e : ∀ᶠ d in atTop, x d = y d) : ConvexMeasureNs1540 V y :=
  fun ε hε => (h ε hε).imp fun _ hA => (hA.and e).mono fun _ ⟨hd, hxy⟩ => hxy ▸ hd

namespace TensorLiouvilleNs186

variable {a : ConvexMeasureNs1594 Γ M} {V : ℕ → M.F} (T : TensorLiouvilleNs186 a V)

private theorem tensor_liouville_eventually_lem_22 {x : ℕ → M.F} (hx : ConvexMeasureNs1540 V x) :
    ∃ C : ℝ, ∀ᶠ d in atTop, dist (x d) (V d) ≤ C := by
  obtain ⟨A, hA⟩ := hx 1 one_pos
  refine ⟨3 + 2 * A ^ 2 * M.mass_2, hA.mono fun d hd => ?_⟩
  nlinarith [TensorLiouvilleNs48.abs_integral_le_lem_18 (x d) (V d) A, sq_nonneg (dist (x d) (V d) - 1)]

private theorem tendsto_eq_lem_222 {x y : ℕ → M.F} (hx : ConvexMeasureNs1540 V x) (hy : ConvexMeasureNs1540 V y) :
    Tendsto (fun d => convexMeasureDef_746 (V d) (x d) (y d)) T.U (𝓝 (dist (T.low x) (T.low y))) := by
  obtain ⟨C, hC⟩ := tensor_liouville_eventually_lem_22 hx
  obtain ⟨C', hC'⟩ := tensor_liouville_eventually_lem_22 hy
  rw [T.prop_fld_2042 x y hx hy]
  refine tendsto_eq_lem_214 T.U (C := C + C') (T.hU ((hC.and hC').mono fun d hd => ?_))
  rw [abs_of_nonneg (convex_measure_le_lem_3508 _ _ _)]
  exact (convex_measure_le_lem_1928 _ _ _ _).trans (add_le_add ((convex_measure_le_lem_3152 _ _ _).trans hd.1)
    ((convex_measure_le_lem_3152 _ _ _).trans (by rw [dist_comm]; exact hd.2)))

theorem tensor_liouville_eq_zero_lem_74 : T.low V = 0 := by
  simpa only [convex_measure_eq_lem_2438, ConvexMeasureNs826.ConvexMeasureNs2184.convex_measure_eq_zero_lem_500] using (T.log_height_finrank_ne_zero_of_mvpoly_poly_lem 0).symm

private theorem tendsto_eq_lem_484 {x : ℕ → M.F} (hx : ConvexMeasureNs1540 V x) :
    Tendsto (fun d => dist (x d) (V d)) T.U (𝓝 (norm_integral_eq_of_measurable_lem (T.low x))) := by
  have e := tendsto_eq_lem_222 T hx
    ((tensor_liouville_eventually_lem_46 V 0).congr (.of_forall fun d => convex_measure_eq_lem_2438 (V d)))
  rw [T.tensor_liouville_eq_zero_lem_74] at e
  simpa only [TensorLiouvilleNs48.convex_measure_eq_lem_342 (TensorLiouvilleNs48.convex_measure_eq_lem_2582 _ _), norm_integral_eq_of_measurable_lem] using e

private theorem tendsto_eq_lem_490 {x : ℕ → M.F} (hx : ConvexMeasureNs1540 V x) (u : M.F) :
    Tendsto (fun d => (dist (x d) (V d) ^ 2 + norm_integral_eq_of_measurable_lem u ^ 2 - convexMeasureDef_746 (V d) (x d) (u ⊞₂ V d) ^ 2) / 2)
      T.U (𝓝 (tensorLiouvilleDef_126 (T.low x) (T.matrixLinearDef_1292.convexMeasureDef_370 u))) := by
  rw [tensorLiouvilleDef_126, ConvexMeasureNs826.ConvexMeasureNs2184.convex_measure_eq_lem_6048, T.log_height_finrank_ne_zero_of_mvpoly_poly_lem u]
  exact ((((tendsto_eq_lem_484 T hx).pow 2).add_const _).sub
    ((tendsto_eq_lem_222 T hx (tensor_liouville_eventually_lem_46 V u)).pow 2)).div_const 2

theorem tendsto_eq_lem_162 (g : Γ) (u : M.F) : T.b.convexMeasureDef_370 g (T.matrixLinearDef_1292.convexMeasureDef_370 u) = T.matrixLinearDef_1292.convexMeasureDef_370 (a.convexMeasureDef_370 g u) :=
  FilteredRingGrading.ext (funext fun t => T.prop_fld_1676 g Unit (u.step t))

theorem tensor_liouville_eq_lem_952 {x : ℕ → M.F} (h : ConvexMeasureNs1540 V x) {r : ℝ} (e : ∀ᶠ d in atTop, dist (x d) (V d) = r) :
    norm_integral_eq_of_measurable_lem (T.low x) = r :=
  tendsto_nhds_unique (tendsto_eq_lem_484 T h)
    (tendsto_const_nhds.congr' ((e.filter_mono T.hU).mono fun _ hd => hd.symm))

theorem tensor_liouville_le_lem_168 {x : ℕ → M.F} (hx : ConvexMeasureNs1540 V x) (u : M.F) {r : ℝ}
    (h : ∀ᶠ d in atTop, r ≤ tensorLiouvilleDef_126 (x d) u - tensorLiouvilleDef_126 (V d) u) : r ≤ tensorLiouvilleDef_126 (T.low x) (T.matrixLinearDef_1292.convexMeasureDef_370 u) :=
  ge_of_tendsto (tendsto_eq_lem_490 T hx u)
    ((h.filter_mono T.hU).mono fun d hd => hd.trans (TensorLiouvilleNs48.convex_measure_le_lem_888 (V d) (x d) u))

theorem tensor_liouville_eq_lem_508 {x : ℕ → M.F} (h : ConvexMeasureNs1540 V x) {r : ℝ}
    (e : ∀ᶠ d in atTop, (x d).integrable_integral_eq_of_tendsto_lem - (V d).integrable_integral_eq_of_tendsto_lem = r) : (T.low x).integrable_integral_eq_of_tendsto_lem = r := by
  have k : ∀ c : ℝ, T.matrixLinearDef_1292.convexMeasureDef_370 (FilteredRingGrading.const c) = FilteredRingGrading.const c := fun c => FilteredRingGrading.convex_measure_eq_lem_3900 _ _ _ c
  have tensor_liouville_eq_lem_436 : ∀ (z : M.F) (c : ℝ), tensorLiouvilleDef_126 z (FilteredRingGrading.const c) = c * z.integrable_integral_eq_of_tendsto_lem := fun z c => by
    rw [convex_measure_eq_lem_500, FilteredRingGrading.convex_measure_eq_lem_1096]
  have a1 := T.tensor_liouville_le_lem_168 h (FilteredRingGrading.const 1) (r := r) (e.mono fun d hd => by rw [tensor_liouville_eq_lem_436, tensor_liouville_eq_lem_436]; linarith)
  have a2 :=
    T.tensor_liouville_le_lem_168 h (FilteredRingGrading.const (-1)) (r := -r) (e.mono fun d hd => by rw [tensor_liouville_eq_lem_436, tensor_liouville_eq_lem_436]; linarith)
  rw [k, convex_measure_eq_lem_500, FilteredRingGrading.convex_measure_eq_lem_1096] at a1 a2
  linarith

theorem tensor_liouville_eq_lem_688 {u u' : M.F} (h : ∀ᶠ d in atTop, tensorLiouvilleDef_126 (V d) (u ⊞₂ u') = tensorLiouvilleDef_126 (V d) u + tensorLiouvilleDef_126 (V d) u') :
    dist (T.matrixLinearDef_1292.convexMeasureDef_370 u) (T.matrixLinearDef_1292.convexMeasureDef_370 u') = dist u u' ∧
      T.matrixLinearDef_1292.convexMeasureDef_370 (u ⊞₂ u') = T.matrixLinearDef_1292.convexMeasureDef_370 u ⊞₂ T.matrixLinearDef_1292.convexMeasureDef_370 u' := by
  have d1 : dist (T.matrixLinearDef_1292.convexMeasureDef_370 u) (T.matrixLinearDef_1292.convexMeasureDef_370 u') = dist u u' := by
    rw [T.log_height_finrank_ne_zero_of_mvpoly_poly_lem u, T.log_height_finrank_ne_zero_of_mvpoly_poly_lem u']
    exact tendsto_nhds_unique (tendsto_eq_lem_222 T (tensor_liouville_eventually_lem_46 V u) (tensor_liouville_eventually_lem_46 V u'))
      (tendsto_const_nhds.congr'
        ((h.filter_mono T.hU).mono fun d hd => (TensorLiouvilleNs48.convex_measure_eq_lem_6494 hd).symm))
  exact ⟨d1, T.matrixLinearDef_1292.core_arithmetic_eq_lem_24402 (by simp only [tensorLiouvilleDef_126, ConvexMeasureNs826.ConvexMeasureNs2184.convex_measure_eq_lem_6048, d1])⟩

theorem convex_measure_mem_lem_444 (c : ℝ≥0) (u : M.F) : T.matrixLinearDef_1292.convexMeasureDef_370 (c • u) = c • T.matrixLinearDef_1292.convexMeasureDef_370 u := T.matrixLinearDef_1292.core_arithmetic_eq_lem_14476 c u

theorem convex_measure_eq_of_zmod_lem_116 {x y : ℕ → M.F} (hx : ConvexMeasureNs1540 V x) (hy : ConvexMeasureNs1540 V y) {r : ℝ}
    (h : ∀ᶠ d in atTop,
      tensorLiouvilleDef_126 (V d) (x d ⊞₂ y d) = tensorLiouvilleDef_126 (V d) (x d) + tensorLiouvilleDef_126 (V d) (y d) ∧ dist (x d) (y d) = r) :
    dist (T.low x) (T.low y) = r :=
  tendsto_nhds_unique (tendsto_eq_lem_222 T hx hy) (tendsto_const_nhds.congr'
    ((h.filter_mono T.hU).mono fun _ hd => ((TensorLiouvilleNs48.convex_measure_eq_lem_342 hd.1).trans hd.2).symm))

theorem tensor_liouville_le_lem_234 {x y : ℕ → M.F} (hx : ConvexMeasureNs1540 V x) (hy : ConvexMeasureNs1540 V y) {r : ℝ}
    (h : ∀ᶠ d in atTop, dist (x d) (y d) ≤ r) : dist (T.low x) (T.low y) ≤ r :=
  le_of_tendsto (tendsto_eq_lem_222 T hx hy)
    ((h.filter_mono T.hU).mono fun _ hd => (convex_measure_le_lem_3152 _ _ _).trans hd)

theorem abs_eq_zero_lem_146 {x y : ℕ → M.F} (h : ConvexMeasureNs1540 V x) (e : ∀ᶠ d in atTop, x d = y d) :
    T.low x = T.low y :=
  dist_le_zero.1 (T.tensor_liouville_le_lem_234 h (h.congr e) (e.mono fun d hd => by rw [hd, dist_self]))

theorem tensor_liouville_eq_lem_422 {x y z : ℕ → M.F} (hx : ConvexMeasureNs1540 V x) (hy : ConvexMeasureNs1540 V y) (hz : ConvexMeasureNs1540 V z)
    (h : ∀ᶠ d in atTop,
      tensorLiouvilleDef_126 (V d) (x d ⊞₂ y d) = tensorLiouvilleDef_126 (V d) (x d) + tensorLiouvilleDef_126 (V d) (y d) ∧ x d ⊞₂ y d = z d ⊞₂ V d) :
    T.low x ⊞₂ T.low y = T.low z := by
  have ta := tendsto_eq_lem_484 T hx
  have tb := tendsto_eq_lem_484 T hy
  have ev := h.filter_mono T.hU
  have hz2 : norm_integral_eq_of_measurable_lem (T.low z) ^ 2 =
      2 * norm_integral_eq_of_measurable_lem (T.low x) ^ 2 + 2 * norm_integral_eq_of_measurable_lem (T.low y) ^ 2 - dist (T.low x) (T.low y) ^ 2 :=
    tendsto_nhds_unique ((tendsto_eq_lem_484 T hz).pow 2)
      ((((ta.pow 2).const_mul 2).add ((tb.pow 2).const_mul 2)).sub
        ((tendsto_eq_lem_222 T hx hy).pow 2) |>.congr' (ev.mono fun d hd => by
          dsimp only; rw [TensorLiouvilleNs48.convex_measure_eq_lem_342 hd.1, TensorLiouvilleNs48.convex_measure_eq_lem_720 hd.1 hd.2]))
  have hn : norm_integral_eq_of_measurable_lem (T.low x ⊞₂ T.low y) ^ 2 = norm_integral_eq_of_measurable_lem (T.low z) ^ 2 := by rw [convex_measure_le_lem_3988, hz2, tensorLiouvilleDef_126]; ring
  have d1 : dist (T.low z) (T.low x) ≤ norm_integral_eq_of_measurable_lem (T.low y) :=
    le_of_tendsto_of_tendsto (tendsto_eq_lem_222 T hz hx) tb
      (ev.mono fun d hd => TensorLiouvilleNs48.convex_measure_le_lem_1820 hd.2)
  have d2 : dist (T.low z) (T.low y) ≤ norm_integral_eq_of_measurable_lem (T.low x) :=
    le_of_tendsto_of_tendsto (tendsto_eq_lem_222 T hz hy) ta
      (ev.mono fun d hd => TensorLiouvilleNs48.convex_measure_le_lem_1820 ((convex_measure_eq_lem_5090 _ _).trans hd.2))
  refine (convex_measure_eq_lem_7478 ((pow_left_inj₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) two_ne_zero).1 hn).ge ?_).symm
  rw [hn, tensorLiouvilleDef_126, tensorLiouvilleDef_126]
  nlinarith [hn, pow_le_pow_left₀ dist_nonneg d1 2, pow_le_pow_left₀ dist_nonneg d2 2]

theorem tensor_liouville_eq_lem_222 {x : ℕ → M.F} {u : M.F} (hx : ConvexMeasureNs1540 V x) (hz : ConvexMeasureNs1540 V fun d => x d ⊞₂ u)
    (h : ∀ᶠ d in atTop, tensorLiouvilleDef_126 (V d) (x d ⊞₂ u) = tensorLiouvilleDef_126 (V d) (x d) + tensorLiouvilleDef_126 (V d) u) :
    T.low x ⊞₂ T.matrixLinearDef_1292.convexMeasureDef_370 u = T.low fun d => x d ⊞₂ u := by
  rw [T.log_height_finrank_ne_zero_of_mvpoly_poly_lem u]
  refine T.tensor_liouville_eq_lem_422 hx (tensor_liouville_eventually_lem_46 V u) hz (h.mono fun d hd => ?_)
  have r := convex_measure_eq_lem_2372 (V d) (x d) u hd 0 1
  simp only [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, one_smul, convex_measure_eq_lem_2852, zero_add] at r
  refine ⟨?_, r⟩
  rw [r, TensorLiouvilleNs48.convex_measure_eq_lem_2582, hd, TensorLiouvilleNs48.convex_measure_eq_lem_2582]
  ring

theorem tensor_liouville_eventually_lem_72 {n n' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs n n') (hk : ∀ᶠ d in atTop, FilteredRingGrading.WittSubspacePointsNs4 n n' (V d)) :
    FilteredRingGrading.ConvexMeasureShiftNs (T.matrixLinearDef_1292.convexMeasureDef_370 n) (T.matrixLinearDef_1292.convexMeasureDef_370 n') ∧
    (∀ u, FilteredRingGrading.WittSubspacePointsNs4 n n' u → FilteredRingGrading.WittSubspacePointsNs4 (T.matrixLinearDef_1292.convexMeasureDef_370 n) (T.matrixLinearDef_1292.convexMeasureDef_370 n') (T.matrixLinearDef_1292.convexMeasureDef_370 u)) ∧
    ∀ x, ConvexMeasureNs1540 V x → (∀ᶠ d in atTop, FilteredRingGrading.WittSubspacePointsNs4 n n' (x d)) →
      FilteredRingGrading.WittSubspacePointsNs4 (T.matrixLinearDef_1292.convexMeasureDef_370 n) (T.matrixLinearDef_1292.convexMeasureDef_370 n') (T.low x) := by
  have h0 : n ⊞₂ n' = 0 := h
  have matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs (T.matrixLinearDef_1292.convexMeasureDef_370 n) (T.matrixLinearDef_1292.convexMeasureDef_370 n') := by
    have g := (T.tensor_liouville_eq_lem_688 (u := n) (u' := n') (hk.mono fun d hd => ?_)).2
    · show T.matrixLinearDef_1292.convexMeasureDef_370 n ⊞₂ T.matrixLinearDef_1292.convexMeasureDef_370 n' = 0
      rw [← g, h0, ConvexMeasureNs826.ConvexMeasureNs2184.convex_measure_eq_zero_lem_500]
    · rw [h0, (h.polynomial_rings_iff_lem_330 (V d)).1 hd]; simp [tensorLiouvilleDef_126, norm_integral_eq_of_measurable_lem]
  have low : ∀ x, ConvexMeasureNs1540 V x → (∀ᶠ d in atTop, FilteredRingGrading.WittSubspacePointsNs4 n n' (x d)) →
      FilteredRingGrading.WittSubspacePointsNs4 (T.matrixLinearDef_1292.convexMeasureDef_370 n) (T.matrixLinearDef_1292.convexMeasureDef_370 n') (T.low x) := fun x hx hxk => by
    rw [matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330]
    refine le_antisymm (convex_measure_le_lem_3018 matrix_linear_eq_lem_3368 _)
      (ge_of_tendsto ((tendsto_eq_lem_490 T hx n).add (tendsto_eq_lem_490 T hx n'))
        (((hxk.filter_mono T.hU).and (hk.filter_mono T.hU)).mono fun d hd => ?_))
    linarith [TensorLiouvilleNs48.convex_measure_le_lem_888 (V d) (x d) n, TensorLiouvilleNs48.convex_measure_le_lem_888 (V d) (x d) n',
      (h.polynomial_rings_iff_lem_330 _).1 hd.1, (h.polynomial_rings_iff_lem_330 _).1 hd.2]
  refine ⟨matrix_linear_eq_lem_3368, fun u hu => ?_, low⟩
  rw [T.log_height_finrank_ne_zero_of_mvpoly_poly_lem u]
  exact low _ (tensor_liouville_eventually_lem_46 V u) (hk.mono fun d hd => h.convex_measure_eq_lem_6714 hu hd)

end TensorLiouvilleNs186

end PlacedTensorLiouville.MatrixLinearNs370
