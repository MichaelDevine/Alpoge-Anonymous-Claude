module

public import Proofs.ConvexMeasure.ConvexMeasureNs110LatticeConvexMeasureLatticePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs20Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs110
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {K : Type} [Field K] {M N : ConvexMeasureNs826.{0} K} (c : ConvexMeasureNs2026.ConvexMeasureNs20 M)

theorem convex_measure_eq_lem_2986 (x : M.F) : FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 x) := fun a => c.convex_measure_eq_lem_4312 (x.step a)

theorem convex_measure_ne_zero_lem_220 {x : M.F} (h : FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' x) : c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 x = x :=
  FilteredRingGrading.ext (funext fun a => c.convex_measure_eq_lem_7164 (h a))

theorem convex_measure_prop_lem_434 {x : M.F} {B : ℝ} (hx : FilteredRingGrading.ConvexMeasureNs78 x B) {Λ : ℝ≥0} (h₀ : Λ ≠ 0)
    (hΛ : 2 * B ≤ Λ) : FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' (x ⊞₂ Λ • c.z) := fun s => by
  have pos : (0 : ℝ) < Λ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h₀)
  obtain ⟨lo, hi⟩ := convex_measure_le_lem_1740 hx (Λ • c.z) s
  rw [FilteredRingGrading.convex_measure_eq_lem_7182 h₀] at lo hi
  have abelian_heights_eq_lem_3072 : (s + B) / Λ ≤ (s - B) / Λ + 1 := by
    rw [div_add_one pos.ne', div_le_div_iff_of_pos_right pos]; linarith
  refine convex_measure_prop_lem_1466 c.matrix_linear_eq_lem_3368 fun a => ?_
  rcases le_or_gt a ⌈(s - B) / Λ⌉ with le | gt
  · exact .inl (hi.trans ((c.int.1 _).le.trans (c.z.anti le)))
  · have : ((⌈(s - B) / Λ⌉ : ℤ) : ℝ) + 1 ≤ ⌈a⌉ := by exact_mod_cast Int.lt_ceil.2 gt
    refine .inr ((c.int.1 a).le.trans ((c.z.anti ?_).trans lo))
    linarith [Int.le_ceil ((s - B) / Λ)]

theorem convex_measure_eq_lem_2260 {x : M.F} {B : ℝ} (hx : FilteredRingGrading.ConvexMeasureNs78 x B) {Λ : ℝ≥0} (h₀ : Λ ≠ 0)
    (hΛ : 2 * B ≤ Λ) : c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 x ⊞₂ Λ • c.z = x ⊞₂ Λ • c.z := by
  have hz := convex_measure_ne_zero_lem_220 c c.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3640
  rw [← convex_measure_ne_zero_lem_220 c (convex_measure_prop_lem_434 c hx h₀ hΛ), convex_measure_eq_lem_5672, convex_measure_eq_lem_6384, hz]
  rw [convex_measure_eq_lem_6384, hz, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, c.convex_measure_eq_lem_5296]

theorem convex_measure_eq_lem_3500 (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (hd : FilteredRingGrading.ConvexMeasureShiftNs (d.convexMeasureDef_370 c.z) (d.convexMeasureDef_370 c.z'))
    {x : M.F} {B : ℝ≥0} (hx : FilteredRingGrading.ConvexMeasureNs78 x B) (hip : tensorLiouvilleDef_126 (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 c.z) = tensorLiouvilleDef_126 x c.z)
    (hk : FilteredRingGrading.WittSubspacePointsNs4 (d.convexMeasureDef_370 c.z) (d.convexMeasureDef_370 c.z') (d.convexMeasureDef_370 x)) : d.convexMeasureDef_370 (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 x) = d.convexMeasureDef_370 x := by
  set Λ : ℝ≥0 := 2 * B + 1
  have kin := convex_measure_eq_lem_402 d hd (convex_measure_eq_lem_2986 c x)
  have e := congrArg d.convexMeasureDef_370 (convex_measure_eq_lem_2260 c hx (Λ := Λ) (by positivity) (by simp [Λ]))
  rw [convex_measure_eq_lem_5672 d (by rw [convex_measure_eq_lem_6384, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, kin.2.1]),
    convex_measure_eq_lem_5672 d (by rw [convex_measure_eq_lem_6384, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, hip]), convex_measure_eq_lem_6384] at e
  exact (hd.smul Λ).witt_subspace_prop_lem_2 (hd.convex_measure_eq_lem_2440 kin.1 Λ) (hd.convex_measure_eq_lem_2440 hk Λ) e

theorem convex_measure_eq_lem_4542 (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (hd : FilteredRingGrading.ConvexMeasureShiftNs (d.convexMeasureDef_370 c.z) (d.convexMeasureDef_370 c.z')) {x : M.F}
    (hip : tensorLiouvilleDef_126 (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 c.z) ≤ tensorLiouvilleDef_126 x c.z)
    (hk : FilteredRingGrading.WittSubspacePointsNs4 (d.convexMeasureDef_370 c.z) (d.convexMeasureDef_370 c.z') (d.convexMeasureDef_370 x)) : d.convexMeasureDef_370 (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 x) = d.convexMeasureDef_370 x := by
  have lim : Tendsto (fun n : ℕ => x.convex_measure_le_lem_8 n) atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.2 (by simpa only [dist_comm] using FilteredRingGrading.tendsto_abs_integral_eq_lem_2 x)
  have e (n : ℕ) : d.convexMeasureDef_370 (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 (x.convex_measure_le_lem_8 n)) = d.convexMeasureDef_370 (x.convex_measure_le_lem_8 n) := by
    have hs := convex_measure_eq_lem_5194 (n : ℝ≥0) x
    refine convex_measure_eq_lem_3500 c d hd (FilteredRingGrading.convex_measure_prop_lem_1338 x n) ?_ ((hs.core_arithmetic_le_of_poly_lem_2 d).polynomial_rings_prop_lem_2038 hd hk)
    rw [convex_measure_eq_lem_500, hs.convex_measure_eq_lem_5296 d (by rwa [convex_measure_eq_lem_500, convex_measure_eq_lem_500 c.z]), convex_measure_eq_lem_500]
  have l₁ := (((convex_measure_eq_lem_5392 d).continuous.comp (convex_measure_eq_lem_5392 c.core_arithmetic_le_of_poly_lem_2).continuous).tendsto x).comp lim
  exact tendsto_nhds_unique (l₁.congr e) (((convex_measure_eq_lem_5392 d).continuous.tendsto x).comp lim)

theorem convex_measure_eq_lem_4930 {G : Type} [Group G] (a : ConvexMeasureNs1594 G M) (g : G) (h : a.convexMeasureDef_370 g c.z = c.z)
    (h' : a.convexMeasureDef_370 g c.z' = c.z') (ι : Type) [Fintype ι] (S : M.Sub ι) :
    c.core_arithmetic_le_of_poly_lem_2.matrixLinearDef_1292 ι ((a.hom g).app ι S) = (a.hom g).app ι (c.core_arithmetic_le_of_poly_lem_2.matrixLinearDef_1292 ι S) := by
  have core_arithmetic_eq_lem_10620 (A : M.Sub Unit) : (a.hom g).app ι (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun _ : ι => A) =
      ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun _ => (a.hom g).app Unit A := by
    rw [ConvexMeasureNs2026.sum_eq_of_has_deriv_lem, ConvexMeasureNs2026.sum_eq_of_has_deriv_lem, ← CoreArithmeticNs170.ConvexMeasureNs1594.matrix_linear_eq_lem_2966, OrderIso.map_iInf]
    exact iInf_congr fun j => (a.hom g).matrix_fld_26 _ _
  have hz (m : ℝ) : (a.hom g).app Unit (c.z.step m) = c.z.step m := congrArg (FilteredRingGrading.step · m) h
  have hz' (m : ℝ) : (a.hom g).app Unit (c.z'.step m) = c.z'.step m := congrArg (FilteredRingGrading.step · m) h'
  show c.convexMeasureDef_810 ι _ = a.toConvexMeasureNs1594.matrixLinearDef_48 g ι (c.convexMeasureDef_810 ι S)
  simp only [ConvexMeasureNs2026.ConvexMeasureNs20.convexMeasureDef_810, OrderIso.map_iSup, OrderIso.map_inf, OrderIso.map_sup,
    CoreArithmeticNs170.ConvexMeasureNs1594.matrix_linear_eq_lem_2966, core_arithmetic_eq_lem_10620, hz, hz']

structure ConvexMeasureNs538 (b b' : M.F) (k : ℕ) (c : ConvexMeasureNs2026.ConvexMeasureNs20 M) : Prop where
  z : c.z = ConvexMeasureNs2026.convex_measure_eq_lem_3002 (k * k) ((k : ℝ≥0) • b)
  polynomial_rings_prop_lem_2038 : ∀ x, FilteredRingGrading.WittSubspacePointsNs4 b b' x → FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' x

theorem convex_measure_exists_lem_200 {b b' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs b b') {k : ℕ} (hk : k ≠ 0) :
    ∃ c, ConvexMeasureNs538 b b' k c := by
  obtain ⟨c, -, hz, hk'⟩ := ConvexMeasureNs2026.convex_measure_eq_lem_7418 h (inv_ne_zero (Nat.cast_ne_zero.2 hk)) 0 (k * k)
  exact ⟨c, by rw [hz, inv_inv, FilteredRingGrading.convex_measure_eq_lem_2798], fun x hx a => hk' _ (hx a)⟩

private theorem convex_measure_eq_lem_1470 {x : M.F} {y : N.F} (f : M.Sub Unit → N.Sub Unit) (ht : f ⊤ = ⊤)
    (hb : f ⊥ = ⊥) (h : ∀ a, y.step a = f (x.step a)) (R : ℕ) (a : ℝ) :
    (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R y).step a = f ((ConvexMeasureNs2026.convex_measure_eq_lem_3002 R x).step a) := by
  simp only [ConvexMeasureNs2026.convex_measure_eq_lem_3002, FilteredRingGrading.convex_measure_eq_lem_5548, FilteredRingGrading.convex_measure_le_lem_2954, h]
  split_ifs <;> simp [ht, hb]

theorem convex_measure_ne_zero_lem_48 (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (R : ℕ) (x : M.F) :
    d.convexMeasureDef_370 (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R x) = ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (d.convexMeasureDef_370 x) :=
  FilteredRingGrading.ext (funext fun a => (convex_measure_eq_lem_1470 _ (d.convex_measure_eq_lem_4392 Unit) d.matrix_eq_lem_420 (fun _ => rfl) R a).symm)

namespace ConvexMeasureNs538
variable {c} {b b' : M.F} {k : ℕ} (hc : ConvexMeasureNs538 b b' k c) (h : FilteredRingGrading.ConvexMeasureShiftNs b b') (hk : k ≠ 0)
include hc hk

theorem convex_measure_le_lem_1932 : ConvexMeasureLatticeNs2 c.z b := fun a => by
  rw [hc.z]
  simp only [ConvexMeasureNs2026.convex_measure_eq_lem_3002, FilteredRingGrading.convex_measure_eq_lem_5548, FilteredRingGrading.convex_measure_le_lem_2954]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨_, FilteredRingGrading.convex_measure_eq_lem_7182 (Nat.cast_ne_zero.2 hk) b _⟩), .inr (.inl rfl)]

theorem integral_le_lem : dist ((k : ℝ≥0)⁻¹ • c.z) b ≤ √M.mass_2 / k + dist b (b.convex_measure_le_lem_8 k) := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  have sum_ne_zero_of_abs_lem : dist ((k : ℝ≥0)⁻¹ • c.z) (b.convex_measure_le_lem_8 k) ≤ √M.mass_2 / k := by
    rw [← inv_smul_smul₀ hk' (b.convex_measure_le_lem_8 k), CoreArithmeticNs3666.convex_measure_eq_zero_lem, hc.z, ConvexMeasureNs2026.convex_measure_eq_lem_3002, Nat.cast_mul,
      convex_measure_lt_lem_226 hk', dist_comm, div_eq_inv_mul]
    push_cast
    exact mul_le_mul_of_nonneg_left ((FilteredRingGrading.convex_measure_le_lem_3330 one_pos _).trans_eq (one_mul _))
      (by positivity)
  linarith [dist_triangle ((k : ℝ≥0)⁻¹ • c.z) (b.convex_measure_le_lem_8 k) b, dist_comm b (b.convex_measure_le_lem_8 k)]

omit hk in
include h in
theorem abs_le_lem_984 : FilteredRingGrading.WittSubspacePointsNs4 b b' c.z ∧ FilteredRingGrading.WittSubspacePointsNs4 b b' c.z' :=
  convex_measure_prop_lem_638 h c.matrix_linear_eq_lem_3368 (hc.polynomial_rings_prop_lem_2038 b h.convex_measure_eq_lem_3640) (hc.polynomial_rings_prop_lem_2038 b' h.convex_measure_eq_lem_1652)

omit hk in
include h in
theorem dist_le' : dist ((k : ℝ≥0)⁻¹ • c.z') b' = dist ((k : ℝ≥0)⁻¹ • c.z) b :=
  convex_measure_eq_lem_4286 h (c.matrix_linear_eq_lem_3368.smul _) (h.convex_measure_eq_lem_3316 (hc.abs_le_lem_984 h).2 _)
    (c.matrix_linear_eq_lem_3368.convex_measure_eq_lem_2440 (hc.polynomial_rings_prop_lem_2038 b h.convex_measure_eq_lem_3640) _)

theorem core_arithmetic_le_of_poly_lem_2 (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (hd : FilteredRingGrading.ConvexMeasureShiftNs (d.convexMeasureDef_370 b) (d.convexMeasureDef_370 b')) :
    ∃ e, ConvexMeasureNs538 (d.convexMeasureDef_370 b) (d.convexMeasureDef_370 b') k e ∧ e.z = d.convexMeasureDef_370 c.z ∧ e.z' = d.convexMeasureDef_370 c.z' := by
  have matrix_le_lem_204 := convex_measure_eq_lem_402 d hd (hc.abs_le_lem_984 (convex_measure_eq_lem_2786 d hd)).2
  obtain ⟨e, he⟩ := convex_measure_exists_lem_200 hd hk
  have complexAnalyticDef_58 : e.z = d.convexMeasureDef_370 c.z := by rw [he.z, hc.z, convex_measure_ne_zero_lem_48, convex_measure_eq_lem_6384]
  refine ⟨e, he, complexAnalyticDef_58, (convex_measure_eq_lem_5682 e.matrix_linear_eq_lem_3368 ?_ (he.polynomial_rings_prop_lem_2038 _ matrix_le_lem_204.1)).symm⟩
  rw [complexAnalyticDef_58]
  exact convex_measure_prop_lem_106 d c.matrix_linear_eq_lem_3368 (by rw [convex_measure_eq_lem_500, (hc.convex_measure_le_lem_1932 hk).convex_measure_eq_lem_5296 d matrix_le_lem_204.2.1.le, convex_measure_eq_lem_500])

theorem convex_measure_eq_lem_4542 (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (hd : FilteredRingGrading.ConvexMeasureShiftNs (d.convexMeasureDef_370 b) (d.convexMeasureDef_370 b')) {x : M.F}
    (hip : tensorLiouvilleDef_126 (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 b) ≤ tensorLiouvilleDef_126 x b) (hx : FilteredRingGrading.WittSubspacePointsNs4 (d.convexMeasureDef_370 b) (d.convexMeasureDef_370 b') (d.convexMeasureDef_370 x)) :
    d.convexMeasureDef_370 (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 x) = d.convexMeasureDef_370 x := by
  obtain ⟨e, he, complexAnalyticDef_58, h_eq_hyp_2044⟩ := hc.core_arithmetic_le_of_poly_lem_2 hk d hd
  have ho := e.matrix_linear_eq_lem_3368
  have hk' := he.polynomial_rings_prop_lem_2038 _ hx
  rw [complexAnalyticDef_58, h_eq_hyp_2044] at ho hk'
  exact ConvexMeasureNs110.convex_measure_eq_lem_4542 c d ho ((hc.convex_measure_le_lem_1932 hk).convex_measure_eq_lem_5296 d hip).le hk'

omit hk in
include h in
theorem finrank_abs_zmod_ne_zero_lem {G : Type} [Group G] (a : ConvexMeasureNs1594 G M) (g : G) (hb : a.convexMeasureDef_370 g b = b)
    (hb' : a.convexMeasureDef_370 g b' = b') : a.convexMeasureDef_370 g c.z = c.z ∧ a.convexMeasureDef_370 g c.z' = c.z' := by
  have coreArithmeticDef_352 : a.convexMeasureDef_370 g ((k : ℝ≥0) • b) = (k : ℝ≥0) • b := by
    rw [ConvexMeasureNs1594.convexMeasureDef_370, convex_measure_eq_zero_lem_1064, ← ConvexMeasureNs1594.convexMeasureDef_370, hb]
  have hz : a.convexMeasureDef_370 g c.z = c.z := by
    rw [hc.z]
    exact FilteredRingGrading.ext (funext fun s => (convex_measure_eq_lem_1470 _ (CoreArithmeticNs170.Hom.matrix_linear_eq_lem_13016 _) (CoreArithmeticNs170.Hom.matrix_linear_eq_lem_9968 _)
      (fun t => (congrArg (FilteredRingGrading.step · t) coreArithmeticDef_352).symm) _ s).symm)
  have hw := (convex_measure_prop_lem_716 (a.hom g) (a.matrixLinearDef_900 g Unit)).2 (hc.abs_le_lem_984 h).2
  rw [← ConvexMeasureNs1594.convexMeasureDef_370, ← ConvexMeasureNs1594.convexMeasureDef_370, ← ConvexMeasureNs1594.convexMeasureDef_370, hb, hb'] at hw
  refine ⟨hz, convex_measure_eq_lem_5682 c.matrix_linear_eq_lem_3368 ?_ (hc.polynomial_rings_prop_lem_2038 _ hw)⟩
  rw [← hz]
  exact (convex_measure_eq_lem_2072 (a.hom g) (a.matrixLinearDef_900 g Unit)).2 c.matrix_linear_eq_lem_3368

end ConvexMeasureNs538

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs110
