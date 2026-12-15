module

public import Proofs.ConvexMeasure.ConvexMeasureNs110LatticeConvexMeasureLattice
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs20

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs110
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {K : Type} [Field K] {M N : ConvexMeasureNs826.{0} K} (c : ConvexMeasureNs2026.ConvexMeasureNs20 M)

theorem convex_measure_eq_lem_2986 (x : M.F) : FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 x) := fun _ => c.convex_measure_eq_lem_4312 _
theorem convex_measure_ne_zero_lem_220 {x : M.F} (h : FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' x) : c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 x = x :=
  FilteredRingGrading.ext (funext fun a => c.convex_measure_eq_lem_7164 (h a))

theorem convex_measure_prop_lem_434 {x : M.F} {B : ℝ} (hx : FilteredRingGrading.ConvexMeasureNs78 x B) {Λ : ℝ≥0} (h₀ : Λ ≠ 0) (hΛ : 2 * B ≤ Λ) :
    FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' (x ⊞₂ Λ • c.z) := fun s => by
  have pos : (0 : ℝ) < Λ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h₀)
  obtain ⟨low, high⟩ := convex_measure_le_lem_1740 hx (Λ • c.z) s
  rw [FilteredRingGrading.convex_measure_eq_lem_7182 h₀] at low high
  refine convex_measure_prop_lem_1466 c.matrix_linear_eq_lem_3368 fun a => ?_
  rw [c.int.1 a]
  rcases le_or_gt ⌈a⌉ ⌈(s - B) / Λ⌉ with le | lt
  · rw [c.int.1] at high
    exact .inl (high.trans (c.z.anti (Int.cast_le.2 le)))
  · refine .inr ((c.z.anti ?_).trans low)
    have h₁ : ((⌈(s - B) / Λ⌉ + 1 : ℤ) : ℝ) ≤ ⌈a⌉ := Int.cast_le.2 lt
    have h₂ := Int.le_ceil ((s - B) / Λ)
    have h₃ : (s + B) / Λ ≤ (s - B) / Λ + 1 := by
      rw [div_add_one pos.ne']
      exact div_le_div_of_nonneg_right (by linarith) pos.le
    push_cast at h₁
    linarith

theorem convex_measure_eq_lem_2260 {x : M.F} {B : ℝ} (hx : FilteredRingGrading.ConvexMeasureNs78 x B) {Λ : ℝ≥0} (h₀ : Λ ≠ 0) (hΛ : 2 * B ≤ Λ) :
    c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 x ⊞₂ Λ • c.z = x ⊞₂ Λ • c.z := by
  have fix : c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 (Λ • c.z) = Λ • c.z := by rw [c.core_arithmetic_le_of_poly_lem_2.core_arithmetic_eq_lem_14476, convex_measure_ne_zero_lem_220 c c.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3640]
  rw [← convex_measure_ne_zero_lem_220 c (convex_measure_prop_lem_434 c hx h₀ hΛ), c.core_arithmetic_le_of_poly_lem_2.core_arithmetic_eq_lem_24402, fix]
  rw [fix, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, c.convex_measure_eq_lem_5296]

theorem convex_measure_eq_lem_3500 (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (hd : FilteredRingGrading.ConvexMeasureShiftNs (d.convexMeasureDef_370 c.z) (d.convexMeasureDef_370 c.z')) {x : M.F} {B : ℝ≥0}
    (hx : FilteredRingGrading.ConvexMeasureNs78 x B) (hip : tensorLiouvilleDef_126 (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 c.z) = tensorLiouvilleDef_126 x c.z)
    (hk : FilteredRingGrading.WittSubspacePointsNs4 (d.convexMeasureDef_370 c.z) (d.convexMeasureDef_370 c.z') (d.convexMeasureDef_370 x)) : d.convexMeasureDef_370 (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 x) = d.convexMeasureDef_370 x := by
  obtain ⟨abs_le_lem_984, h_eq_hyp_7928, -⟩ := convex_measure_eq_lem_402 d hd (convex_measure_eq_lem_2986 c x)
  have box : ∀ (Λ : ℝ≥0) {y}, tensorLiouvilleDef_126 (d.convexMeasureDef_370 y) (d.convexMeasureDef_370 c.z) = tensorLiouvilleDef_126 y c.z →
      d.convexMeasureDef_370 (y ⊞₂ Λ • c.z) = d.convexMeasureDef_370 y ⊞₂ Λ • d.convexMeasureDef_370 c.z := fun Λ y hy => by
    rw [d.core_arithmetic_eq_lem_24402, d.core_arithmetic_eq_lem_14476]
    rw [d.core_arithmetic_eq_lem_14476, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, hy]
  refine (hd.smul (2 * B + 1)).witt_subspace_prop_lem_2 (hd.convex_measure_eq_lem_2440 abs_le_lem_984 _) (hd.convex_measure_eq_lem_2440 hk _) ?_
  rw [← box _ hip, ← box _ h_eq_hyp_7928, convex_measure_eq_lem_2260 c hx (by positivity) (by push_cast; linarith)]

theorem convex_measure_eq_lem_4542 (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (hd : FilteredRingGrading.ConvexMeasureShiftNs (d.convexMeasureDef_370 c.z) (d.convexMeasureDef_370 c.z')) {x : M.F}
    (hip : tensorLiouvilleDef_126 (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 c.z) ≤ tensorLiouvilleDef_126 x c.z) (hk : FilteredRingGrading.WittSubspacePointsNs4 (d.convexMeasureDef_370 c.z) (d.convexMeasureDef_370 c.z') (d.convexMeasureDef_370 x)) :
    d.convexMeasureDef_370 (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 x) = d.convexMeasureDef_370 x := by
  have clip : ∀ A : ℝ≥0, d.convexMeasureDef_370 (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 (x.convex_measure_le_lem_8 A)) = d.convexMeasureDef_370 (x.convex_measure_le_lem_8 A) := fun A => by
    refine convex_measure_eq_lem_3500 c d hd (FilteredRingGrading.convex_measure_prop_lem_1338 x A) ?_ (((convex_measure_eq_lem_5194 A x).core_arithmetic_le_of_poly_lem_2 d).polynomial_rings_prop_lem_2038 hd hk)
    rw [convex_measure_eq_lem_500, convex_measure_eq_lem_500 (x.convex_measure_le_lem_8 A)]
    exact (convex_measure_eq_lem_5194 A x).convex_measure_eq_lem_5296 d (by rwa [convex_measure_eq_lem_500, convex_measure_eq_lem_500 c.z])
  have lim := FilteredRingGrading.tendsto_abs_integral_eq_lem x
  exact tendsto_nhds_unique ((((d.convex_measure_le_lem_844.continuous.comp c.core_arithmetic_le_of_poly_lem_2.convex_measure_le_lem_844.continuous).tendsto x).comp lim).congr clip)
    ((d.convex_measure_le_lem_844.continuous.tendsto x).comp lim)

theorem convex_measure_eq_lem_4930 {G : Type} [Group G] (a : ConvexMeasureNs1594 G M) (g : G) (h : a.convexMeasureDef_370 g c.z = c.z) (h' : a.convexMeasureDef_370 g c.z' = c.z')
    (ι : Type) [Fintype ι] (S : M.Sub ι) :
    c.core_arithmetic_le_of_poly_lem_2.matrixLinearDef_1292 ι ((a.hom g).app ι S) = (a.hom g).app ι (c.core_arithmetic_le_of_poly_lem_2.matrixLinearDef_1292 ι S) := by
  have sum : ∀ {y : M.F}, a.convexMeasureDef_370 g y = y → ∀ t,
      (a.hom g).app ι (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun _ => y.step t) = ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun _ => y.step t := fun {y} hy t => by
    have step : (a.hom g).app Unit (y.step t) = y.step t := congrArg (fun w : M.F => w.step t) hy
    refine (OrderIso.map_iInf (α := M.Sub ι) (β := M.Sub ι) (a.toConvexMeasureNs1594.matrixLinearDef_48 g ι) _).trans (iInf_congr fun j => ?_)
    exact ((a.hom g).matrix_fld_26 _ _).trans (congrArg _ step)
  refine Eq.trans (iSup_congr fun m => ?_)
    (OrderIso.map_iSup (α := M.Sub ι) (β := M.Sub ι) (a.toConvexMeasureNs1594.matrixLinearDef_48 g ι) _).symm
  rw [CoreArithmeticNs170.ConvexMeasureNs1594.matrix_linear_eq_lem_2966, (a.hom g).matrix_linear_eq_lem_1646, (a.hom g).matrix_linear_eq_lem_1716, (a.hom g).matrix_linear_eq_lem_1646, sum h, sum h, sum h']

structure ConvexMeasureNs538 (b b' : M.F) (k : ℕ) (c : ConvexMeasureNs2026.ConvexMeasureNs20 M) : Prop where
  z : c.z = ConvexMeasureNs2026.convex_measure_eq_lem_3002 (k * k) ((k : ℝ≥0) • b)
  polynomial_rings_prop_lem_2038 : ∀ x, FilteredRingGrading.WittSubspacePointsNs4 b b' x → FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' x

theorem convex_measure_exists_lem_200 {b b' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs b b') {k : ℕ} (hk : k ≠ 0) : ∃ c, ConvexMeasureNs538 b b' k c := by
  obtain ⟨c, -, hz, polynomial_rings_prop_lem_2038⟩ := ConvexMeasureNs2026.convex_measure_eq_lem_7418 h (δ := (k : ℝ≥0)⁻¹) (by positivity) 0 (k * k)
  rw [inv_inv, FilteredRingGrading.convex_measure_eq_lem_2798] at hz
  exact ⟨c, hz, fun x hx a => polynomial_rings_prop_lem_2038 _ (hx a)⟩

theorem convex_measure_ne_zero_lem_48 (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (R : ℕ) (x : M.F) : d.convexMeasureDef_370 (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R x) = ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (d.convexMeasureDef_370 x) :=
  congrArg (FilteredRingGrading.convex_measure_prop_lem 1 0 one_pos) (FilteredRingGrading.convex_measure_eq_lem_3446 _ _ _ R x)

namespace ConvexMeasureNs538
variable {c} {b b' : M.F} {k : ℕ} (hc : ConvexMeasureNs538 b b' k c) (h : FilteredRingGrading.ConvexMeasureShiftNs b b') (hk : k ≠ 0)
include hc hk

theorem convex_measure_le_lem_1932 : ConvexMeasureLatticeNs2 c.z b := fun a => by
  rw [hc.z, ConvexMeasureNs2026.convex_measure_eq_lem_3002, FilteredRingGrading.convex_measure_eq_lem_5548, FilteredRingGrading.convex_measure_le_lem_2954, FilteredRingGrading.convex_measure_eq_lem_7182 (Nat.cast_ne_zero.2 hk)]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]

theorem integral_le_lem : dist ((k : ℝ≥0)⁻¹ • c.z) b ≤ √M.mass_2 / k + dist b (b.convex_measure_le_lem_8 k) := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  have round : dist ((k : ℝ≥0)⁻¹ • c.z) (b.convex_measure_le_lem_8 k) ≤ √M.mass_2 / k := by
    have := FilteredRingGrading.convex_measure_le_lem_3330 (θ := 0) one_pos ((k : ℝ≥0) • b.convex_measure_le_lem_8 k)
    conv_lhs => rw [← inv_smul_smul₀ hk' (b.convex_measure_le_lem_8 k)]
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, hc.z, ConvexMeasureNs2026.convex_measure_eq_lem_3002, Nat.cast_mul, convex_measure_lt_lem_226 hk', dist_comm, div_eq_inv_mul]
    rw [one_mul] at this
    exact mul_le_mul_of_nonneg_left this (by positivity)
  linarith [dist_triangle_right ((k : ℝ≥0)⁻¹ • c.z) b (b.convex_measure_le_lem_8 k)]

omit hk in
include h in
theorem abs_le_lem_984 : FilteredRingGrading.WittSubspacePointsNs4 b b' c.z ∧ FilteredRingGrading.WittSubspacePointsNs4 b b' c.z' :=
  convex_measure_prop_lem_638 h c.matrix_linear_eq_lem_3368 (hc.polynomial_rings_prop_lem_2038 b h.convex_measure_eq_lem_3640) (hc.polynomial_rings_prop_lem_2038 b' h.convex_measure_eq_lem_1652)

omit hk in
include h in
theorem dist_le' : dist ((k : ℝ≥0)⁻¹ • c.z') b' = dist ((k : ℝ≥0)⁻¹ • c.z) b :=
  convex_measure_eq_lem_4286 h (c.matrix_linear_eq_lem_3368.smul _) (h.convex_measure_eq_lem_3316 (hc.abs_le_lem_984 h).2 _) (c.matrix_linear_eq_lem_3368.convex_measure_eq_lem_2440 (hc.polynomial_rings_prop_lem_2038 b h.convex_measure_eq_lem_3640) _)

theorem core_arithmetic_le_of_poly_lem_2 (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (hd : FilteredRingGrading.ConvexMeasureShiftNs (d.convexMeasureDef_370 b) (d.convexMeasureDef_370 b')) :
    ∃ e, ConvexMeasureNs538 (d.convexMeasureDef_370 b) (d.convexMeasureDef_370 b') k e ∧ e.z = d.convexMeasureDef_370 c.z ∧ e.z' = d.convexMeasureDef_370 c.z' := by
  obtain ⟨e, he⟩ := convex_measure_exists_lem_200 hd hk
  have hz : e.z = d.convexMeasureDef_370 c.z := by rw [he.z, hc.z, convex_measure_ne_zero_lem_48, d.core_arithmetic_eq_lem_14476]
  obtain ⟨abs_le_lem_984, hip, -⟩ := convex_measure_eq_lem_402 d hd (hc.abs_le_lem_984 (convex_measure_eq_lem_2786 d hd)).2
  have matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs (d.convexMeasureDef_370 c.z') (d.convexMeasureDef_370 c.z) :=
    convex_measure_prop_lem_106 d c.matrix_linear_eq_lem_3368.symm ((hc.convex_measure_le_lem_1932 hk).convex_measure_eq_lem_5296 d hip.le).le
  exact ⟨e, he, hz, (convex_measure_eq_lem_5682 e.matrix_linear_eq_lem_3368 (hz ▸ matrix_linear_eq_lem_3368.symm) (he.polynomial_rings_prop_lem_2038 _ abs_le_lem_984)).symm⟩

theorem convex_measure_eq_lem_4542 (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (hd : FilteredRingGrading.ConvexMeasureShiftNs (d.convexMeasureDef_370 b) (d.convexMeasureDef_370 b')) {x : M.F}
    (hip : tensorLiouvilleDef_126 (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 b) ≤ tensorLiouvilleDef_126 x b) (hx : FilteredRingGrading.WittSubspacePointsNs4 (d.convexMeasureDef_370 b) (d.convexMeasureDef_370 b') (d.convexMeasureDef_370 x)) :
    d.convexMeasureDef_370 (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 x) = d.convexMeasureDef_370 x := by
  obtain ⟨e, he, hz, hz'⟩ := hc.core_arithmetic_le_of_poly_lem_2 hk d hd
  exact ConvexMeasureNs110.convex_measure_eq_lem_4542 c d (hz ▸ hz' ▸ e.matrix_linear_eq_lem_3368) ((hc.convex_measure_le_lem_1932 hk).convex_measure_eq_lem_5296 d hip).le (hz ▸ hz' ▸ he.polynomial_rings_prop_lem_2038 _ hx)

omit hk in
include h in
theorem finrank_abs_zmod_ne_zero_lem {G : Type} [Group G] (a : ConvexMeasureNs1594 G M) (g : G) (hb : a.convexMeasureDef_370 g b = b) (hb' : a.convexMeasureDef_370 g b' = b') :
    a.convexMeasureDef_370 g c.z = c.z ∧ a.convexMeasureDef_370 g c.z' = c.z' := by
  have hz : a.convexMeasureDef_370 g c.z = c.z := by
    conv_rhs => rw [hc.z, ← hb]
    rw [hc.z]
    exact congrArg (FilteredRingGrading.convex_measure_prop_lem 1 0 one_pos) ((convex_measure_eq_lem_4680 _ _ _ _).trans (congrArg _ (convex_measure_eq_zero_lem_1064 _ _ _ _)))
  have matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs (a.convexMeasureDef_370 g c.z) (a.convexMeasureDef_370 g c.z') := (convex_measure_eq_lem_2072 _ _).2 c.matrix_linear_eq_lem_3368
  have abs_le_lem_984 : FilteredRingGrading.WittSubspacePointsNs4 (a.convexMeasureDef_370 g b) (a.convexMeasureDef_370 g b') (a.convexMeasureDef_370 g c.z') := (convex_measure_prop_lem_716 _ _).2 (hc.abs_le_lem_984 h).2
  rw [hz] at matrix_linear_eq_lem_3368
  rw [hb, hb'] at abs_le_lem_984
  exact ⟨hz, convex_measure_eq_lem_5682 c.matrix_linear_eq_lem_3368 matrix_linear_eq_lem_3368 (hc.polynomial_rings_prop_lem_2038 _ abs_le_lem_984)⟩
end ConvexMeasureNs538

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs110
