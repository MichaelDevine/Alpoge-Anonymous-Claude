module

public import Proofs.ConvexMeasure.MatrixLinearNs370Defect

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

section Central
variable {K : Type} [Field K] {G : Type} [Group G] {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 G M}

theorem ConvexMeasureNs1594.convex_measure_eq_lem_706 (a : ConvexMeasureNs1594 G M) (g : G) (x y : M.F) : tensorLiouvilleDef_126 (a.convexMeasureDef_370 g x) (a.convexMeasureDef_370 g y) = tensorLiouvilleDef_126 x y := convex_measure_eq_lem_2520 _ _ x y

theorem ConvexMeasureNs1594.convex_measure_exists_lem_486 {u : M.F} (hu : ∀ g, a.convexMeasureDef_370 g u = u) (g : G) (x : M.F) : tensorLiouvilleDef_126 (a.convexMeasureDef_370 g x) u = tensorLiouvilleDef_126 x u := by
  rw [← a.convex_measure_eq_lem_706 g x u, hu]

theorem ConvexMeasureCentralNs.convex_measure_exists_lem_304 (hc : ConvexMeasureCentralNs a) {u : M.F} (hu : ∀ g, a.convexMeasureDef_370 g u = u) :
    ∃ (N : ConvexMeasureNs826.{0} K) (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
      (h : ∀ ι [Fintype ι] (A : M.Sub ι), ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app ι A) = ConvexMeasureNs826.matrixLinearDef_900 A) (n n' : N.F),
      FilteredRingGrading.ConvexMeasureShiftNs n n' ∧ norm_integral_eq_of_measurable_lem n = norm_integral_eq_of_measurable_lem u ∧ (∀ x, FilteredRingGrading.WittSubspacePointsNs4 n n' (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (h Unit) x)) ∧
        ∀ x, tensorLiouvilleDef_126 (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (h Unit) x) n = -tensorLiouvilleDef_126 x u := by
  obtain ⟨N, φ, h, u', matrix_linear_eq_lem_3368, polynomial_rings_prop_lem_2038⟩ := hc u hu
  refine ⟨N, φ, h, u', _, (convex_measure_eq_lem_5090 _ _).trans matrix_linear_eq_lem_3368, ?_, fun x t => (add_comm _ _).trans (polynomial_rings_prop_lem_2038 x t), fun x => ?_⟩
  · rw [(convex_measure_eq_lem_916 matrix_linear_eq_lem_3368).1, convex_measure_eq_lem_3402]
  · have := (matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 (polynomial_rings_prop_lem_2038 x)
    rw [convex_measure_eq_lem_2520] at this
    linarith

theorem ConvexMeasureCentralNs.convex_measure_le_lem_562 (hc : ConvexMeasureCentralNs a) {u : M.F} (hu : ∀ g, a.convexMeasureDef_370 g u = u) (x y : M.F) :
    tensorLiouvilleDef_126 (x ⊞₂ y) u ≤ tensorLiouvilleDef_126 x u + tensorLiouvilleDef_126 y u := by
  obtain ⟨N, φ, h, n, n', -, -, -, e⟩ := hc.convex_measure_exists_lem_304 hu
  have := convex_measure_le_lem_3684 n (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (h Unit) x) (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (h Unit) y)
  simp only [← convex_measure_eq_lem_1150, convex_measure_eq_lem_500 n, e] at this
  linarith

theorem ConvexMeasureCentralNs.abs_le_lem_2148 (hc : ConvexMeasureCentralNs a) {u : M.F} (hu : ∀ g, a.convexMeasureDef_370 g u = u) {t : ℝ} (ht : 0 ≤ t) :
    ConvexMeasureNs650 {x | tensorLiouvilleDef_126 x u ≤ t} := by
  refine ⟨isClosed_le (cont_eq_lem_206.comp (continuous_id.prodMk continuous_const)) continuous_const,
    fun x hx y hy s hs => ?_, 0, by simpa using ht⟩
  have := hc.convex_measure_le_lem_562 hu ((1 - s).toNNReal • x) (s.toNNReal • y)
  rw [← convex_measure_eq_lem_7098 x y hs, convex_measure_eq_lem_1146, convex_measure_eq_lem_1146, Real.coe_toNNReal _ hs.1,
    Real.coe_toNNReal _ (sub_nonneg.2 hs.2)] at this
  have h₁ := mul_le_mul_of_nonneg_left (show tensorLiouvilleDef_126 x u ≤ t from hx) (sub_nonneg.2 hs.2)
  have h₂ := mul_le_mul_of_nonneg_left (show tensorLiouvilleDef_126 y u ≤ t from hy) hs.1
  change tensorLiouvilleDef_126 (polynomial_rings_eq_lem_2166 x y s) u ≤ t
  linarith
end Central

section ArtinGaloisNs2320
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M}

theorem convex_measure_eq_lem_3340 (i j : ℕ) : (primeDef_232 p i j).1 (e p i) = e p j := by
  rw [primeDef_232, matrix_linear_eq_lem_7648, Equiv.swap_apply_left]

theorem convex_measure_eq_lem_4770 (i j : ℕ) : IsAbsZmodEqPred2 (primeDef_232 p i j) (IsZmodEventuallyPred p i) = IsZmodEventuallyPred p j := by
  rw [primeDef_232, zmod_eq_lem_754, Equiv.swap_apply_left]

theorem ConvexMeasureNs34.convex_measure_eq_lem_3572 (X : ConvexMeasureNs34 a) (n : ℕ) : a.convexMeasureDef_370 (primeDef_232 p 0 n) (X.f 0) = X.f n := by
  rw [X.prop_fld_178 _ _ (matrix_linear_ne_zero_lem 0), convex_measure_eq_lem_3340]

theorem ConvexMeasureNs34.zmod_ne_zero_lem_76 (X : ConvexMeasureNs34 a) (n : ℕ) : a.convexMeasureDef_370 (primeDef_232 p 0 n) (X.h 0) = X.h n := by
  rw [X.prop_fld_2368 _ _ (convex_measure_eq_lem_5268 0)]
  exact congrArg X.H (convex_measure_eq_lem_4770 0 n)

theorem MatrixLinearNs2728.convex_measure_eq_lem_6356 {v : ArtinGaloisStruct14 p} (core_arithmetic_eq_lem_15176 : v ≠ 0) : ∃ g : MatrixLinearNs2728 p, g.1 (e p 0) = v := by
  obtain ⟨φ, hφ, h⟩ := matrix_linear_eq_of_lin_indep_zmod_lem_18 (fun _ : Fin 1 => v) (linearIndependent_unique_iff.2 core_arithmetic_eq_lem_15176)
  obtain ⟨g, hg⟩ := MatrixLinearNs2728.zmod_eq_of_lin_indep_lem_2 _ φ hφ h
  exact ⟨g, (hg 0).1⟩

theorem ConvexMeasureNs34.convex_measure_ne_zero_lem_52 (X : ConvexMeasureNs34 a) {u : M.F} (hu : ∀ g, a.convexMeasureDef_370 g u = u) :
    (∀ v ≠ 0, tensorLiouvilleDef_126 (X.F v) u ≤ 0) ∧ tensorLiouvilleDef_126 (X.h 0) u ≤ 0 := by
  have norm := fun n => X.matrix_linear_eq_lem_12440 (Function.Embedding.refl ℕ) n
  refine ⟨fun v core_arithmetic_eq_lem_15176 => ?_, convex_measure_le_lem_2738 (x := X.h) (ξ := u) (fun n => (norm n).2.le) fun n => ?_⟩
  · obtain ⟨g, rfl⟩ := MatrixLinearNs2728.convex_measure_eq_lem_6356 core_arithmetic_eq_lem_15176
    rw [← X.prop_fld_178 g _ (matrix_linear_ne_zero_lem 0), ConvexMeasureNs1594.convex_measure_exists_lem_486 hu]
    refine convex_measure_le_lem_2738 (x := X.f) (ξ := u) (fun n => (norm n).1.le) fun n => ?_
    rw [← X.convex_measure_eq_lem_3572 n, ConvexMeasureNs1594.convex_measure_exists_lem_486 hu]
  · rw [← X.zmod_ne_zero_lem_76 n, ConvexMeasureNs1594.convex_measure_exists_lem_486 hu]

variable {w : M.F} (hw : ∀ g, a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) w = w)
include hw

theorem convex_measure_eq_lem_558 {g : MatrixLinearNs2728 p} {n : ℕ} (h : g.1 (e p 0) = e p n) (h' : IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 0) = IsZmodEventuallyPred p n) :
    a.convexMeasureDef_370 g w = a.convexMeasureDef_370 (primeDef_232 p 0 n) w := by
  obtain ⟨g', e⟩ := matrix_linear_exists_lem_1080 ((primeDef_232 p 0 n)⁻¹ * g)
    ((primeDef_232 p 0 n).1.symm_apply_eq.2 (h.trans (convex_measure_eq_lem_3340 0 n).symm)) (LinearMap.ext fun v => by
      have h₁ := LinearMap.congr_fun h' ((primeDef_232 p 0 n).1 v)
      have h₂ := LinearMap.congr_fun (convex_measure_eq_lem_4770 0 n) ((primeDef_232 p 0 n).1 v)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h₁ h₂
      exact h₁.trans h₂.symm)
  rw [← mul_inv_cancel_left (primeDef_232 p 0 n) g, ConvexMeasureNs1594.convex_measure_eq_lem_3448, ← e, hw]

theorem convex_measure_eq_lem_5038 {g : MatrixLinearNs2728 p} {m n : ℕ} (h : g.1 (e p m) = e p n) (h' : IsAbsZmodEqPred2 g (IsZmodEventuallyPred p m) = IsZmodEventuallyPred p n) :
    a.convexMeasureDef_370 g (a.convexMeasureDef_370 (primeDef_232 p 0 m) w) = a.convexMeasureDef_370 (primeDef_232 p 0 n) w := by
  rw [← ConvexMeasureNs1594.convex_measure_eq_lem_3448]
  exact convex_measure_eq_lem_558 hw ((congrArg g.1 (convex_measure_eq_lem_3340 0 m)).trans h)
    ((congrArg (IsAbsZmodEqPred2 g) (convex_measure_eq_lem_4770 0 m)).trans h')

theorem convex_measure_eq_lem_2584 : ConvexMeasureConeNs8 fun n => a.convexMeasureDef_370 (primeDef_232 p 0 n) w := fun i j =>
  ⟨a.convexMeasureDef_370 (primeDef_232 p i j), convex_measure_eq_lem_5174 _ _, convex_measure_eq_zero_lem_1064 _ _, fun n =>
    convex_measure_eq_lem_5038 hw (matrix_linear_eq_lem_7648 _ _ n) (zmod_eq_lem_754 _ _ n)⟩

theorem convex_measure_eq_lem_758 (g : MatrixLinearNs2728 p) :
    a.convexMeasureDef_370 g (ArtinGaloisStruct2 fun n => a.convexMeasureDef_370 (primeDef_232 p 0 n) w) = ArtinGaloisStruct2 fun n => a.convexMeasureDef_370 (primeDef_232 p 0 n) w := by
  refine (convex_measure_eq_lem_2584 hw).convex_measure_eq_lem_230 (convex_measure_eq_lem_5174 _ _) ?_
  filter_upwards [g.2, MatrixLinearNs2728.matrix_linear_eventually_lem_62 g] with n h h' using convex_measure_eq_lem_5038 hw h h'

theorem convex_measure_le_lem_4226 {z : M.F} (hz : ∀ g, a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) z = z) :
    tensorLiouvilleDef_126 z (a.convexMeasureDef_370 (primeDef_232 p 0 1) w) ≤ tensorLiouvilleDef_126 z (ArtinGaloisStruct2 fun n => a.convexMeasureDef_370 (primeDef_232 p 0 n) w) := by
  rw [convex_measure_eq_lem_500 z (ArtinGaloisStruct2 _)]
  refine (convex_measure_eq_lem_2584 hw).convex_measure_le_lem_2692 ((eventually_ge_atTop 1).mono fun n hn => le_of_eq ?_)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e : polynomial_rings_eq_lem_944 p matrixLinearDef_636 (primeDef_232 p 0 n) = primeDef_232 p 1 (n + 1) := matrix_linear_iff_lem_708 matrixLinearDef_636 0 n
  rw [← a.convex_measure_eq_lem_706 (primeDef_232 p 1 (n + 1)), convex_measure_eq_lem_5038 hw (convex_measure_eq_lem_3340 1 _) (convex_measure_eq_lem_4770 1 _), ← e, hz, convex_measure_eq_lem_500]
end ArtinGaloisNs2320

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {X : ConvexMeasureNs34 a} {ε : ℝ} (Φ : TensorLiouvilleUltraNs X ε)

theorem TensorLiouvilleUltraNs.convex_measure_le_lem_2528 (hc : ConvexMeasureCentralNs a) (hΦ : Φ.CoreArithmeticNs50 ε) {u : M.F} (hu : ∀ g, a.convexMeasureDef_370 g u = u) :
    tensorLiouvilleDef_126 Φ.matrixLinearDef_486 u ≤ ε * norm_integral_eq_of_measurable_lem u := by
  obtain ⟨hF, hH⟩ := X.convex_measure_ne_zero_lem_52 hu
  have h₀ : tensorLiouvilleDef_126 Φ.H₀ u ≤ ε * norm_integral_eq_of_measurable_lem u := by
    obtain ⟨N, φ, h, n, n', matrix_linear_eq_lem_3368, norm, polynomial_rings_prop_lem_2038, e⟩ := hc.convex_measure_exists_lem_304 hu
    have pos := hΦ N φ h n n' matrix_linear_eq_lem_3368 polynomial_rings_prop_lem_2038
    simp only [e, norm] at pos
    have : 0 ≤ ∑ s, -tensorLiouvilleDef_126 (X.F (absZmodDef_34 s)) u := Finset.sum_nonneg fun s _ => neg_nonneg.2 (hF _ (matrix_linear_ne_zero_of_zmod_lem_20 s))
    linarith
  have hb : tensorLiouvilleDef_126 Φ.b u ≤ ε * norm_integral_eq_of_measurable_lem u := by
    refine Φ.convex_measure_eq_lem_6174.convex_measure_mem_lem_370 (hc.abs_le_lem_2148 hu (mul_nonneg ((abs_nonneg _).trans Φ.norm) (convex_measure_eq_zero_lem_728 u)))
      (.of_forall fun n => ?_)
    have e : a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 (primeDef_232 p 0 n)) Φ.H₀ = Φ.H (e p n) := by
      rw [Φ.prop_fld_2368 _ _ (matrix_linear_ne_zero_lem 0), convex_measure_eq_lem_3340]
    rwa [Set.mem_ofPred_eq, ← e, ConvexMeasureNs1594.convex_measure_exists_lem_486 hu]
  have := hc.convex_measure_le_lem_562 hu Φ.b ((((p : ℝ≥0) + 1) / 2) • X.h 0)
  rw [convex_measure_eq_lem_1146] at this
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg (((p : ℝ≥0) + 1) / 2)) hH
  exact this.trans (by linarith)

theorem TensorLiouvilleUltraNs.convex_measure_eq_lem_6994 {ε' : ℝ} (Ψ : TensorLiouvilleUltraNs X.det_sum_exists_lem ε') (g : MatrixLinearNs2728 p) : a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) Ψ.matrixLinearDef_486 = Ψ.matrixLinearDef_486 := by
  have := Ψ.convex_measure_exists_lem_472 (tau_2 p g)
  rwa [ConvexMeasureNs1594.convex_measure_eq_lem_7254, matrix_linear_mem_lem_2100, matrix_linear_eq_lem_12294] at this

end PlacedTensorLiouville.MatrixLinearNs370
