module

public import Proofs.ConvexMeasure.MatrixLinearNs370DefectPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

section Central
variable {K : Type} [Field K] {G : Type} [Group G] {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 G M}

theorem ConvexMeasureNs1594.convex_measure_eq_lem_706 (a : ConvexMeasureNs1594 G M) (g : G) (x y : M.F) : tensorLiouvilleDef_126 (a.convexMeasureDef_370 g x) (a.convexMeasureDef_370 g y) = tensorLiouvilleDef_126 x y :=
  convex_measure_eq_lem_2520 _ _ x y

theorem ConvexMeasureNs1594.convex_measure_exists_lem_486 {u : M.F} (hu : ∀ g, a.convexMeasureDef_370 g u = u) (g : G) (x : M.F) :
    tensorLiouvilleDef_126 (a.convexMeasureDef_370 g x) u = tensorLiouvilleDef_126 x u := by
  rw [← a.convex_measure_eq_lem_706 g x u, hu]

theorem ConvexMeasureCentralNs.convex_measure_exists_lem_304 (hc : ConvexMeasureCentralNs a) {u : M.F} (hu : ∀ g, a.convexMeasureDef_370 g u = u) :
    ∃ (N : ConvexMeasureNs826.{0} K) (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
      (h : ∀ ι [Fintype ι] (A : M.Sub ι), ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app ι A) = ConvexMeasureNs826.matrixLinearDef_900 A) (n n' : N.F),
      FilteredRingGrading.ConvexMeasureShiftNs n n' ∧ norm_integral_eq_of_measurable_lem n = norm_integral_eq_of_measurable_lem u ∧ (∀ x, FilteredRingGrading.WittSubspacePointsNs4 n n' (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (h Unit) x)) ∧
        ∀ x, tensorLiouvilleDef_126 (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (h Unit) x) n = -tensorLiouvilleDef_126 x u := by
  obtain ⟨N, φ, h, v, core_arithmetic_eq_lem_15176, hk⟩ := hc u hu
  refine ⟨N, φ, h, v, ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (h Unit) u, core_arithmetic_eq_lem_15176.symm, ?_, fun x => (hk x).symm, fun x => ?_⟩
  · rw [(convex_measure_eq_lem_916 core_arithmetic_eq_lem_15176).1, convex_measure_eq_lem_3402]
  · linarith [(core_arithmetic_eq_lem_15176.polynomial_rings_iff_lem_330 _).1 (hk x), convex_measure_eq_lem_2520 φ (h Unit) x u]

theorem ConvexMeasureCentralNs.convex_measure_le_lem_562 (hc : ConvexMeasureCentralNs a) {u : M.F} (hu : ∀ g, a.convexMeasureDef_370 g u = u) (x y : M.F) :
    tensorLiouvilleDef_126 (x ⊞₂ y) u ≤ tensorLiouvilleDef_126 x u + tensorLiouvilleDef_126 y u := by
  obtain ⟨N, φ, h, n, n', hn, -, hk, hip⟩ := hc.convex_measure_exists_lem_304 hu
  have hs := hn.convex_measure_eq_lem_5946 (hk x) (hk y)
  simp only [← convex_measure_eq_lem_1150, convex_measure_eq_lem_500 n, hip] at hs
  linarith

theorem ConvexMeasureCentralNs.abs_le_lem_2148 (hc : ConvexMeasureCentralNs a) {u : M.F} (hu : ∀ g, a.convexMeasureDef_370 g u = u) {t : ℝ}
    (ht : 0 ≤ t) : ConvexMeasureNs650 {x | tensorLiouvilleDef_126 x u ≤ t} := by
  refine ⟨isClosed_le (by unfold tensorLiouvilleDef_126 norm_integral_eq_of_measurable_lem; fun_prop) continuous_const, fun x hx y hy s hs => ?_,
    ⟨0, by simpa using ht⟩⟩
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [convex_measure_eq_lem_7098 x y hs]
  refine (hc.convex_measure_le_lem_562 hu _ _).trans ?_
  rw [convex_measure_eq_lem_1146, convex_measure_eq_lem_1146, Real.coe_toNNReal _ (by linarith [hs.2]),
    Real.coe_toNNReal _ hs.1]
  nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 hs.2), mul_le_mul_of_nonneg_left hy hs.1]

end Central

section ArtinGaloisNs2320
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M}

theorem convex_measure_eq_lem_3340 (i j : ℕ) : (primeDef_232 p i j).1 (e p i) = e p j := by
  simp [primeDef_232]

theorem convex_measure_eq_lem_4770 (i j : ℕ) : IsAbsZmodEqPred2 (primeDef_232 p i j) (IsZmodEventuallyPred p i) = IsZmodEventuallyPred p j := by
  simp [primeDef_232]

theorem ConvexMeasureNs34.convex_measure_eq_lem_3572 (X : ConvexMeasureNs34 a) (n : ℕ) : a.convexMeasureDef_370 (primeDef_232 p 0 n) (X.f 0) = X.f n := by
  rw [X.prop_fld_178 _ _ (matrix_linear_ne_zero_lem 0), convex_measure_eq_lem_3340]

theorem ConvexMeasureNs34.zmod_ne_zero_lem_76 (X : ConvexMeasureNs34 a) (n : ℕ) : a.convexMeasureDef_370 (primeDef_232 p 0 n) (X.h 0) = X.h n :=
  (X.prop_fld_2368 _ _ (convex_measure_eq_lem_5268 0)).trans (congrArg X.H (convex_measure_eq_lem_4770 0 n))

theorem MatrixLinearNs2728.convex_measure_eq_lem_6356 {v : ArtinGaloisStruct14 p} (core_arithmetic_eq_lem_15176 : v ≠ 0) : ∃ g : MatrixLinearNs2728 p, g.1 (e p 0) = v := by
  obtain ⟨φ, hφ, hd⟩ := matrix_linear_eq_of_lin_indep_zmod_lem_18 (fun _ : Fin 1 => v) (linearIndependent_unique_iff.2 core_arithmetic_eq_lem_15176)
  obtain ⟨g, hg⟩ := MatrixLinearNs2728.zmod_eq_of_lin_indep_lem_2 (fun _ : Fin 1 => v) φ hφ hd
  exact ⟨g, by simpa using (hg 0).1⟩

theorem ConvexMeasureNs34.convex_measure_ne_zero_lem_52 (X : ConvexMeasureNs34 a) {u : M.F} (hu : ∀ g, a.convexMeasureDef_370 g u = u) :
    (∀ v ≠ 0, tensorLiouvilleDef_126 (X.F v) u ≤ 0) ∧ tensorLiouvilleDef_126 (X.h 0) u ≤ 0 := by
  have hF : ∀ v ≠ 0, tensorLiouvilleDef_126 (X.F v) u = tensorLiouvilleDef_126 (X.f 0) u := fun v core_arithmetic_eq_lem_15176 => by
    obtain ⟨g, rfl⟩ := MatrixLinearNs2728.convex_measure_eq_lem_6356 core_arithmetic_eq_lem_15176
    rw [← X.prop_fld_178 g _ (matrix_linear_ne_zero_lem 0), ConvexMeasureNs1594.convex_measure_exists_lem_486 hu]
  have hf := convex_measure_le_lem_2738 (fun n => (X.matrix_linear_eq_lem_12440 (Function.Embedding.refl ℕ) n).1.le)
    fun i => (hF _ (matrix_linear_ne_zero_lem _)).ge
  refine ⟨fun v core_arithmetic_eq_lem_15176 => (hF v core_arithmetic_eq_lem_15176).trans_le hf, convex_measure_le_lem_2738 (ξ := u)
    (fun n => (X.matrix_linear_eq_lem_12440 (Function.Embedding.refl ℕ) n).2.le) fun i => ?_⟩
  change _ ≤ tensorLiouvilleDef_126 (X.h i) u
  rw [← X.zmod_ne_zero_lem_76 i, ConvexMeasureNs1594.convex_measure_exists_lem_486 hu]

variable {w : M.F} (hw : ∀ g, a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) w = w)
include hw

theorem convex_measure_eq_lem_558 {g : MatrixLinearNs2728 p} {n : ℕ} (h : g.1 (e p 0) = e p n)
    (h' : IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 0) = IsZmodEventuallyPred p n) : a.convexMeasureDef_370 g w = a.convexMeasureDef_370 (primeDef_232 p 0 n) w := by
  have fix : ∀ k : MatrixLinearNs2728 p, k.1 (e p 0) = e p 0 → IsAbsZmodEqPred2 k (IsZmodEventuallyPred p 0) = IsZmodEventuallyPred p 0 →
      a.convexMeasureDef_370 k w = w := fun k h₁ h₂ => (matrix_linear_exists_lem_1080 k h₁ h₂).elim fun k' hk => hk ▸ hw k'
  have hs := fix (primeDef_232 p 0 n * primeDef_232 p 0 n) (by simp [primeDef_232, LinearEquiv.mul_apply])
    (by change IsAbsZmodEqPred2 (primeDef_232 p 0 n) (IsAbsZmodEqPred2 (primeDef_232 p 0 n) (IsZmodEventuallyPred p 0)) = _; simp [primeDef_232])
  have hg := fix (primeDef_232 p 0 n * g) (by simp [primeDef_232, LinearEquiv.mul_apply, h])
    (by change IsAbsZmodEqPred2 (primeDef_232 p 0 n) (IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 0)) = _; rw [h']; simp [primeDef_232])
  rw [ConvexMeasureNs1594.convex_measure_eq_lem_3448] at hs hg
  exact (convex_measure_eq_lem_5174 _ _).injective (hg.trans hs.symm)

theorem convex_measure_eq_lem_5038 {g : MatrixLinearNs2728 p} {m n : ℕ} (h : g.1 (e p m) = e p n)
    (h' : IsAbsZmodEqPred2 g (IsZmodEventuallyPred p m) = IsZmodEventuallyPred p n) :
    a.convexMeasureDef_370 g (a.convexMeasureDef_370 (primeDef_232 p 0 m) w) = a.convexMeasureDef_370 (primeDef_232 p 0 n) w := by
  rw [← ConvexMeasureNs1594.convex_measure_eq_lem_3448]
  exact convex_measure_eq_lem_558 hw (by simp [primeDef_232, LinearEquiv.mul_apply, h])
    (by change IsAbsZmodEqPred2 g (IsAbsZmodEqPred2 (primeDef_232 p 0 m) (IsZmodEventuallyPred p 0)) = _; simp [primeDef_232, h'])

theorem convex_measure_eq_lem_2584 : ConvexMeasureConeNs8 fun n => a.convexMeasureDef_370 (primeDef_232 p 0 n) w := fun i j =>
  ⟨a.convexMeasureDef_370 (primeDef_232 p i j), convex_measure_eq_lem_5174 _ _, convex_measure_eq_zero_lem_1064 _ _,
    fun _ => convex_measure_eq_lem_5038 hw (by simp [primeDef_232]) (by simp [primeDef_232])⟩

theorem convex_measure_eq_lem_758 (g : MatrixLinearNs2728 p) :
    a.convexMeasureDef_370 g (ArtinGaloisStruct2 fun n => a.convexMeasureDef_370 (primeDef_232 p 0 n) w) = ArtinGaloisStruct2 fun n => a.convexMeasureDef_370 (primeDef_232 p 0 n) w := by
  refine (convex_measure_eq_lem_2584 hw).convex_measure_eq_lem_230 (convex_measure_eq_lem_5174 _ _) ?_
  filter_upwards [g.2, MatrixLinearNs2728.matrix_linear_eventually_lem_62 g] with n h₁ h₂
  exact convex_measure_eq_lem_5038 hw h₁ h₂

theorem convex_measure_le_lem_4226 {z : M.F} (hz : ∀ g, a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) z = z) :
    tensorLiouvilleDef_126 z (a.convexMeasureDef_370 (primeDef_232 p 0 1) w) ≤ tensorLiouvilleDef_126 z (ArtinGaloisStruct2 fun n => a.convexMeasureDef_370 (primeDef_232 p 0 n) w) := by
  rw [convex_measure_eq_lem_500, convex_measure_eq_lem_500 z]
  refine (convex_measure_eq_lem_2584 hw).convex_measure_le_lem_2692 (eventually_atTop.2 ⟨1, fun n hn => le_of_eq ?_⟩)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hk : a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 (primeDef_232 p 0 k)) (a.convexMeasureDef_370 (primeDef_232 p 0 1) w) =
      a.convexMeasureDef_370 (primeDef_232 p 0 (k + 1)) w :=
    convex_measure_eq_lem_5038 hw (by rw [matrix_linear_iff_lem_708]; simp [primeDef_232]) (by rw [matrix_linear_iff_lem_708]; simp [primeDef_232])
  change _ = tensorLiouvilleDef_126 (a.convexMeasureDef_370 (primeDef_232 p 0 (k + 1)) w) z
  rw [← hk, ← ConvexMeasureNs1594.convex_measure_eq_lem_706 a (polynomial_rings_eq_lem_944 p matrixLinearDef_636 (primeDef_232 p 0 k)) (a.convexMeasureDef_370 (primeDef_232 p 0 1) w) z, hz]

end ArtinGaloisNs2320

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {X : ConvexMeasureNs34 a} {ε : ℝ} (Φ : TensorLiouvilleUltraNs X ε)

theorem TensorLiouvilleUltraNs.convex_measure_le_lem_2528 (hc : ConvexMeasureCentralNs a) (hΦ : Φ.CoreArithmeticNs50 ε) {u : M.F}
    (hu : ∀ g, a.convexMeasureDef_370 g u = u) : tensorLiouvilleDef_126 Φ.matrixLinearDef_486 u ≤ ε * norm_integral_eq_of_measurable_lem u := by
  obtain ⟨N, φ, h, n, n', hn, h_eq_hyp_2426, hk, hip⟩ := hc.convex_measure_exists_lem_304 hu
  have hX := X.convex_measure_ne_zero_lem_52 hu
  have st := hΦ N φ h n n' hn hk
  simp only [hip, h_eq_hyp_2426, Finset.sum_neg_distrib] at st
  have hsum : ∑ s, tensorLiouvilleDef_126 (X.F (absZmodDef_34 s)) u ≤ 0 :=
    Finset.sum_nonpos fun s _ => hX.1 _ (matrix_linear_ne_zero_of_zmod_lem_20 s)
  have hm : ∀ m, tensorLiouvilleDef_126 (Φ.H (e p m)) u ≤ ε * norm_integral_eq_of_measurable_lem u := fun m => by
    rw [← convex_measure_eq_lem_3340 0 m, ← Φ.prop_fld_2368 _ _ (matrix_linear_ne_zero_lem 0), ConvexMeasureNs1594.convex_measure_exists_lem_486 hu]
    linarith
  have hε : 0 ≤ ε := (abs_nonneg _).trans Φ.norm
  have hb : tensorLiouvilleDef_126 Φ.b u ≤ ε * norm_integral_eq_of_measurable_lem u :=
    Φ.convex_measure_eq_lem_6174.convex_measure_mem_lem_370 (hc.abs_le_lem_2148 hu (mul_nonneg hε (convex_measure_eq_zero_lem_728 u))) (Eventually.of_forall hm)
  refine (hc.convex_measure_le_lem_562 hu _ _).trans ?_
  rw [convex_measure_eq_lem_1146]
  linarith [mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg (((p : ℝ≥0) + 1) / 2)) hX.2]

theorem TensorLiouvilleUltraNs.convex_measure_eq_lem_6994 {ε' : ℝ} (Ψ : TensorLiouvilleUltraNs X.det_sum_exists_lem ε') (g : MatrixLinearNs2728 p) :
    a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) Ψ.matrixLinearDef_486 = Ψ.matrixLinearDef_486 := by
  have hΨ := Ψ.convex_measure_exists_lem_472 (tau_2 p g)
  rwa [ConvexMeasureNs1594.convex_measure_eq_lem_7254, matrix_linear_mem_lem_2100, matrix_linear_eq_lem_12294] at hΨ

end PlacedTensorLiouville.MatrixLinearNs370
