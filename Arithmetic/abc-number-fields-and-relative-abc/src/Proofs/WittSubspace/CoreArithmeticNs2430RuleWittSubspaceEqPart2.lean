import Proofs.CoreArithmetic.CoreArithmeticNs2430CoreArithmetic1952Part2

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm

namespace WittSubspaceRuleNs6

variable {p : ℕ} [Fact p.Prime]

theorem witt_subspace_eq_lem_1634 : Countable (MatrixLinearNs370.AlgClosureLoc6 p) := by
  have h := Algebra.IsAlgebraic.cardinalMk_le_max (ZMod p) (MatrixLinearNs370.AlgClosureLoc6 p)
  rw [max_eq_right Cardinal.mk_le_aleph0] at h
  exact Cardinal.mk_le_aleph0_iff.1 h

theorem matrix_eq_lem_2976 {σ : Type} [Fintype σ] [DecidableEq σ] : IsFrame (1 : Matrix σ σ (WittSubspaceNs46 p)) := by
  rw [IsFrame, Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrFun hg i
  simpa [Matrix.one_apply, apply_ite (fun x : WittSubspaceNs46 p => x.coeff 0), Finset.sum_apply] using h

theorem witt_subspace_prop_of_matrix_lem_40 {A σ : Type} [Fintype σ] [DecidableEq σ] {w : Matrix σ A (WittSubspaceNs46 p)} {α γ : σ} (hαγ : α ≠ γ)
    (t : WittSubspaceNs46 p) (hw : IsFrame w) : IsFrame (matrixZmodMatrixDef_14 α γ t w) := by
  rw [IsFrame, Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ x l, (matrixZmodMatrixDef_14 α γ t w x l).coeff 0 =
      (w x l).coeff 0 + if x = α then t.coeff 0 * (w γ l).coeff 0 else 0 := fun x l => by
    simp [matrixZmodMatrixDef_14, matrixMatrixDef_234, WittVector.add_coeff_zero, apply_ite (fun x : WittSubspaceNs46 p => x.coeff 0),
      WittVector.mul_coeff_zero, eq_comm]
  have key := hw (g + Pi.single γ (g α * t.coeff 0)) (by
    rw [← hg]
    funext l
    simp only [row, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, add_mul, mul_add,
      Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.single_apply,
      ite_mul, zero_mul]
    ring)
  have hα : g α = 0 := by simpa [Pi.single_apply, hαγ] using key α
  intro x
  by_cases hx : x = γ
  · subst hx; simpa [hα] using key x
  · simpa [Pi.single_apply, hx] using key x

theorem matrix_eq_lem_2594 {A σ : Type} [Fintype σ] [DecidableEq σ] (w : Matrix σ A (WittSubspaceNs46 p)) (α γ : σ) (t : WittSubspaceNs46 p) :
    matrixZmodMatrixDef_14 α γ t (1 : Matrix σ σ (WittSubspaceNs46 p)) * w = matrixZmodMatrixDef_14 α γ t w := by
  ext x l
  simp [matrixZmodMatrixDef_14, matrixMatrixDef_234, Matrix.mul_apply, add_mul, Finset.sum_add_distrib, Matrix.one_apply, ite_mul]

theorem witt_subspace_prop_lem_170 {K : Type} [Field K] [Infinite K] {Λ : ConvexMeasureNs2026.ConvexMeasureNs412 K} {M N : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) (c : ConvexMeasureNs2026.ConvexMeasureNs1422 Λ M) :
    (c.hom φ hφ).PolynomialRingsNs64 ≤ c.PolynomialRingsNs64 :=
  MeasureTheory.lintegral_mono fun a => ConvexMeasureNs2026.ConvexMeasureNs1758.convex_measure_le_lem_2832 φ hφ (c.step a)

def IsWittSubspaceLePred14 {X : Type} [Zero X] (y : MatrixLinearNs370.AlgClosureLoc6 p → X) (v : OnePoint (MatrixLinearNs370.AlgClosureLoc6 p)) : X := v.elim 0 y

theorem card_prop_lem_98 {M : ConvexMeasureNs826.{0} (MatrixLinearNs370.AlgClosureLoc6 p)} (T : Finset (MatrixLinearNs370.AlgClosureLoc6 p)) (hT : T.Nonempty)
    (y : MatrixLinearNs370.AlgClosureLoc6 p → M.F) {r δ D : ℝ} (hr : 0 ≤ r) (hy : ∀ t ∈ T, norm_integral_eq_of_measurable_lem (y t) = r)
    {c : ConvexMeasureNs2026.ConvexMeasureNs1422 (ConvexMeasureNs2026.ConvexMeasureNs412.convexMeasureDef_12 (MatrixLinearNs370.AlgClosureLoc6 p) p) M} (hc : c.ConvexMeasureNs310) (matrix_linear_eq_lem_5466 : c.matrix_linear_le_lem_12 ≤ D) (hn : norm_integral_eq_of_measurable_lem c = r)
    (hcon : ∀ t ∈ T, r ^ 2 - δ ≤ ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_lem_46 (t : OnePoint (MatrixLinearNs370.AlgClosureLoc6 p)) (y t) c) :
    dist c (((T.card : ℝ≥0)⁻¹) • MatrixLinearNs370.submoduleDef p (T.map ⟨((↑) : MatrixLinearNs370.AlgClosureLoc6 p → OnePoint (MatrixLinearNs370.AlgClosureLoc6 p)),
      OnePoint.coe_injective⟩) (IsWittSubspaceLePred14 y)) ^ 2 ≤ 2 * δ + 2 * D / T.card := by
  set N := T.map ⟨((↑) : MatrixLinearNs370.AlgClosureLoc6 p → OnePoint (MatrixLinearNs370.AlgClosureLoc6 p)), OnePoint.coe_injective⟩
  set h := MatrixLinearNs370.submoduleDef p N (IsWittSubspaceLePred14 y)
  have H := MatrixLinearNs370.convex_measure_eq_lem_3984 p N (IsWittSubspaceLePred14 y)
  have hm : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hsum : ∀ ξ : ConvexMeasureNs2026.ConvexMeasureNs1422 (ConvexMeasureNs2026.ConvexMeasureNs412.convexMeasureDef_12 (MatrixLinearNs370.AlgClosureLoc6 p) p) M,
      ConvexMeasureNs2026.ConvexMeasureNs1422.PolynomialRingsLemmasNs N (IsWittSubspaceLePred14 y) ξ = ∑ t ∈ T, ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_lem_46 (t : OnePoint (MatrixLinearNs370.AlgClosureLoc6 p)) (y t) ξ - ξ.matrix_linear_le_lem_12 := fun ξ => by
    simp only [ConvexMeasureNs2026.ConvexMeasureNs1422.PolynomialRingsLemmasNs, N, Finset.sum_map]
    rfl
  have low : T.card * (r ^ 2 - δ) - D ≤ tensorLiouvilleDef_126 c h := by
    have le := H.le c hc
    rw [hsum] at le
    have s := Finset.sum_le_sum hcon
    rw [Finset.sum_const, nsmul_eq_mul] at s
    linarith
  have up : norm_integral_eq_of_measurable_lem h ≤ T.card * r := by
    have e := H.eq
    rw [hsum] at e
    have artin_galois_eq_lem_548 : ∀ t ∈ T, ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_lem_46 (t : OnePoint (MatrixLinearNs370.AlgClosureLoc6 p)) (y t) h ≤ r * norm_integral_eq_of_measurable_lem h := fun t ht => by
      have l := ConvexMeasureNs2026.ConvexMeasureNs1422.matrix_linear_le_lem_2242 h (t : OnePoint (MatrixLinearNs370.AlgClosureLoc6 p)) (y t) 0
      rw [ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_zero_lem_968, show dist (y t) 0 = norm_integral_eq_of_measurable_lem (y t) from rfl, hy t ht] at l
      linarith
    have s := Finset.sum_le_sum artin_galois_eq_lem_548
    rw [Finset.sum_const, nsmul_eq_mul] at s
    have core_arithmetic_eq_lem_22818 : 0 ≤ h.matrix_linear_le_lem_12 := ENNReal.toReal_nonneg
    have n0 := convex_measure_eq_zero_lem_728 h
    nlinarith [mul_nonneg hm.le hr]
  set u := ((T.card : ℝ≥0)⁻¹) • h
  have nu : norm_integral_eq_of_measurable_lem u ≤ r := by
    rw [convex_measure_eq_lem_6884, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hm]
    exact up
  have val_eq_of_prime_lem_22 : tensorLiouvilleDef_126 c u = (T.card : ℝ)⁻¹ * tensorLiouvilleDef_126 c h := by
    rw [convex_measure_eq_lem_500, convex_measure_eq_lem_1146, NNReal.coe_inv, NNReal.coe_natCast, convex_measure_eq_lem_500]
  have h_card_le_hyp_344 : r ^ 2 - δ - D / T.card ≤ tensorLiouvilleDef_126 c u := by
    rw [val_eq_of_prime_lem_22, le_inv_mul_iff₀ hm]
    have : (T.card : ℝ) * (r ^ 2 - δ - D / T.card) = T.card * (r ^ 2 - δ) - D := by field_simp
    linarith
  rw [abs_le_lem_16, hn]
  have := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 u) nu 2
  have two : 2 * D / T.card = 2 * (D / T.card) := by ring
  linarith

section Rule
variable [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ζ : SchemesCurvesNs758 W n} {ξ : MatrixZmodStruct10 W n} {κ : ℝ}

def MatrixZmodStruct4 (ξ : MatrixZmodStruct10 W n) (κ : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → towerBound → ZMod (p ^ n)) (α γ : A) (j : Fin n)
    (F : Finset (MatrixLinearNs370.AlgClosureLoc6 p)), α ≠ γ → MatrixLinearNs1134 (fun ω α => Z α ω) →
    ∃ c, MvpolyPolyStruct304 ξ κ Z (1 : Matrix A A (WittSubspaceNs46 p)) α γ (coreArithmeticDef_1952 α γ j) F c

theorem witt_subspace_eq_of_matrix_zmod_lem (hR : MatrixSumZmodStruct8 ζ ξ κ) {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype σ] [DecidableEq σ] (Z : A → towerBound → ZMod (p ^ n)) (Z' : A' → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p))
    (w' : Matrix σ A' (WittSubspaceNs46 p)) (a : σ × Fin n → ℝ≥0) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω)) (hZ' : MatrixLinearNs1134 (fun ω α => Z' α ω))
    (hw : IsFrame w) (hw' : IsFrame w') : norm_integral_eq_of_measurable_lem (ξ Z w a) = norm_integral_eq_of_measurable_lem (ξ Z' w' a) := by
  have e := (hR.gram Z w a a IsConvexMeasureExistsPred82 hw).trans (hR.gram Z' w' a a hZ' hw').symm
  rw [convex_measure_eq_zero_lem_266, convex_measure_eq_zero_lem_266] at e
  exact (pow_left_inj₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) two_ne_zero).1 e

omit [NeZero p] in
theorem witt_subspace_le_lem_242 (lim : CoreArithmeticNs2248) {x y : W.M.F} {ε : ℝ} (hε : 0 ≤ ε) (h : MatrixLinearNs1650.MatrixLinearExpansionNs x y ε) :
    dist x y ≤ ε :=
  (lim p W.M fun _ => x).2.2 x y ε W.mass hε h

theorem witt_teichmuller_eq_of_matrix_coeff_lem (lim : CoreArithmeticNs2248) (matrix_linear_mem_lem_1702 : IsMatrixZmodExistsPred6 ξ) (submodule_eq_lem_354 : MatrixZmodStruct4 ξ κ) {A σ : Type} [Fintype A]
    [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p)) {α γ : σ}
    (j : Fin n) (hαγ : α ≠ γ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω)) (hw : IsFrame w) (t : MatrixLinearNs370.AlgClosureLoc6 p) (t' : WittSubspaceNs46 p)
    (ht : t'.coeff 0 = t) :
    ξ Z (matrixZmodMatrixDef_14 α γ t' w) (coreArithmeticDef_1952 α γ j) =
      ξ Z (matrixZmodMatrixDef_14 α γ (WittVector.teichmuller p t) w) (coreArithmeticDef_1952 α γ j) := by
  obtain ⟨E, hE, sum_ne_zero_of_abs_lem⟩ := matrix_linear_mem_lem_1702 (I := Bool) (τ := fun _ => σ) Z w
    (fun b => matrixZmodMatrixDef_14 α γ (if b then t' else WittVector.teichmuller p t) 1) (fun _ => coreArithmeticDef_1952 α γ j) IsConvexMeasureExistsPred82 hw
    (fun _ => witt_subspace_prop_of_matrix_lem_40 hαγ _ matrix_eq_lem_2976)
  obtain ⟨c, -, -, B, hB, fib⟩ := submodule_eq_lem_354 E α γ j {t} hαγ hE
  have h_step_hyp_23630 : t ∉ B := Finset.disjoint_singleton_right.1 hB
  have statement_type_bridge : ξ E (matrixZmodMatrixDef_14 α γ t' 1) (coreArithmeticDef_1952 α γ j) =
      ξ E (matrixZmodMatrixDef_14 α γ (WittVector.teichmuller p t) 1) (coreArithmeticDef_1952 α γ j) :=
    (fib t h_step_hyp_23630 t' ht).1.symm.trans (fib t h_step_hyp_23630 _ (WittVector.teichmuller_coeff_zero p t)).1
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨Φ, -, hΦ, -, -, h⟩ := sum_ne_zero_of_abs_lem (ε / 2) (half_pos hε)
  have h₁ := witt_subspace_le_lem_242 lim (half_pos hε).le (h true)
  have h₂ := witt_subspace_le_lem_242 lim (half_pos hε).le (h false)
  simp only [ite_true, ite_false, Bool.false_eq_true, matrix_eq_lem_2594, statement_type_bridge] at h₁ h₂
  linarith [dist_triangle_left (ξ Z (matrixZmodMatrixDef_14 α γ t' w) (coreArithmeticDef_1952 α γ j))
    (ξ Z (matrixZmodMatrixDef_14 α γ (WittVector.teichmuller p t) w) (coreArithmeticDef_1952 α γ j))
    (MatrixLinearNs1650.artin_galois_eq_lem_1890 hΦ (ξ E (matrixZmodMatrixDef_14 α γ (WittVector.teichmuller p t) 1) (coreArithmeticDef_1952 α γ j)))]

theorem witt_subspace_le_of_matrix_zmod_lem (lim : CoreArithmeticNs2248) (matrix_linear_mem_lem_1702 : IsMatrixZmodExistsPred6 ξ) (hR : MatrixSumZmodStruct8 ζ ξ κ) (submodule_eq_lem_354 : MatrixZmodStruct4 ξ κ)
    {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → towerBound → ZMod (p ^ n))
    (w : Matrix σ A (WittSubspaceNs46 p)) {α γ : σ} (j : Fin n) (hαγ : α ≠ γ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω)) (hw : IsFrame w)
    (T : Finset (MatrixLinearNs370.AlgClosureLoc6 p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ConvexMeasureNs2026.ConvexMeasureNs1422 (ConvexMeasureNs2026.ConvexMeasureNs412.convexMeasureDef_12 (MatrixLinearNs370.AlgClosureLoc6 p) p) W.M, c.ConvexMeasureNs310 ∧
      c.matrix_linear_le_lem_12 ≤ mass_2 n κ (fun i => coreArithmeticDef_1952 α γ j (α, i)) - mass_2 n κ (fun i => coreArithmeticDef_1952 α γ j (γ, i)) ∧
      norm_integral_eq_of_measurable_lem c = norm_integral_eq_of_measurable_lem (ξ Z w (coreArithmeticDef_1952 α γ j)) ∧ ∀ t ∈ T,
        dist (c.convex_measure_eq_lem_120 t) (ξ Z (matrixZmodMatrixDef_14 α γ (WittVector.teichmuller p t) w) (coreArithmeticDef_1952 α γ j)) ≤ ε ∧
        norm_integral_eq_of_measurable_lem (ξ Z w (coreArithmeticDef_1952 α γ j)) ^ 2 ≤ c.convex_measure_le_lem_46 t (c.convex_measure_eq_lem_120 t) := by
  obtain ⟨E, hE, sum_ne_zero_of_abs_lem⟩ := matrix_linear_mem_lem_1702 (I := T) (τ := fun _ => σ) Z w
    (fun t => matrixZmodMatrixDef_14 α γ (WittVector.teichmuller p t.1) 1) (fun _ => coreArithmeticDef_1952 α γ j) IsConvexMeasureExistsPred82 hw
    (fun _ => witt_subspace_prop_of_matrix_lem_40 hαγ _ matrix_eq_lem_2976)
  obtain ⟨c, fin, dg, B, hB, fib⟩ := submodule_eq_lem_354 E α γ j T hαγ hE
  obtain ⟨Φ, -, hΦ, -, -, h⟩ := sum_ne_zero_of_abs_lem ε hε
  have mvpoly_poly_abs_exists_lem : ∀ t ∉ B, c.convex_measure_eq_lem_120 t = ξ E (matrixZmodMatrixDef_14 α γ (WittVector.teichmuller p t) 1) (coreArithmeticDef_1952 α γ j) ∧
      norm_integral_eq_of_measurable_lem (ξ E 1 (coreArithmeticDef_1952 α γ j)) ^ 2 ≤
        c.convex_measure_le_lem_46 t (ξ E (matrixZmodMatrixDef_14 α γ (WittVector.teichmuller p t) 1) (coreArithmeticDef_1952 α γ j)) :=
    fun t ht => fib t ht _ (WittVector.teichmuller_coeff_zero p t)
  have h_step_hyp_56562 : norm_integral_eq_of_measurable_lem (ξ E 1 (coreArithmeticDef_1952 α γ j)) = norm_integral_eq_of_measurable_lem (ξ Z w (coreArithmeticDef_1952 α γ j)) :=
    witt_subspace_eq_of_matrix_zmod_lem hR E Z 1 w _ hE IsConvexMeasureExistsPred82 matrix_eq_lem_2976 hw
  have Dg := witt_subspace_prop_lem_170 Φ (hΦ Unit) c
  refine ⟨c.hom Φ (hΦ Unit), ne_top_of_le_ne_top fin Dg, (ENNReal.toReal_mono fin Dg).trans dg, ?_,
    fun t ht => ⟨?_, ?_⟩⟩
  · obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset B
    have iso : ∀ x : W.M.F, norm_integral_eq_of_measurable_lem (ConvexMeasureNs826.matrix_linear_prop_lem_2170 Φ (hΦ Unit) x) = norm_integral_eq_of_measurable_lem x := fun x => by
      have d := (ConvexMeasureNs826.convex_measure_eq_lem_3730 Φ (hΦ Unit)).dist_eq x 0
      rw [ConvexMeasureNs826.convex_measure_eq_zero_lem_734] at d
      exact d
    rw [← ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_4080 _ (t₀ : OnePoint (MatrixLinearNs370.AlgClosureLoc6 p)), ConvexMeasureNs2026.ConvexMeasureNs1422.matrix_eq_lem_2718, iso, (mvpoly_poly_abs_exists_lem t₀ ht₀).1]
    exact witt_subspace_eq_of_matrix_zmod_lem hR E Z _ w _ hE IsConvexMeasureExistsPred82 (witt_subspace_prop_of_matrix_lem_40 hαγ _ matrix_eq_lem_2976) hw
  · have d := witt_subspace_le_lem_242 lim hε.le (h ⟨t, ht⟩)
    rw [ConvexMeasureNs2026.ConvexMeasureNs1422.matrix_eq_lem_2718, (mvpoly_poly_abs_exists_lem t (Finset.disjoint_right.1 hB ht)).1]
    simpa only [matrix_eq_lem_2594] using d
  · rw [ConvexMeasureNs2026.ConvexMeasureNs1422.matrix_eq_lem_2718, ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_1708, ← h_step_hyp_56562]
    have f := mvpoly_poly_abs_exists_lem t (Finset.disjoint_right.1 hB ht)
    rw [f.1]
    exact f.2

theorem tendsto_eq_lem_324 (C : ℝ) : Tendsto (fun k : ℕ => C / ((k : ℝ) + 1)) atTop (𝓝 0) := by
  have h := (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat C)
  simpa only [Nat.cast_add, Nat.cast_one] using h

theorem log_eventually_lem_42 (lim : CoreArithmeticNs2248) (matrix_linear_mem_lem_1702 : IsMatrixZmodExistsPred6 ξ) (hR : MatrixSumZmodStruct8 ζ ξ κ) (submodule_eq_lem_354 : MatrixZmodStruct4 ξ κ)
    {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → towerBound → ZMod (p ^ n))
    (w : Matrix σ A (WittSubspaceNs46 p)) {α γ : σ} (j : Fin n) (F : Finset (MatrixLinearNs370.AlgClosureLoc6 p)) (hαγ : α ≠ γ)
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω)) (hw : IsFrame w) : ∃ c, MvpolyPolyStruct304 ξ κ Z w α γ (coreArithmeticDef_1952 α γ j) F c := by
  have := witt_subspace_eq_lem_1634 (p := p)
  have : Denumerable (MatrixLinearNs370.AlgClosureLoc6 p) := (nonempty_denumerable _).some
  have := FilteredRingGrading.matrix_exists_of_lin_indep_lem (L := ConvexMeasureNs2026.ConvexMeasureNs1758 (ConvexMeasureNs2026.ConvexMeasureNs412.convexMeasureDef_12 (MatrixLinearNs370.AlgClosureLoc6 p) p) W.M)
  set q : ℕ ≃ MatrixLinearNs370.AlgClosureLoc6 p := (Denumerable.eqv (MatrixLinearNs370.AlgClosureLoc6 p)).symm
  set e := coreArithmeticDef_1952 α γ j
  set D := mass_2 n κ (fun i => e (α, i)) - mass_2 n κ (fun i => e (γ, i))
  set r := norm_integral_eq_of_measurable_lem (ξ Z w e)
  set z : MatrixLinearNs370.AlgClosureLoc6 p → W.M.F := fun t => ξ Z (matrixZmodMatrixDef_14 α γ (WittVector.teichmuller p t) w) e
  set T : ℕ → Finset (MatrixLinearNs370.AlgClosureLoc6 p) := fun k => (Finset.range (k + 1)).map q.toEmbedding
  have hr : 0 ≤ r := convex_measure_eq_zero_lem_728 _
  have hz : ∀ t, norm_integral_eq_of_measurable_lem (z t) = r := fun t => witt_subspace_eq_of_matrix_zmod_lem hR Z Z _ w e IsConvexMeasureExistsPred82 IsConvexMeasureExistsPred82 (witt_subspace_prop_of_matrix_lem_40 hαγ _ hw) hw
  have matrix_linear_mem_lem_1450 : ∀ t k, q.symm t ≤ k → t ∈ T k := fun t k h =>
    Finset.mem_map.2 ⟨q.symm t, Finset.mem_range.2 (by omega), q.apply_symm_apply t⟩
  choose c fin dg norm sum_ne_zero_of_abs_lem using fun k : ℕ =>
    witt_subspace_le_of_matrix_zmod_lem lim matrix_linear_mem_lem_1702 hR submodule_eq_lem_354 Z w j hαγ IsConvexMeasureExistsPred82 hw (T k) (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  have con : ∀ k, ∀ t ∈ T k, r ^ 2 - r / ((k : ℝ) + 1) ≤ (c k).convex_measure_le_lem_46 t (z t) := fun k t ht => by
    have l := ConvexMeasureNs2026.ConvexMeasureNs1422.matrix_linear_le_lem_2242 (c k) (t : OnePoint (MatrixLinearNs370.AlgClosureLoc6 p)) ((c k).convex_measure_eq_lem_120 t) (z t)
    have d := mul_le_mul_of_nonneg_right (sum_ne_zero_of_abs_lem k t ht).1 (convex_measure_eq_zero_lem_728 (c k))
    rw [norm k] at d l
    have : 1 / ((k : ℝ) + 1) * r = r / ((k : ℝ) + 1) := by ring
    linarith [(sum_ne_zero_of_abs_lem k t ht).2]
  have hD : 0 ≤ D := ENNReal.toReal_nonneg.trans (dg 0)
  have matrix_linear_le_lem_666 : CauchySeq c := by
    refine cauchySeq_of_le_tendsto_0 (fun N => 2 * √((2 * r + 2 * D) / ((N : ℝ) + 1))) (fun k l N hk hl => ?_) ?_
    · have card : ((T N).card : ℝ) = (N : ℝ) + 1 := by simp [T]
      have bound : ∀ m, N ≤ m → dist (c m) (((T N).card : ℝ≥0)⁻¹ • MatrixLinearNs370.submoduleDef p ((T N).map
          ⟨((↑) : MatrixLinearNs370.AlgClosureLoc6 p → OnePoint (MatrixLinearNs370.AlgClosureLoc6 p)), OnePoint.coe_injective⟩) (IsWittSubspaceLePred14 z)) ≤
            √((2 * r + 2 * D) / ((N : ℝ) + 1)) := fun m hm => by
        refine Real.le_sqrt_of_sq_le ?_
        have le := card_prop_lem_98 (T N) ⟨q 0, matrix_linear_mem_lem_1450 _ N (by simp)⟩ z hr (fun t _ => hz t) (fin m) (dg m) (norm m)
          (δ := r / ((N : ℝ) + 1)) fun t ht => by
            have mono : r / ((m : ℝ) + 1) ≤ r / ((N : ℝ) + 1) :=
              div_le_div_of_nonneg_left hr (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
            have sub : T N ⊆ T m := Finset.map_subset_map.2 fun x hx => by
              simp only [Finset.mem_range] at hx ⊢; omega
            linarith [con m t (sub ht)]
        rw [card] at le
        have : 2 * (r / ((N : ℝ) + 1)) + 2 * D / ((N : ℝ) + 1) = (2 * r + 2 * D) / ((N : ℝ) + 1) := by ring
        linarith
      linarith [dist_triangle_right (c k) (c l) (((T N).card : ℝ≥0)⁻¹ • MatrixLinearNs370.submoduleDef p ((T N).map
          ⟨((↑) : MatrixLinearNs370.AlgClosureLoc6 p → OnePoint (MatrixLinearNs370.AlgClosureLoc6 p)), OnePoint.coe_injective⟩) (IsWittSubspaceLePred14 z)), bound k hk,
        bound l hl]
    · have h := ((Real.continuous_sqrt.tendsto 0).comp (tendsto_eq_lem_324 (2 * r + 2 * D))).const_mul 2
      simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using h
  obtain ⟨c', lim'⟩ := cauchySeq_tendsto_of_complete matrix_linear_le_lem_666
  have Dg : c'.PolynomialRingsNs64 ≤ ENNReal.ofReal D := by
    refine (ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_of_tendsto_lem_26 c' c lim').trans (Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_))
    rw [← ENNReal.ofReal_toReal (fin k)]
    exact ENNReal.ofReal_le_ofReal (dg k)
  have core_arithmetic_le_lem_5908 : c'.ConvexMeasureNs310 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top Dg
  have h_eq_hyp_6346 := tendsto_iff_dist_tendsto_zero.1 lim'
  have h_step_hyp_42218 : ∀ s : OnePoint (MatrixLinearNs370.AlgClosureLoc6 p), Tendsto (fun k => (c k).convex_measure_eq_lem_120 s) atTop (𝓝 (c'.convex_measure_eq_lem_120 s)) := fun s =>
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => ConvexMeasureNs2026.ConvexMeasureNs1422.core_arithmetic_le_lem_2512 _ _ s) h_eq_hyp_6346)
  have h_step_hyp_14996 : ∀ t : MatrixLinearNs370.AlgClosureLoc6 p, c'.convex_measure_eq_lem_120 t = z t := fun t => by
    refine dist_le_zero.1 (le_of_tendsto_of_tendsto ((h_step_hyp_42218 t).dist tendsto_const_nhds) (tendsto_eq_lem_324 1)
      (eventually_atTop.2 ⟨q.symm t, fun k hk => (sum_ne_zero_of_abs_lem k t (matrix_linear_mem_lem_1450 t k hk)).1⟩))
  have h_step_hyp_21242 : ∀ t : MatrixLinearNs370.AlgClosureLoc6 p, r ^ 2 ≤ c'.convex_measure_le_lem_46 t (z t) := fun t => by
    have artin_galois_eq_lem_8862 : Tendsto (fun k : ℕ => r ^ 2 - r / ((k : ℝ) + 1) - r * dist (c k) c') atTop (𝓝 (r ^ 2 - 0 - r * 0)) :=
      (tendsto_const_nhds.sub (tendsto_eq_lem_324 r)).sub (h_eq_hyp_6346.const_mul r)
    rw [sub_zero, mul_zero, sub_zero] at artin_galois_eq_lem_8862
    refine le_of_tendsto artin_galois_eq_lem_8862 (eventually_atTop.2 ⟨q.symm t, fun k hk => ?_⟩)
    have l := ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_lem_782 (c k) c' (t : OnePoint (MatrixLinearNs370.AlgClosureLoc6 p)) (z t)
    rw [hz] at l
    linarith [con k t (matrix_linear_mem_lem_1450 t k hk)]
  refine ⟨c', core_arithmetic_le_lem_5908, ENNReal.toReal_le_of_le_ofReal hD Dg, ∅, Finset.disjoint_empty_left F, fun t _ t' ht => ?_⟩
  rw [witt_teichmuller_eq_of_matrix_coeff_lem lim matrix_linear_mem_lem_1702 submodule_eq_lem_354 Z w j hαγ IsConvexMeasureExistsPred82 hw t t' ht]
  exact ⟨h_step_hyp_14996 t, h_step_hyp_21242 t⟩

end Rule

end WittSubspaceRuleNs6
theorem witt_subspace_eq_lem_266 : WittSubspaceRuleNs6 := by
  intro lim p _ _ W n ζ ξ κ _ _ _ _ matrix_linear_mem_lem_1702 hR submodule_eq_lem_354 A σ _ _ _ _ Z w α γ j F hαγ IsConvexMeasureExistsPred82 hw
  exact WittSubspaceRuleNs6.log_eventually_lem_42 lim matrix_linear_mem_lem_1702 hR submodule_eq_lem_354 Z w j F hαγ IsConvexMeasureExistsPred82 hw

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
