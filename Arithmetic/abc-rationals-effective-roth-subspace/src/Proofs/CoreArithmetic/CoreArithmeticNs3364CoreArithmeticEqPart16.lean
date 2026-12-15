import Proofs.CoreArithmetic.CoreArithmeticNs3364ConvexMeasureIff
import Proofs.CoreArithmetic.CoreArithmeticNs60CoreArithmetic3226

open scoped NNReal
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

namespace CombinatoricsGraphNs514
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {K : CombinatoricsGraphNs514 d n}
  {σ : Type} [Fintype σ] [DecidableEq σ]


private theorem core_arithmetic_eq_lem_22388 : CoreArithmeticNs3958.IsCoreArithmeticLePred496 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := CoreArithmeticNs3958.core_arithmetic_eq_lem_12862; exact h

private theorem core_arithmetic_eq_lem_7852 : CoreArithmeticNs3958.IsCoreArithmeticEqPred1420 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
      CoreArithmeticNs3958.core_arithmetic_eq_lem_12862; exact h

private theorem core_arithmetic_eq_lem_2740 : CoreArithmeticNs3958.IsCoreArithmeticEqPred1002 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
      CoreArithmeticNs3958.core_arithmetic_eq_lem_12862; exact h

private theorem core_arithmetic_eq_lem_19064 : CoreArithmeticNs3958.IsConvexMeasureEqPred26 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := CoreArithmeticNs3958.core_arithmetic_eq_lem_12862; exact h

private theorem core_arithmetic_eq_lem_25794 : CoreArithmeticNs3958.IsCoreArithmeticEqZeroPred54 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
      CoreArithmeticNs3958.core_arithmetic_eq_lem_12862
  exact h

private theorem core_arithmetic_eq_lem_15444 : CoreArithmeticNs3958.IsCoreArithmeticEqPred2822 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    CoreArithmeticNs3958.core_arithmetic_eq_lem_12862
  exact h

private theorem core_arithmetic_eq_lem_1254 : CoreArithmeticNs3958.IsCoreArithmeticEqPred2664 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    CoreArithmeticNs3958.core_arithmetic_eq_lem_12862
  exact h

private theorem core_arithmetic_eq_lem_23020 : CoreArithmeticNs3958.IsCardAbsLePred2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    CoreArithmeticNs3958.core_arithmetic_eq_lem_12862
  exact h

private theorem core_arithmetic_eq_lem_13178 : CoreArithmeticNs3958.IsCardAbsLePred18 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    CoreArithmeticNs3958.core_arithmetic_eq_lem_12862
  exact h

private theorem core_arithmetic_eq_lem_19556 : CoreArithmeticNs3958.IsCardAbsLtPred := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    h, -⟩ := CoreArithmeticNs3958.core_arithmetic_eq_lem_12862
  exact h

private theorem core_arithmetic_eq_lem_8196 : CoreArithmeticNs3958.IsExpSumEqPred2 :=
    CoreArithmeticNs3958.core_arithmetic_eq_lem_12862.1

private theorem core_arithmetic_eq_lem_14488 : CoreArithmeticNs60.IsPrimeZmodEqPred6 := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := CoreArithmeticNs60.core_arithmetic_prop_lem_3226 core_arithmetic_eq_lem_20226 core_arithmetic_eq_lem_12288
      CoreArithmeticNs3958.core_arithmetic_eq_lem_12862; exact h

private theorem artin_galois_prop_lem_1888 {S : CoreArithmeticNs1672 d n} {Z : σ → convexMeasureDef_228} {p p' m : ℝ} (IsConvexMeasureExistsPred82 :
    CoreArithmeticNs3958.ComplexAnalyticStruct8 S Z p m)
    (hp : p ≤ p') : CoreArithmeticNs3958.ComplexAnalyticStruct8 S Z p' m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_34918, -⟩ :=
    core_arithmetic_eq_lem_20226
  obtain ⟨B, hB, hW⟩ := IsConvexMeasureExistsPred82
  exact ⟨B, hB, fun P hP h_le_hyp_15198 => (hW P hP h_le_hyp_15198).imp fun E hE => h_step_hyp_34918 _ Z E p p' hE hp⟩

private theorem core_arithmetic_prop_lem_2132 {S : CoreArithmeticNs1672 d n} {Z : σ → convexMeasureDef_228} {p m : ℝ} (IsConvexMeasureExistsPred82 :
    CoreArithmeticNs3958.ComplexAnalyticStruct8 S Z p m)
    (hL : ∀ α, Loc (Z α)) (g : SchemesCurvesNs400) : CoreArithmeticNs3958.ComplexAnalyticStruct8 S (convexMeasureDef_894 g Z) p m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_61964, -⟩ := core_arithmetic_eq_lem_20226
  obtain ⟨B, hB, hW⟩ := IsConvexMeasureExistsPred82
  exact ⟨B, hB, fun P hP h_le_hyp_15198 => (hW P hP h_le_hyp_15198).elim fun E hE => ⟨_, h_step_hyp_61964 _ Z E p hE hL g⟩⟩

private theorem core_arithmetic_prop_lem_1790 {S : CoreArithmeticNs1672 d n} {Z Z' : σ → convexMeasureDef_228} {p m π : ℝ} (IsConvexMeasureExistsPred82 :
    CoreArithmeticNs3958.ComplexAnalyticStruct8 S Z p m)
    (hZ' : IsConvexMeasureExistsPred96 Z Z' π) : CoreArithmeticNs3958.ComplexAnalyticStruct8 S Z' (p + π) m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, zmodZmodDef_144, -⟩ := core_arithmetic_eq_lem_20226
  obtain ⟨B, hB, hW⟩ := IsConvexMeasureExistsPred82
  exact ⟨B, hB, fun P hP h_le_hyp_15198 => (hW P hP h_le_hyp_15198).imp fun E hE => zmodZmodDef_144 _ Z Z' E p π hE hZ'⟩

private theorem core_arithmetic_prop_lem_2622 (S : CoreArithmeticNs1672 d n) (Z : σ → convexMeasureDef_228) (p m : ℝ) (hm : 0 ≤ m) :
    CoreArithmeticNs3958.CoreArithmeticNs2784 S Z 0 0 0 p m := by
  refine ⟨∅, by simpa using hm, fun P hP _ E hE => ?_⟩
  have hζ := (S.prop_fld_56 P hP).smul E 0 0 hE.1
  simp only [_root_.smul_zero, CoreArithmeticNs3666.zero_smul'] at hζ
  have hr := MatrixLinearNs110.convex_measure_eq_lem_6320 P (0 : ℝ≥0) (0 : A.M.F)
  simp only [CoreArithmeticNs3666.zero_smul'] at hr
  simp [hζ, hr]

theorem CoreArithmeticNs3568.mono (h : K.CombinatoricsGraphNs1010) {Z : σ → convexMeasureDef_228} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e e' : ℝ} {i i' c c' : ℕ} (hy : K.CoreArithmeticNs3568 Z a y e i c) (he : e ≤ e') (hi : i' ≤ i)
    (hc : c ≤ c') : K.CoreArithmeticNs3568 Z a y e' i' c' :=
  ⟨hy.1.mono h hc, core_arithmetic_eq_lem_22388 _ _ _ _ _ _ _ _ _ _ hy.2 he
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) h.normDef_24.1.le)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) h.core_arithmetic_le_lem_5734)⟩

theorem CoreArithmeticNs3568.smul (h : K.CombinatoricsGraphNs1010) {Z : σ → convexMeasureDef_228} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e : ℝ} {i c : ℕ} (g : SchemesCurvesNs400) (IsConvexMeasureExistsPred82 : ∀ α, Loc (Z α)) (hy : K.CoreArithmeticNs3568 Z a y e i c) :
    K.CoreArithmeticNs3568 (convexMeasureDef_894 g Z) a (g • y) e i c :=
  ⟨hy.1.smul h g, core_arithmetic_eq_lem_7852 _ _ _ _ _ _ _ g hy.2 (core_arithmetic_eq_lem_19064 K.level a).1 IsConvexMeasureExistsPred82⟩

theorem CoreArithmeticNs3568.matrix_linear_eq_lem_8810 (h : K.CombinatoricsGraphNs1010) {Z Z' : σ → convexMeasureDef_228} {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e : ℝ} {i c : ℕ} (IsConvexMeasureExistsPred82 : IsConvexMeasureExistsPred96 Z Z' K.π) (hy : K.CoreArithmeticNs3568 Z a y e (i + 1) c) :
    K.CoreArithmeticNs3568 Z' a y e i c := by
  refine ⟨hy.1, ?_⟩
  have h' := core_arithmetic_eq_lem_2740 _ _ _ _ _ _ _ Z' K.π hy.2 IsConvexMeasureExistsPred82
  rwa [Nat.cast_succ, add_one_mul, add_sub_cancel_right] at h'

theorem CoreArithmeticNs3568.abs_eq_zero_lem_246 (h : K.CombinatoricsGraphNs1010) {Z : σ → convexMeasureDef_228} {a b : σ × Fin n → ℝ≥0}
    {y y' : A.M.F} {e e' : ℝ} {i c c' : ℕ} (hy : K.CoreArithmeticNs3568 Z a y e i c)
    (hy' : K.CoreArithmeticNs3568 Z b y' e' i c') (hc : c + c' ≤ K.Q ^ 60) :
    K.CoreArithmeticNs3568 Z (a + b) (y ⊞₂ y') (e + e' + 1) i (c + c' + 1) := by
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := hy.1.low h ((Nat.le_add_right c c').trans hc)
  have h_eq_hyp_1262 := hy'.1.low h ((Nat.le_add_left c' c).trans hc)
  refine ⟨hy.1.abs_eq_zero_lem_246 h hy'.1 hc, core_arithmetic_eq_lem_22388 _ _ _ _ _ _ _ _ _ _
    (core_arithmetic_eq_lem_15444 _ _ _ _ _ _ _ _ _ _ _ hy.2 hy'.2 polynomial_rings_le_of_mvpoly_poly_lem_152 h_eq_hyp_1262) ?_ le_rfl ?_⟩
  · linarith [h.core_arithmetic_le_lem_5166]
  · push_cast
    linarith [h.coreArithmeticDef_1400.2.1]

theorem CoreArithmeticNs3568.polynomial_rings_eq_zero_lem_4 (h : K.CombinatoricsGraphNs1010) {Z : σ → convexMeasureDef_228} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e : ℝ} {i c : ℕ} (N : ℕ) (hy : K.CoreArithmeticNs3568 Z a y e i c) :
    K.CoreArithmeticNs3568 Z ((N : ℝ≥0) • a) ((N : ℝ≥0) • y) (N * e) i ((N + 1) * c) := by
  have hrep := core_arithmetic_eq_lem_1254 _ _ _ _ _ _ _ (N : ℝ≥0) hy.2
  rw [NNReal.coe_natCast] at hrep
  refine ⟨(hy.1.polynomial_rings_eq_zero_lem_4 h N).mono h (Nat.mul_le_mul_right c N.le_succ),
    core_arithmetic_eq_lem_22388 _ _ _ _ _ _ _ _ _ _ hrep le_rfl le_rfl ?_⟩
  have := mul_nonneg (mul_nonneg N.cast_nonneg c.cast_nonneg) h.core_arithmetic_le_lem_5734
  push_cast
  linarith

theorem CoreArithmeticNs3568.core_arithmetic_prop_lem_442 (h : K.CombinatoricsGraphNs1010) {Z : σ → convexMeasureDef_228} {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e : ℝ} {i : ℕ} (hs : K.CoreArithmeticNs540 y) (hy : K.CoreArithmeticNs3568 Z a y e i 1) :
    K.CoreArithmeticNs3568 Z ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * e) i 1 := by
  have hrep := core_arithmetic_eq_lem_1254 _ _ _ _ _ _ _ (K.k : ℝ≥0) hy.2
  rw [NNReal.coe_natCast] at hrep
  exact ⟨hs.core_arithmetic_prop_lem_3482 h hy.1.1, hrep⟩

theorem inj_eq_zero_lem (h : K.CombinatoricsGraphNs1010) (Z : σ → convexMeasureDef_228) (i : ℕ) : K.CoreArithmeticNs3568 Z 0 0 0 i 0 :=
  ⟨core_arithmetic_eq_lem_11552 h, core_arithmetic_prop_lem_2622 _ _ _ _ (by simp)⟩

theorem CoreArithmeticNs3568.polynomial_rings_prop_of_inj_lem (h : K.CombinatoricsGraphNs1010) {τ : Type} [Fintype τ] [DecidableEq τ] {f : τ → σ}
    {Z : σ → convexMeasureDef_228} {a : σ × Fin n → ℝ≥0} {b : τ × Fin n → ℝ≥0} {y : A.M.F} {e : ℝ} {i c : ℕ}
    (hf : Function.Injective f) (hab : ∀ β j, a (f β, j) = b (β, j))
    (ha : ∀ x, x.1 ∉ Set.range f → a x = 0) (hy : K.CoreArithmeticNs3568 (Z ∘ f) b y e i c) :
    K.CoreArithmeticNs3568 Z a y e i c := by
  have hb : (fun x : τ × Fin n => a (f x.1, x.2)) = b := funext fun x => hab x.1 x.2
  refine ⟨hy.1, core_arithmetic_eq_lem_25794 _ ⟨f, hf⟩ _ _ _ _ _ _ ?_ ha⟩
  change CoreArithmeticNs3958.CoreArithmeticNs2784 K.level (Z ∘ f)
      (fun x : τ × Fin n => a (f x.1, x.2)) y e _ _
  rw [hb]
  exact hy.2

theorem CoreArithmeticNs3568.core_arithmetic_prop_lem_586 (h : K.CombinatoricsGraphNs1010) {Z : σ → convexMeasureDef_228} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e : ℝ} {i c : ℕ} (hy : K.CoreArithmeticNs3568 Z a y e i c) :
    CoreArithmeticNs60.IsMvpolyPolyPropPred200 K.level Z y e (i * K.π) (c * K.μ) := by
  have hs := core_arithmetic_eq_lem_14488 K.level Z Z _ y e _ _ 0 (fun _ => AddMonoidHom.id _) hy.2
    (core_arithmetic_eq_lem_19064 K.level a).1 ⟨∅, by simp, fun _ _ _ => ⟨fun x => ⟨x, rfl⟩, fun _ => rfl⟩⟩
  rwa [add_zero] at hs

theorem core_arithmetic_prop_of_card_lem_42 (h : K.CombinatoricsGraphNs1010) {Z Z' : σ → convexMeasureDef_228} {z : σ → ℝ} (g : SchemesCurvesNs400)
    (IsConvexMeasureExistsPred82 : IsConvexMeasureLePred44 Z z 0) (hz : ∀ α, K.val_fld_3760 ≤ z α) (hcard : Fintype.card σ ≤ K.Q ^ 15) :
    CoreArithmeticNs3958.ComplexAnalyticStruct8 K.level Z K.π 0 ∧ CoreArithmeticNs3958.ComplexAnalyticStruct8 K.level Z (10 * K.π) 0 ∧
      (IsConvexMeasureExistsPred96 (convexMeasureDef_894 g Z) Z' K.π → CoreArithmeticNs3958.ComplexAnalyticStruct8 K.level Z' (10 * K.π) 0) := by
  have hsum : ∑ α, 2 * Real.exp (n * K.level.val_fld_5290 - z α) ≤ K.π := calc
    _ ≤ ∑ _α : σ, 2 * Real.exp (n * K.level.val_fld_5290 - K.val_fld_3760) :=
        Finset.sum_le_sum fun α _ => by have := hz α; gcongr
    _ = Fintype.card σ * (2 * Real.exp (n * K.level.val_fld_5290 - K.val_fld_3760)) := by simp
    _ ≤ 100 * (K.Q : ℝ) ^ 15 * Real.exp (n * K.level.val_fld_5290 - K.val_fld_3760) := by
        have hc : (Fintype.card σ : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast hcard
        nlinarith [Real.exp_pos (n * K.level.val_fld_5290 - K.val_fld_3760), h.core_arithmetic_le_lem_914 15]
    _ ≤ (K.Q : ℝ) ^ 60 * Real.exp (n * K.level.val_fld_5290 - K.val_fld_3760) := by
        gcongr; exact h.core_arithmetic_le_lem_3370 (by norm_num)
    _ ≤ K.π := h.normDef_24.2.2
  have hπ := h.normDef_24.1
  have h₁ : CoreArithmeticNs3958.ComplexAnalyticStruct8 K.level Z K.π 0 := artin_galois_prop_lem_1888 (core_arithmetic_eq_lem_8196 K.level Z z 0
      IsConvexMeasureExistsPred82) (by linarith)
  exact ⟨h₁, artin_galois_prop_lem_1888 h₁ (by linarith),
    fun hZ' => artin_galois_prop_lem_1888 (core_arithmetic_prop_lem_1790 (core_arithmetic_prop_lem_2132 h₁ IsConvexMeasureExistsPred82.1 g) hZ') (by linarith)⟩

theorem CoreArithmeticNs3568.abs_le_lem_2208 (h : K.CombinatoricsGraphNs1010) {Z : σ → convexMeasureDef_228} {a b : σ × Fin n → ℝ≥0}
    {y y' : A.M.F} {e e' : ℝ} {i i' c c' : ℕ} (IsConvexMeasureExistsPred82 : CoreArithmeticNs3958.ComplexAnalyticStruct8 K.level Z (10 * K.π) 0)
    (hy : K.CoreArithmeticNs3568 Z a y e i c) (hy' : K.CoreArithmeticNs3568 Z b y' e' i' c') (hi : 10 ≤ i)
    (hi' : 10 ≤ i') (hc : c + c' ≤ K.Q ^ 59) :
    |dist y y' - CoreArithmeticNs3958.coreArithmeticDef_1642 K.level a b| ≤ e + e' + 1 ∧
      |tensorLiouvilleDef_126 y.matrix_linear_eq_lem_3254 y'.matrix_linear_eq_lem_3254 - CoreArithmeticNs3958.sumDef_54 K.level (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤
        e * CoreArithmeticNs3958.coreArithmeticDef_1642 K.level b 0 + e' * (CoreArithmeticNs3958.coreArithmeticDef_1642 K.level a 0 + 2 *
            e) + 1 ∧
      |norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 - CoreArithmeticNs3958.coreArithmeticDef_1642 K.level a 0| ≤ e ∧ |y.integrable_integral_eq_of_tendsto_lem| ≤ e ∧
          CoreArithmeticNs3958.coreArithmeticDef_1642 K.level a a = 0 := by
  have hμ := h.core_arithmetic_le_lem_5734
  have h_le_hyp_11872 : c + c' ≤ K.Q ^ 60 :=
    hc.trans (Nat.pow_le_pow_right (by linarith [h.prop_fld_278]) (by norm_num))
  have h_card_lt_hyp : (c : ℝ) * K.μ + c' * K.μ + 0 + K.level.coreArithmeticDef_304 < K.level.IsDisjointAbsPrimeEventuallyPred.card := by
    refine h.card_le_lem_716 ?_
    have h_step_hyp_41694 : ((c + c' : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 59 := by exact_mod_cast hc
    have hQ := h.core_arithmetic_le_lem_3370 (i := 59) (j := 60) (by norm_num)
    push_cast at h_step_hyp_41694
    nlinarith [h.coreArithmeticDef_1400.2.1, h.core_arithmetic_le_lem_3050 59]
  have h_card_lt_hyp_20 : (c : ℝ) * K.μ + 0 < K.level.IsDisjointAbsPrimeEventuallyPred.card := by
    nlinarith [h.coreArithmeticDef_1400.1, c'.cast_nonneg (α := ℝ)]
  have h_card_lt_hyp_14 : (c' : ℝ) * K.μ + 0 < K.level.IsDisjointAbsPrimeEventuallyPred.card := by
    nlinarith [h.coreArithmeticDef_1400.1, c.cast_nonneg (α := ℝ)]
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := hy.1.low h ((Nat.le_add_right c c').trans h_le_hyp_11872)
  have h_eq_hyp_1262 := hy'.1.low h ((Nat.le_add_left c' c).trans h_le_hyp_11872)
  have hp : ∀ j : ℕ, 10 ≤ j → 10 * K.π ≤ j * K.π := fun j hj =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) h.normDef_24.1.le
  have r : CoreArithmeticNs3958.CoreArithmeticNs2784 K.level Z a y e (10 * K.π) (c * K.μ) :=
    core_arithmetic_eq_lem_22388 _ _ _ _ _ _ _ _ _ _ hy.2 le_rfl (hp i hi) le_rfl
  have r' : CoreArithmeticNs3958.CoreArithmeticNs2784 K.level Z b y' e' (10 * K.π) (c' * K.μ) :=
    core_arithmetic_eq_lem_22388 _ _ _ _ _ _ _ _ _ _ hy'.2 le_rfl (hp i' hi') le_rfl
  have hD := core_arithmetic_eq_lem_23020 _ _ _ _ _ _ _ _ _ _ _ _ r r' polynomial_rings_le_of_mvpoly_poly_lem_152 h_eq_hyp_1262 IsConvexMeasureExistsPred82 h_card_lt_hyp
  have hI := core_arithmetic_eq_lem_19556 _ _ _ _ _ _ _ _ _ _ _ _ r r' polynomial_rings_le_of_mvpoly_poly_lem_152 h_eq_hyp_1262 IsConvexMeasureExistsPred82 h_card_lt_hyp
  have hN := core_arithmetic_eq_lem_13178 _ _ _ _ _ _ _ _ r IsConvexMeasureExistsPred82 h_card_lt_hyp_20
  have hN' := core_arithmetic_eq_lem_13178 _ _ _ _ _ _ _ _ r' IsConvexMeasureExistsPred82 h_card_lt_hyp_14
  have matrix_linear_mem_lem_1702 := h.core_arithmetic_le_lem_5166
  have h_step_hyp_12368 : 0 ≤ K.level.coreArithmeticDef_2036 := Real.sqrt_nonneg _
  have matrix_linear_eq_zero_lem_1192 : 0 ≤ e' := (abs_nonneg _).trans hN'.2.2
  have hny : norm_integral_eq_of_measurable_lem y ≤ CoreArithmeticNs3958.coreArithmeticDef_1642 K.level a 0 + e := by linarith [(abs_le.1 hN.1).2]
  refine ⟨hD.1.trans
      (by linarith), hI.trans ?_, hN.2.1, hN.2.2,
      by simp [CoreArithmeticNs3958.coreArithmeticDef_1642, CoreArithmeticNs3958.sumDef_54]⟩
  nlinarith [mul_le_mul_of_nonneg_left hny matrix_linear_eq_zero_lem_1192]

end CombinatoricsGraphNs514

end ExplicitBounds.CoreArithmeticNs3364
