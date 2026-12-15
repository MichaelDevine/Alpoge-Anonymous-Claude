module

public import Proofs.ConvexMeasure.ArtinGaloisNs1624ConvexMeasureLt
public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ArtinGalois.SchemesCurvesNs564MatrixLinearEq
public import Proofs.ArtinGalois.ArtinGaloisNs834ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs2814ArtinGaloisLt
public import Proofs.CoreArithmetic.ConvexMeasureIncNsCoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureLt
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart49
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1624
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_1562 (E : SchemesCurvesNs564 L) (f : ArtinGaloisNs950 L) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (τ : L ≃ₐ[ℚ] L) (j : ℕ) :
    IsConvexMeasureLtPred22 E f A τ j ≤ f τ j := by
  unfold IsConvexMeasureLtPred22
  split_ifs <;> omega

theorem artin_galois_le_lem_2546 (E : SchemesCurvesNs564 L) (f : ArtinGaloisNs950 L) {A : Finset ((L ≃ₐ[ℚ] L) × ℕ)}
    {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∉ A) :
    E.matrix_linear_eq_lem_60 (IsConvexMeasureLtPred22 E f A) + E.matrix_linear_eq_lem_60 (convexMeasureDef_220 E f V) ≤ E.matrix_linear_eq_lem_60 f := by
  unfold SchemesCurvesNs564.matrix_linear_eq_lem_60 convexMeasureDef_220 IsConvexMeasureLtPred22
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun τ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2 h2
  · rw [Finset.mem_singleton] at h2
    exact absurd (h2.2 ▸ h1.2) hV
  all_goals omega

theorem artin_galois_eq_lem_3972 (E : SchemesCurvesNs564 L) {m r r' q : ℕ} (hr : r' ≤ r) (h : E.SchemesCurvesNs40 m r q) : E.SchemesCurvesNs40 m r' q :=
  ⟨h.1, le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right E.p.1.P.prop.pos hr)) h.2.1, h.2.2⟩

theorem artin_galois_prop_lem_968 (E : SchemesCurvesNs564 L) {q : ℕ} [NeZero q] {X : towerBound → convexMeasureDef_696 E.w.D q} (hX : MatrixLinearNs1134 X) :
    E.IsArtinGaloisPropPred54 (q := fun _ : Option Empty => q) (fun _ => X) := by
  let e : convexMeasureDef_696 E.w.D q ≃ (Option Empty → convexMeasureDef_696 E.w.D q) :=
    { toFun := fun x _ => x
      invFun := fun g => g none
      left_inv := fun _ => rfl
      right_inv := fun g => funext fun i => by
        cases i with
        | none => rfl
        | some x => exact x.elim }
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX e

theorem abs_eq_lem_454 : (Finset.univ : Finset (Option Empty)) = {none} := by
  ext i
  cases i with
  | none => exact iff_of_true (Finset.mem_univ _) (Finset.mem_singleton_self _)
  | some x => exact x.elim

theorem artin_galois_eq_lem_3814 (E : SchemesCurvesNs564 L) (a : ConvexMeasureNs884 L) (q : ℕ) [NeZero q] (X : towerBound → convexMeasureDef_696 E.w.D q) :
    E.artinGaloisDef_332 (fun _ : Option Empty => a) (fun _ => q) (fun _ => X) = E.ℛ.matrix_linear_exists_lem_470 a q X := by
  unfold SchemesCurvesNs564.artinGaloisDef_332 core_arithmetic_prop_lem_1546
  rw [abs_eq_lem_454, Finset.toList_singleton]
  simp [CoreArithmeticNs3666.convex_measure_eq_lem_2852]

theorem artin_galois_eq_zero_lem_812 (E : SchemesCurvesNs564 L) {m q : ℕ} [NeZero q] {a : ConvexMeasureNs884 L} {X : towerBound → convexMeasureDef_696 E.w.D q} (h1 : 1 ≤ m)
    (hn : m ≤ E.sc.n) (ha : ConvexMeasureNs884.ArtinGaloisNs2186 E.g m a) (hq : ConvexMeasureNs1540 E.w E.sc m q) (hX : MatrixLinearNs1134 X) :
    (E.ℛ.matrix_linear_exists_lem_470 a q X).integrable_integral_eq_of_tendsto_lem = 0 :=
  (E.indep.size _ _ ⟨m, q, inferInstance, a, a, X, h1, hn, ha, ha, hq, hX, rfl⟩).1.1

theorem artin_galois_exists_lem_618 (E : SchemesCurvesNs564 L) {y : E.w.W.M.F} (h : y.integrable_integral_eq_of_tendsto_lem = 0) : y.matrix_linear_eq_lem_3254 = y := by
  unfold FilteredRingGrading.matrix_linear_eq_lem_3254
  rw [h, neg_zero]
  exact FilteredRingGrading.convex_measure_eq_lem_2798 y

open Classical in
theorem artin_galois_le_lem_1852 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m q : ℕ) [NeZero q] (v : ConvexMeasureNs1294 L) (f : ArtinGaloisNs950 L) (X : towerBound → convexMeasureDef_696 E.w.D q), 1 ≤ m → (m : ℝ) ≤ E.Z →
      m ≤ E.sc.n → (∀ τ j, f τ j ≤ m) → ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (E.convex_measure_ne_zero_lem_166 v) →
      (∀ τ j μ, E.convex_measure_ne_zero_lem_166 v τ j μ ≤ E.IsSubmoduleIffPred f τ j μ) → ConvexMeasureNs1540 E.w E.sc m q → E.SchemesCurvesNs40 m (E.matrix_linear_eq_lem_60 f) q → MatrixLinearNs1134 X →
      dist (E.core_arithmetic_le_lem_14 (E.convex_measure_ne_zero_lem_166 v) q X) (core_arithmetic_prop_lem_1546 E.IsSumProdNeZeroPred fun V => E.core_arithmetic_le_lem_14 (E.convex_measure_ne_zero_lem_166 (E.matrixDef_392 v V)) q X) ≤
        (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨c₁, hc₁⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.matrix_card_le_lem_26 hH 0 (2 * k + 6)
  refine ⟨max c₁ (2 * k + 8), ?_⟩
  intro E hE m q _ v f X h_eq_hyp_3992 h_mem_hyp_2948 hmn hf hon hle hadm h_step_hyp_57970 hX
  have h_step_hyp_23638 : E.ConvexMeasureSitesNs2 c₁ := SchemesCurvesNs564.ConvexMeasureSitesNs2.mono (le_max_left _ _) hE
  have hcR : 2 * k + 8 ≤ E.matrixDef_284 := le_trans (le_max_right _ _) hE.1
  have hc1 : 1 ≤ E.matrixDef_284 := by omega
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < E.sc.T := by linarith
  have hZT : E.Z ≤ E.sc.T :=
    le_trans (le_self_pow₀ val_fld_588 (by omega : 2 * k + 8 ≠ 0))
      (le_trans (pow_le_pow_right₀ val_fld_588 (le_max_right c₁ (2 * k + 8))) hE.2.1)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (E.Z ^ (k + 3))⁻¹ := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hx1 : x ≤ 1 := by rw [hx]; exact inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_588)
  have hx2 : x ^ 2 = (E.Z ^ (2 * k + 6))⁻¹ := by
    rw [hx, inv_pow, ← pow_mul]
    ring_nf
  have h_ideal_eq_hyp_18 : E.sc.e * E.sc.T ^ 2 ≤ x ^ 2 := by
    rw [hx2]
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right E.exp_eventually_lem_18.1.1.1 (by positivity)
      _ ≤ (E.sc.T ^ (2 * k + 6 + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by omega)))
            (by positivity)
      _ = (E.sc.T ^ (2 * k + 6))⁻¹ := by
          rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ (2 * k + 6))⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ h_diff_hyp.le hZT _)
  have h_step_hyp_36928 : ∀ a : ConvexMeasureNs884 L, ConvexMeasureNs884.ArtinGaloisNs2186 E.g m a → ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m a :=
    fun a ha => ⟨h_eq_hyp_3992, hmn, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, ha⟩
  have h_step_hyp_48966 : ∀ s, ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (E.convex_measure_ne_zero_lem_166 (convexMeasureDef_392 E v s)) := fun s => convex_measure_prop_lem_848 E hon s
  have h_step_hyp_59040 : ∀ V, ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (E.convex_measure_ne_zero_lem_166 (E.matrixDef_392 v V)) := by
    intro V
    rw [← convex_measure_eq_lem_4972]
    exact convex_measure_prop_lem_848 E hon {V}
  have step : ∀ (s : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (V : (L ≃ₐ[ℚ] L) × ℕ), V ∉ s → ∀ Y : E.S.R.F,
      dist (E.core_arithmetic_le_lem_14 (E.convex_measure_ne_zero_lem_166 (convexMeasureDef_392 E v (insert V s))) q X) (E.core_arithmetic_le_lem_14 (E.convex_measure_ne_zero_lem_166 (E.matrixDef_392 v V)) q X ⊞₂ Y) ≤
        3 * x + dist (E.core_arithmetic_le_lem_14 (E.convex_measure_ne_zero_lem_166 (convexMeasureDef_392 E v s)) q X) Y := by
    intro s V hV Y
    have hab : ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (E.convex_measure_ne_zero_lem_166 (convexMeasureDef_392 E v s) + E.convex_measure_ne_zero_lem_166 (E.matrixDef_392 v V)) := by
      rw [← convex_measure_eq_lem_5816 E v hV]
      exact h_step_hyp_48966 _
    rw [convex_measure_eq_lem_5816 E v hV]
    set a := E.convex_measure_ne_zero_lem_166 (convexMeasureDef_392 E v s) with h_step_hyp_7092
    set b := E.convex_measure_ne_zero_lem_166 (E.matrixDef_392 v V) with h_step_hyp_47810
    have hA : ConvexMeasureNs884.ArtinGaloisNs2186 E.g m a := h_step_hyp_48966 s
    have hB : ConvexMeasureNs884.ArtinGaloisNs2186 E.g m b := h_step_hyp_59040 V
    set wittSubspaceDef_750 := E.ℛ.matrix_linear_exists_lem_470 a q X with hya
    set yb := E.ℛ.matrix_linear_exists_lem_470 b q X with hyb
    have h1 : dist (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 (a + b) q X)) (E.S.zmodZmodDef (wittSubspaceDef_750 ⊞₂ yb)) ≤ x := by
      refine le_trans (E.S.res.core_arithmetic_le_of_prime_lem_46 _ _) ?_
      refine le_trans (ArtinGaloisNs36.ArtinGaloisNs834.artin_galois_le_lem_3156 E.ℛ hc1 (h_step_hyp_36928 a hA) (h_step_hyp_36928 b hB) (h_step_hyp_36928 _ hab) hadm hX) ?_
      nlinarith
    have hca : wittSubspaceDef_750.matrix_linear_eq_lem_3254 = wittSubspaceDef_750 := artin_galois_exists_lem_618 E (artin_galois_eq_zero_lem_812 E h_eq_hyp_3992 hmn hA hadm hX)
    have hcb : yb.matrix_linear_eq_lem_3254 = yb := artin_galois_exists_lem_618 E (artin_galois_eq_zero_lem_812 E h_eq_hyp_3992 hmn hB hadm hX)
    have h_eq_hyp_8316 : (E.S.res.primeDef_126 wittSubspaceDef_750).matrix_linear_eq_lem_3254 = E.S.res.primeDef_126 wittSubspaceDef_750 := by rw [← E.S.res.core_arithmetic_eq_zero_lem_838, hca]
    have h_eq_hyp_586 : (E.S.res.primeDef_126 yb).matrix_linear_eq_lem_3254 = E.S.res.primeDef_126 yb := by rw [← E.S.res.core_arithmetic_eq_zero_lem_838, hcb]
    have prod_prop_lem : dist (E.S.zmodZmodDef (wittSubspaceDef_750 ⊞₂ yb)) (E.S.zmodZmodDef wittSubspaceDef_750 ⊞₂ E.S.zmodZmodDef yb) ^ 2 ≤
        2 * (tensorLiouvilleDef_126 (E.S.zmodZmodDef wittSubspaceDef_750) (E.S.zmodZmodDef yb) - tensorLiouvilleDef_126 wittSubspaceDef_750 yb) := by
      have h := ArtinDedekindLSeries.ConvexMeasureIncNs.core_arithmetic_le_lem_1800 E.S.res wittSubspaceDef_750 yb
      rw [h_eq_hyp_8316, h_eq_hyp_586, hca, hcb] at h
      exact h
    have hneg : -(E.sc.e * E.sc.T ^ 2) ≤ tensorLiouvilleDef_126 wittSubspaceDef_750 yb :=
      ArtinGaloisNs36.ArtinGaloisNs2814.artin_galois_le_lem_1428 E.ℛ hc1 (h_step_hyp_36928 a hA) (h_step_hyp_36928 b hB) hadm hadm hX hX
    have h_le_hyp_7034 := artin_galois_le_lem_2546 E f hV
    have h_le_hyp_14548 : ((E.matrix_linear_eq_lem_60 (IsConvexMeasureLtPred22 E f s) + E.matrix_linear_eq_lem_60 (convexMeasureDef_220 E f V) : ℕ) : ℝ) ≤ E.Z ^ 3 := by
      have h3 := witt_subspace_le_lem_1034 E h_mem_hyp_2948 hf
      have h4 : ((E.matrix_linear_eq_lem_60 (IsConvexMeasureLtPred22 E f s) + E.matrix_linear_eq_lem_60 (convexMeasureDef_220 E f V) : ℕ) : ℝ) ≤ (E.matrix_linear_eq_lem_60 f : ℝ) := by
        exact_mod_cast h_le_hyp_7034
      have h5 : (0 : ℝ) ≤ E.Z ^ 3 := by positivity
      linarith
    have artin_galois_eq_lem_3870 : E.SchemesCurvesNs40 m (E.matrix_linear_eq_lem_60 (IsConvexMeasureLtPred22 E f s) + E.matrix_linear_eq_lem_60 (convexMeasureDef_220 E f V)) q := artin_galois_eq_lem_3972 E h_le_hyp_7034 h_step_hyp_57970
    have matrix_eq_zero_lem_168 := artin_galois_prop_lem_968 E hX
    have hpr : ∀ i : Option Empty,
        card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 (E.matrix_linear_eq_lem_60 (IsConvexMeasureLtPred22 E f s) + E.matrix_linear_eq_lem_60 (convexMeasureDef_220 E f V)) ((fun _ => X) i) ω ≠
          E.matrixDef_884 1 (E.matrix_linear_eq_lem_60 (IsConvexMeasureLtPred22 E f s) + E.matrix_linear_eq_lem_60 (convexMeasureDef_220 E f V)) (q := fun _ => q) (fun _ => X) i ω) ≤
          E.sc.τ / 16 := by
      intro i
      rw [CombinatoricsGraphNs104.convex_measure_eq_zero_lem_50]
      · have := E.sc.core_arithmetic_lt_lem_244
        positivity
      · intro ω h
        apply h
        cases i with
        | none =>
          simp only [SchemesCurvesNs564.matrixDef_884, abs_eq_lem_454, Finset.sum_singleton, Matrix.one_apply_eq, one_smul]
        | some x => exact x.elim
    have h_step_hyp_2280 : ∀ (i : Option Empty) τ j μ', (fun _ : Option Empty => b) i τ j μ' ≤ E.IsSubmoduleIffPred (convexMeasureDef_220 E f V) τ j μ' := by
      intro _ τ j μ'
      simp only [h_step_hyp_47810]
      rw [← convex_measure_eq_lem_4972]
      exact convex_measure_le_lem_408 E hle {V} τ j μ'
    have ho := hc₁ E h_step_hyp_23638 (μ := Empty) m (IsConvexMeasureLtPred22 E f s) (convexMeasureDef_220 E f V) (fun _ => a) (fun _ => b) 1
      (fun _ => q) (fun _ => q) (fun _ => X) (fun _ => X) (Or.inl rfl) (by simp) h_eq_hyp_3992 h_mem_hyp_2948 hmn
      (fun τ j => (artin_galois_le_lem_1562 E f s τ j).trans (hf τ j)) (fun τ j => (artin_galois_le_lem_1562 E f {V} τ j).trans (hf τ j))
      (convex_measure_prop_lem_610 E f f hV) h_le_hyp_14548 (fun _ => ⟨h_eq_hyp_3992, hmn, h_mem_hyp_2948, hA, hadm⟩) (fun _ => ⟨h_eq_hyp_3992, hmn, h_mem_hyp_2948, hB, hadm⟩)
      (fun _ => convex_measure_le_lem_408 E hle s) h_step_hyp_2280 (fun _ => artin_galois_eq_lem_3870) (fun _ => artin_galois_eq_lem_3870) matrix_eq_zero_lem_168 matrix_eq_zero_lem_168 hpr
    rw [artin_galois_eq_lem_3814, artin_galois_eq_lem_3814, ← hx2] at ho
    have h2 : dist (E.S.zmodZmodDef (wittSubspaceDef_750 ⊞₂ yb)) (E.S.zmodZmodDef wittSubspaceDef_750 ⊞₂ E.S.zmodZmodDef yb) ≤ 2 * x := by
      have hd := dist_nonneg (x := E.S.zmodZmodDef (wittSubspaceDef_750 ⊞₂ yb)) (y := E.S.zmodZmodDef wittSubspaceDef_750 ⊞₂ E.S.zmodZmodDef yb)
      nlinarith
    have h3 : dist (E.S.zmodZmodDef wittSubspaceDef_750 ⊞₂ E.S.zmodZmodDef yb) (E.S.zmodZmodDef yb ⊞₂ Y) ≤ dist (E.S.zmodZmodDef wittSubspaceDef_750) Y := by
      rw [CoreArithmeticNs3666.convex_measure_eq_lem_5090 (E.S.zmodZmodDef yb) Y]
      have h := CoreArithmeticNs3666.convex_measure_eq_lem_7224 (E.S.zmodZmodDef wittSubspaceDef_750) (E.S.zmodZmodDef yb) Y (E.S.zmodZmodDef yb)
      rw [dist_self, add_zero] at h
      exact h
    have h4 := dist_triangle4 (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 (a + b) q X)) (E.S.zmodZmodDef (wittSubspaceDef_750 ⊞₂ yb))
      (E.S.zmodZmodDef wittSubspaceDef_750 ⊞₂ E.S.zmodZmodDef yb) (E.S.zmodZmodDef yb ⊞₂ Y)
    show dist (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 (a + b) q X)) (E.S.zmodZmodDef yb ⊞₂ Y) ≤ 3 * x + dist (E.S.zmodZmodDef wittSubspaceDef_750) Y
    linarith
  have key : ∀ l : List ((L ≃ₐ[ℚ] L) × ℕ), l.Nodup →
      dist (E.core_arithmetic_le_lem_14 (E.convex_measure_ne_zero_lem_166 (convexMeasureDef_392 E v l.toFinset)) q X)
          ((l.map fun V => E.core_arithmetic_le_lem_14 (E.convex_measure_ne_zero_lem_166 (E.matrixDef_392 v V)) q X).foldr (· ⊞₂ ·) 0) ≤
        l.length * (3 * x) := by
    intro l
    induction l with
    | nil =>
      intro _
      have h0 : E.convex_measure_ne_zero_lem_166 (convexMeasureDef_392 E v (([] : List ((L ≃ₐ[ℚ] L) × ℕ)).toFinset)) = 0 := by
        funext τ j μ
        simp [SchemesCurvesNs564.convex_measure_ne_zero_lem_166, convexMeasureDef_392]
      rw [h0]
      show dist (E.S.res.primeDef_126 (E.ℛ.matrix_linear_exists_lem_470 0 q X)) 0 ≤ _
      rw [E.ℛ.zero q X]
      have h := (E.S.res.convex_measure_eq_lem_1674 0).2
      unfold CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem at h
      rw [h]
      simp
    | cons V t ih =>
      intro hl
      rw [List.nodup_cons] at hl
      have hV : V ∉ t.toFinset := by simpa using hl.1
      have hs := step t.toFinset V hV ((t.map fun V => E.core_arithmetic_le_lem_14 (E.convex_measure_ne_zero_lem_166 (E.matrixDef_392 v V)) q X).foldr (· ⊞₂ ·) 0)
      have hi := ih hl.2
      simp only [List.toFinset_cons, List.map_cons, List.foldr_cons, List.length_cons]
      push_cast
      linarith
  have hfin := key E.IsSumProdNeZeroPred.toList E.IsSumProdNeZeroPred.nodup_toList
  rw [Finset.toList_toFinset, convex_measure_eq_lem_5770, Finset.length_toList] at hfin
  have hcard := card_le_lem_596 E
  have h_prod_hyp_16 : dist (E.core_arithmetic_le_lem_14 (E.convex_measure_ne_zero_lem_166 v) q X) (core_arithmetic_prop_lem_1546 E.IsSumProdNeZeroPred fun V => E.core_arithmetic_le_lem_14 (E.convex_measure_ne_zero_lem_166 (E.matrixDef_392 v V)) q X) ≤
      E.Z ^ 2 * (3 * x) :=
    le_trans hfin (mul_le_mul_of_nonneg_right hcard (by positivity))
  refine le_trans h_prod_hyp_16 ?_
  have h_lt_hyp_1880 : 0 < E.Z ^ k := by positivity
  have heq : E.Z ^ 2 * (3 * x) = 3 / E.Z * (E.Z ^ k)⁻¹ := by
    rw [hx, pow_add]
    field_simp
  rw [heq]
  have h_le_hyp_11596 : 3 / E.Z ≤ 1 := by
    rw [div_le_one h_diff_hyp]
    linarith [E.prop_fld_1142]
  calc 3 / E.Z * (E.Z ^ k)⁻¹ ≤ 1 * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_right h_le_hyp_11596 (by positivity)
    _ = (E.Z ^ k)⁻¹ := one_mul _

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1624

end

