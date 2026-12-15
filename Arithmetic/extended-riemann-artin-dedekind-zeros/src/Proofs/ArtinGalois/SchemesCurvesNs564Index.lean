module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois166
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart13
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart2
public import Proofs.ConvexMeasure.SchemesCurvesNs564ConvexMeasureLt
public import Proofs.ConvexMeasure.SchemesCurvesNs564SumMem760
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLe
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisEqPart4
public import Proofs.ArtinGalois.SchemesCurvesNs564SumMem1200
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem index (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (n m F : ℕ) (f : ι → ArtinGaloisNs950 L) (Λ : ℝ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ n → n ≤ m → F ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      (∀ a τ j, f a τ j ≤ n) → (∀ a τ j, f a τ j ≠ 0 → j + E.m₁ < E.CoreArithmeticNs2718) →
      (∀ a b, a ≠ b → ∀ τ j, f a τ j = 0 ∨ f b τ j = 0) →
      (∀ a, ∀ x y : (L ≃ₐ[ℚ] L) × ℕ, f a x.1 x.2 ≠ 0 → f a y.1 y.2 ≠ 0 → E.IsLogExpLePred8 x = E.IsLogExpLePred8 y → x = y) →
      (∀ V, E.sumDef_312 (sumDef_508 f) V ≤ F) → (∀ a τ j, f a τ j ≠ 0 → E.expDef_24 (j + 1) ≤ Λ) →
      (F : ℝ) * Λ / E.P ≤ E.A → 0 ≤ Λ →
      ∃ σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ, (∀ V j, 0 ≤ σ V j) ∧ (∀ V j, σ V j ≤ F * Λ / E.P) ∧
        ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 σ F)) ∧ E.ArtinGaloisNs1166 m F (E.Z ^ k)⁻¹ (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 σ F)) ∧
        ∀ (q : ℕ) [NeZero q] (X : towerBound → convexMeasureDef_696 E.w.D q), ConvexMeasureNs1540 E.w E.sc m q → E.IsArtinGaloisLePred72 m (2 * F) q →
          (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → MatrixLinearNs1134 X →
          (E.A : ℝ) * sumDef_566 m (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 σ F)) + E.CoreArithmeticNs30 (sumDef_508 f) -
              (Real.sqrt E.N₁)⁻¹ * ∑ a, ∑ τ, ∑ j ∈ Finset.range E.CoreArithmeticNs2718,
                norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (artinGaloisDef_1080 τ j (f a τ j))) q X) * norm_integral_eq_of_measurable_lem (E.prodDef_2 (σ (E.IsLogExpLePred8 (τ, j))) F X) -
              E.g.β * (E.Z ^ k)⁻¹ ≤
            ∑ a, E.S.b (E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (f a)) q X) (E.S.nu_2 (E.A • E.ℛ.matrix_linear_exists_lem_470 (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 σ F)) q X)) := by
  intro κ k
  obtain ⟨matrixDef_284, hR⟩ := convex_measure_prop_lem_28 hH k
  obtain ⟨mvpoly_poly_eq_lem_1628, hP⟩ := exp_sum_ne_zero_lem_2 hH (k + κ + 4)
  obtain ⟨cS, hS⟩ := sum_ne_zero_lem_48 hH (k + κ + 4)
  obtain ⟨cN, hN⟩ := artin_galois_eq_zero_lem_732 (L := L)
  refine ⟨max (max matrixDef_284 mvpoly_poly_eq_lem_1628) (max cS (max cN (k + 4))), ?_⟩
  intro E hE ι _ _ n m F f Λ hcard hn hnm h_eq_hyp_1120 h_mem_hyp_2948 hmn h_lin_indep_not_hyp hbelow hdisj matrix_linear_le_lem_796 h_eq_hyp_7156 mvpoly_poly_ideal_exists_lem_42 h_eq_hyp_4822 hΛ
  classical
  have h : E.ArtinGaloisStruct502 f n m F Λ :=
    ⟨hn, hnm, h_eq_hyp_1120, h_mem_hyp_2948, hmn, h_lin_indep_not_hyp, hbelow, hdisj, matrix_linear_le_lem_796, h_eq_hyp_7156, mvpoly_poly_ideal_exists_lem_42, h_eq_hyp_4822, hΛ⟩
  have hR' := hR E (hE.mono (le_max_of_le_left (le_max_left _ _))) f n m F Λ h
  have hu : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have hu0 : 0 < E.Z := by linarith
  have hβ : 0 < E.g.β := E.g.val_fld_5168
  have hT : E.Z ^ (k + 4) ≤ E.sc.T :=
    (hE.mono (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))).2.1
  have hmem : ∀ τ j, j < E.CoreArithmeticNs2718 → E.IsLogExpLePred8 (τ, j) ∈ E.IsSumProdNeZeroPred := by
    intro τ j hj
    unfold IsSumProdNeZeroPred
    exact Finset.mem_image.2 ⟨(τ, j), by simp [hj], rfl⟩
  let σ' : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ := fun V => if V ∈ E.IsSumProdNeZeroPred then E.artinGaloisDef_1282 (sumDef_508 f) V else 0
  have h_le_hyp_7310 : ∀ V j, 0 ≤ σ' V j := by
    intro V j
    by_cases hV : V ∈ E.IsSumProdNeZeroPred
    · simp only [σ', if_pos hV]
      exact Local2.CoreArithmeticNs132.combinatorics_graph_le_lem_702 (fun i _ => E.artin_galois_le_lem_3190 _ V i) j
    · simp only [σ', if_neg hV, Pi.zero_apply, le_refl]
  have h_le_hyp_6834 : ∀ V j, σ' V j ≤ F * Λ / E.P := by
    intro V j
    by_cases hV : V ∈ E.IsSumProdNeZeroPred
    · simp only [σ', if_pos hV]
      exact E.artin_galois_le_lem_390 h hV j
    · simp only [σ', if_neg hV, Pi.zero_apply]
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hΛ) (Nat.cast_nonneg _)
  have h_step_hyp_7972 : E.IsArtinGaloisLtPred38 σ' F = E.IsArtinGaloisLtPred38 (E.artinGaloisDef_1282 (sumDef_508 f)) F := by
    funext τ j l
    unfold IsArtinGaloisLtPred38
    by_cases h1 : j < E.CoreArithmeticNs2718 ∧ E.IsLogExpLePred8 (τ, j) = (τ, j) ∧ l < F
    · have hV : (τ, j) ∈ E.IsSumProdNeZeroPred := by
        have := hmem τ j h1.1
        rwa [h1.2.1] at this
      simp only [if_pos h1, σ', if_pos hV]
    · simp only [if_neg h1]
  refine ⟨σ', h_le_hyp_7310, h_le_hyp_6834, h_step_hyp_7972 ▸ hR'.1, h_step_hyp_7972 ▸ hR'.2, ?_⟩
  intro q _ X hadm h_step_hyp_28210 hq hX
  rw [h_step_hyp_7972]
  have h_step_hyp_22378 : ∀ a, ∑ τ, ∑ j ∈ Finset.range E.CoreArithmeticNs2718,
      norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (artinGaloisDef_1080 τ j (f a τ j))) q X) * norm_integral_eq_of_measurable_lem (E.prodDef_2 (σ' (E.IsLogExpLePred8 (τ, j))) F X) =
        ∑ τ, ∑ j ∈ Finset.range E.CoreArithmeticNs2718, norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (artinGaloisDef_1080 τ j (f a τ j))) q X) *
          norm_integral_eq_of_measurable_lem (E.prodDef_2 (E.artinGaloisDef_1282 (sumDef_508 f) (E.IsLogExpLePred8 (τ, j))) F X) := by
    intro a
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun j hj => ?_
    simp only [σ', if_pos (hmem τ j (Finset.mem_range.1 hj))]
  simp only [h_step_hyp_22378]
  set Θ := E.IsArtinGaloisLtPred38 (E.artinGaloisDef_1282 (sumDef_508 f)) F with hΘ
  set n0 := E.S.nu_2 (E.A • E.ℛ.matrix_linear_exists_lem_470 (E.convex_measure_ne_zero_lem_166 Θ) q X) with core_arithmetic_le_lem_1142
  have h_step_hyp_2598 : E.ArtinGaloisNs1154 m (E.convex_measure_ne_zero_lem_166 Θ) q := ⟨le_trans hn hnm, hmn, h_mem_hyp_2948, hR'.1, hadm⟩
  obtain ⟨hvol, hdist⟩ := hN E (hE.mono (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
    m q (E.convex_measure_ne_zero_lem_166 Θ) X h_step_hyp_2598 hX
  have h_step_hyp_57970 : E.SchemesCurvesNs40 m F q := E.artin_galois_eq_lem_1920 h_step_hyp_28210
  have val_fld_6084 : (F : ℝ) ≤ E.Z ^ 3 := by
    have h1 : (F : ℝ) ≤ m := by exact_mod_cast h_eq_hyp_1120
    have h2 : E.Z ≤ E.Z ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  set x := E.g.β * (E.Z ^ (k + κ + 4))⁻¹ with hx
  have h_mem_hyp_1784 : ∀ a, ∑ τ, ∑ j ∈ Finset.range E.CoreArithmeticNs2718,
      E.S.b (E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (artinGaloisDef_1080 τ j (f a τ j))) q X) n0 - x ≤ E.S.b (E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (f a)) q X) n0 := by
    intro a
    exact hS E (hE.mono (le_max_of_le_right (le_max_left _ _))) m F q (f a) X n0 (le_trans hn hnm) val_fld_6084
      (fun τ j => le_trans (h_lin_indep_not_hyp a τ j) hnm) (matrix_linear_le_lem_796 a)
      (fun V => le_trans (E.artin_galois_le_lem_376 (fun τ j =>
        Finset.single_le_sum (f := fun b => f b τ j) (fun b _ => Nat.zero_le _) (Finset.mem_univ a)) V)
        (h_eq_hyp_7156 V))
      (E.artin_galois_prop_lem_2568 (f a) (fun τ j => le_trans (h_lin_indep_not_hyp a τ j) hnm) (le_trans hn hnm) hmn h_mem_hyp_2948 hadm)
      h_step_hyp_57970 hX hvol hdist
  have h_step_hyp_22144 : ∀ a τ j, E.artinGaloisDef_610 * ∑ l ∈ Finset.range (f a τ j),
        E.artinGaloisDef_1208 (sumDef_508 f) (E.IsLogExpLePred8 (τ, j)) (E.artinGaloisDef_298 j) l -
      (Real.sqrt E.N₁)⁻¹ * (norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (artinGaloisDef_1080 τ j (f a τ j))) q X) *
        norm_integral_eq_of_measurable_lem (E.prodDef_2 (E.artinGaloisDef_1282 (sumDef_508 f) (E.IsLogExpLePred8 (τ, j))) F X)) - x ≤
      E.S.b (E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (artinGaloisDef_1080 τ j (f a τ j))) q X) n0 := by
    intro a τ j
    by_cases hz : f a τ j = 0
    · rw [hz, E.artin_galois_eq_zero_lem_302, E.card_eq_zero_lem_24, E.artin_galois_eq_zero_lem_490]
      have : 0 < x := by positivity
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_mul]
      linarith
    · have := hP E (hE.mono (le_max_of_le_left (le_max_right _ _))) f n m F Λ q X a τ j h hz hadm h_step_hyp_28210 hq hX
      rw [← mul_assoc]
      exact this
  have h_step_hyp_44948 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.range E.CoreArithmeticNs2718) => h_step_hyp_22144 a τ j
  have h_eq_hyp_1790 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h_mem_hyp_1784 a
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum] at h_step_hyp_44948 h_eq_hyp_1790
  have hreg := E.sum_mem_lem_1200 h (fun V k l => E.artinGaloisDef_1208 (sumDef_508 f) V k l)
  have hst := E.sum_le_lem_1568 (sumDef_508 f) h_eq_hyp_7156
  have h_sum_hyp_258 := E.sum_mem_lem_760 σ' h_eq_hyp_1120 h_le_hyp_7310 (fun V j => le_trans (h_le_hyp_6834 V j) h_eq_hyp_4822)
  rw [h_step_hyp_7972] at h_sum_hyp_258
  have h_step_hyp_43760 : ∑ V ∈ E.IsSumProdNeZeroPred, E.artinGaloisDef_610 * ∑ j ∈ Finset.range F, σ' V j =
      E.artinGaloisDef_610 * ∑ V ∈ E.IsSumProdNeZeroPred, ∑ j ∈ Finset.range F, E.artinGaloisDef_1282 (sumDef_508 f) V j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun V hV => ?_
    simp only [σ', if_pos hV]
  rw [h_step_hyp_43760] at h_sum_hyp_258
  obtain ⟨hc1, norm_le_lem_26, h_ne_zero_hyp_608, val_fld_1682⟩ := E.card_le_lem_112 (ι := ι) κ hcard
  have key : ∀ (y : ℝ) (κ' j : ℕ), 0 ≤ y → y ≤ E.Z ^ κ' → y * (E.Z ^ (j + κ'))⁻¹ ≤ (E.Z ^ j)⁻¹ := by
    intro y κ' j hy0 hy
    rw [pow_add, mul_inv]
    calc y * ((E.Z ^ j)⁻¹ * (E.Z ^ κ')⁻¹) = (E.Z ^ j)⁻¹ * (y * (E.Z ^ κ')⁻¹) := by ring
      _ ≤ (E.Z ^ j)⁻¹ * 1 := by
        gcongr
        rw [mul_inv_le_iff₀ (by positivity), one_mul]
        exact hy
      _ = (E.Z ^ j)⁻¹ := mul_one _
  have e1 : (Fintype.card ι : ℝ) * x ≤ E.g.β * (E.Z ^ (k + 2))⁻¹ := by
    have hc : (Fintype.card ι : ℝ) ≤ E.Z ^ (κ + 2) := le_trans hcard (pow_le_pow_right₀ (by linarith) (by omega))
    have := key _ (κ + 2) (k + 2) (Nat.cast_nonneg _) hc
    rw [show k + 2 + (κ + 2) = k + κ + 4 by ring] at this
    rw [hx]
    calc (Fintype.card ι : ℝ) * (E.g.β * (E.Z ^ (k + κ + 4))⁻¹)
        = E.g.β * ((Fintype.card ι : ℝ) * (E.Z ^ (k + κ + 4))⁻¹) := by ring
      _ ≤ E.g.β * (E.Z ^ (k + 2))⁻¹ := mul_le_mul_of_nonneg_left this hβ.le
  have e2 : (Fintype.card ι : ℝ) * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((E.CoreArithmeticNs2718 : ℝ) * x)) ≤
      E.g.β * (E.Z ^ (k + 2))⁻¹ := by
    have := key _ (κ + 2) (k + 2) (by positivity) hc1
    rw [show k + 2 + (κ + 2) = k + κ + 4 by ring] at this
    rw [hx]
    calc (Fintype.card ι : ℝ) * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((E.CoreArithmeticNs2718 : ℝ) * (E.g.β * (E.Z ^ (k + κ + 4))⁻¹)))
        = E.g.β * ((Fintype.card ι : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.CoreArithmeticNs2718 * (E.Z ^ (k + κ + 4))⁻¹) := by
          ring
      _ ≤ E.g.β * (E.Z ^ (k + 2))⁻¹ := mul_le_mul_of_nonneg_left this hβ.le
  have val_fld_3972 : ∑ V ∈ E.IsSumProdNeZeroPred, (E.sumDef_312 (sumDef_508 f) V : ℝ) ≤ E.Z ^ 3 := by
    calc ∑ V ∈ E.IsSumProdNeZeroPred, (E.sumDef_312 (sumDef_508 f) V : ℝ) ≤ ∑ _V ∈ E.IsSumProdNeZeroPred, (F : ℝ) :=
          Finset.sum_le_sum fun V _ => by exact_mod_cast h_eq_hyp_7156 V
      _ = (E.IsSumProdNeZeroPred.card : ℝ) * F := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ E.Z ^ 2 * E.Z := by
          have h1 : (F : ℝ) ≤ E.Z := le_trans (by exact_mod_cast h_eq_hyp_1120) h_mem_hyp_2948
          exact mul_le_mul norm_le_lem_26 h1 (Nat.cast_nonneg _) (by positivity)
      _ = E.Z ^ 3 := by ring
  have matrix_linear_eq_lem_9940 : E.artinGaloisDef_610 * (E.g.β / E.sc.T * ∑ V ∈ E.IsSumProdNeZeroPred, (E.sumDef_312 (sumDef_508 f) V : ℝ)) ≤
      E.g.β * (E.Z ^ (k + 1))⁻¹ := by
    have val_fld_2864 : 0 < E.sc.T := lt_of_lt_of_le (by positivity) hT
    have hs0 : 0 ≤ ∑ V ∈ E.IsSumProdNeZeroPred, (E.sumDef_312 (sumDef_508 f) V : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have h1 : E.g.β / E.sc.T * ∑ V ∈ E.IsSumProdNeZeroPred, (E.sumDef_312 (sumDef_508 f) V : ℝ) ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ := by
      have h2 : E.g.β / E.sc.T ≤ E.g.β * (E.Z ^ (k + 4))⁻¹ := by
        rw [div_eq_mul_inv]
        gcongr
      have h3 := key (∑ V ∈ E.IsSumProdNeZeroPred, (E.sumDef_312 (sumDef_508 f) V : ℝ)) 3 (k + 1) hs0 val_fld_3972
      rw [show k + 1 + 3 = k + 4 by ring] at h3
      calc E.g.β / E.sc.T * ∑ V ∈ E.IsSumProdNeZeroPred, (E.sumDef_312 (sumDef_508 f) V : ℝ)
          ≤ E.g.β * (E.Z ^ (k + 4))⁻¹ * ∑ V ∈ E.IsSumProdNeZeroPred, (E.sumDef_312 (sumDef_508 f) V : ℝ) :=
            mul_le_mul_of_nonneg_right h2 hs0
        _ = E.g.β * ((∑ V ∈ E.IsSumProdNeZeroPred, (E.sumDef_312 (sumDef_508 f) V : ℝ)) * (E.Z ^ (k + 4))⁻¹) := by ring
        _ ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ := mul_le_mul_of_nonneg_left h3 hβ.le
    have h4 : 0 ≤ E.g.β / E.sc.T * ∑ V ∈ E.IsSumProdNeZeroPred, (E.sumDef_312 (sumDef_508 f) V : ℝ) := by positivity
    calc E.artinGaloisDef_610 * (E.g.β / E.sc.T * ∑ V ∈ E.IsSumProdNeZeroPred, (E.sumDef_312 (sumDef_508 f) V : ℝ))
        ≤ 1 * (E.g.β / E.sc.T * ∑ V ∈ E.IsSumProdNeZeroPred, (E.sumDef_312 (sumDef_508 f) V : ℝ)) :=
          mul_le_mul_of_nonneg_right val_fld_1682 h4
      _ = E.g.β / E.sc.T * ∑ V ∈ E.IsSumProdNeZeroPred, (E.sumDef_312 (sumDef_508 f) V : ℝ) := one_mul _
      _ ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ := h1
  have matrix_linear_eq_lem_662 : 2 * (E.g.β * (E.Z ^ (k + 2))⁻¹) + E.g.β * (E.Z ^ (k + 1))⁻¹ ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have hZ2 : (2 : ℝ) ≤ E.Z ^ 1 := by rw [pow_one]; linarith
    have h1 := key 2 1 (k + 1) (by norm_num) hZ2
    rw [show k + 1 + 1 = k + 2 by ring] at h1
    have h3 : 2 * (E.Z ^ (k + 2))⁻¹ + (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
      have h5 : (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ / 2 := by
        have := key 2 1 k (by norm_num) hZ2
        linarith
      have core_arithmetic_eq_lem_23628 : 2 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ (k + 1))⁻¹ := by linarith
      linarith
    calc 2 * (E.g.β * (E.Z ^ (k + 2))⁻¹) + E.g.β * (E.Z ^ (k + 1))⁻¹
        = E.g.β * (2 * (E.Z ^ (k + 2))⁻¹ + (E.Z ^ (k + 1))⁻¹) := by ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left h3 hβ.le
  rw [hreg] at h_step_hyp_44948
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564

end
