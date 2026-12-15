import Mathlib
import Proofs.MatrixLinear.ADiffOnDiff
import Proofs.CoreArithmetic.CombinatoricsGraphNs164CoreArithmeticCard
import Proofs.ComplexAnalytic.ComplexAnalyticNs116NormLe228
import Proofs.CoreArithmetic.ComplexAnalyticNs116LogAbsExists
import Proofs.CoreArithmetic.CoreArithmeticNs2040DiffOnDiff
import Proofs.CombinatoricsGraph.CoreArithmeticNs2040CombinatoricsGraphLt
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs164NormLtAbs
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs164CombinatoricsGraph228
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs164CardEqZero
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs164LogLe1574
import Proofs.CoreArithmetic.CombinatoricsGraphNs164CoreArithmetic3460

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.A.CombinatoricsGraphNs164

open Metric

set_option maxHeartbeats 400000 in
theorem CardStruct34 (μ : ℕ) (κ : ℝ) (m p : ℕ) (hκ : 1 ≤ κ) : ∃ C : ℝ,
    ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c : ∀ a, ℂ → J a → ℂ)
      (h_step_hyp_4124 : ℂ) (ρ r η : ℝ), Fintype.card ι ≤ p → (∀ a, Fintype.card (J a) ≤ m) → 0 < ρ →
      (∀ a α, (∀ z ∈ ball h_step_hyp_4124 (3 * ρ), c a z α = 0) ∨
        ∀ ζ ∈ ball h_step_hyp_4124 (matrixLinearDef_20 μ κ * ρ), IsDiffOnDiffNormExistsPred μ κ ρ (fun z => c a z α) ζ) →
      (∀ a, ∃ α, ∃ z ∈ ball h_step_hyp_4124 (3 * ρ), c a z α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      CoreArithmeticNs1474 c r η (ball h_step_hyp_4124 (matrixLinearDef_20 μ κ * ρ / 2)) (C * r⁻¹ ^ 2 * Real.log (1 / η)) := by
  classical
  have h_le_hyp_11494 := combinatorics_graph_le_lem_2554 μ
  have hσ2 := combinatorics_graph_le_lem_2868 μ
  have hμ0 : (0 : ℝ) ≤ μ := Nat.cast_nonneg μ
  set MatrixLinearNs332 : ℝ := 1 + (p : ℝ) * m * μ with hZc
  set MatrixLinearNs650 : ℝ := ((μ : ℝ) + 1) ^ p with hKc
  set MatrixLinearNs2072 : ℝ := 4 + (p : ℝ) * ((μ : ℝ) + 1) ^ 2 * (8 * μ + 14) with hBc
  set CoreArithmeticNs3418 : ℝ := 100 / sig μ ^ 2 with h_ne_zero_hyp_604
  have h_le_hyp_9592 : 1 ≤ MatrixLinearNs332 := by
    have : (0 : ℝ) ≤ (p : ℝ) * m * μ := by positivity
    rw [hZc]
    linarith
  have h_le_hyp_4528 : 0 ≤ MatrixLinearNs650 := by positivity
  have h_le_hyp_12690 : 0 ≤ MatrixLinearNs2072 := by positivity
  have h_le_hyp_11096 : 0 ≤ CoreArithmeticNs3418 := by positivity
  refine ⟨MatrixLinearNs332 * (1 + MatrixLinearNs650 + MatrixLinearNs2072 * CoreArithmeticNs3418), ?_⟩
  intro ι _ J _ c h_step_hyp_4124 ρ r η hp hm hρ h_step_hyp_1538 hnz hr h_step_hyp_51420 hη h_le_hyp_14512
  have hθ : 0 < matrixLinearDef_20 μ κ := matrix_linear_lt_lem_164 μ κ hκ
  have h_le_hyp_10488 : matrixLinearDef_20 μ κ ≤ 1 / (16 * κ) := combinatorics_graph_le_lem_242 μ κ hκ
  have h_step_hyp_13438 : matrixLinearDef_20 μ κ ≤ 1 / 16 := h_le_hyp_10488.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  set θ := matrixLinearDef_20 μ κ with h_step_hyp_38700
  have hX := log_le_lem_26 hη h_le_hyp_14512
  have hR := combinatorics_graph_le_lem_602 hr h_step_hyp_51420
  set X := Real.log (1 / η) with h_step_hyp_53260
  set ArtinGaloisNs2232 := r⁻¹ ^ 2 with h_le_hyp_668
  let P : ∀ a, J a → Prop := fun a α => ¬ ∀ z ∈ ball h_step_hyp_4124 (3 * ρ), c a z α = 0
  have h_mem_hyp_856 : ∀ a α, P a α → ∀ ζ ∈ ball h_step_hyp_4124 (θ * ρ), IsDiffOnDiffNormExistsPred μ κ ρ (fun z => c a z α) ζ :=
    fun a α h => (h_step_hyp_1538 a α).resolve_left h
  have witt_subspace_eq_zero_lem_174 : ∀ a α, ¬ P a α → ∀ z ∈ ball h_step_hyp_4124 (3 * ρ), c a z α = 0 := fun a α h => not_not.1 h
  have h_step_hyp_38568 : ball h_step_hyp_4124 (θ * ρ) ⊆ ball h_step_hyp_4124 (3 * ρ) := ball_subset_ball (by nlinarith)
  have h_step_hyp_57570 : ball h_step_hyp_4124 (θ * ρ / 2) ⊆ ball h_step_hyp_4124 (θ * ρ) := ball_subset_ball (by nlinarith)
  have h_exists_hyp_2 : ∀ a, ∃ α, P a α := fun a => by
    obtain ⟨α, z, hz, hc⟩ := hnz a
    exact ⟨α, fun h => hc (h z hz)⟩
  obtain ⟨IsDedekindZetaDiffOnDiffExistsPred, h_step_hyp_23086, h_step_hyp_39476, h_card_hyp_116, h_mem_hyp_3606⟩ := card_eq_zero_lem_32 c P μ κ ρ h_step_hyp_4124 hρ
    (fun a α h => h_mem_hyp_856 a α h h_step_hyp_4124 (mem_ball_self (mul_pos hθ hρ))) hθ
  have hSig : (Fintype.card (Σ a, J a) : ℝ) ≤ p * m := by
    have : Fintype.card (Σ a, J a) ≤ p * m := by
      rw [Fintype.card_sigma]
      calc ∑ a, Fintype.card (J a) ≤ ∑ _a : ι, m := Finset.sum_le_sum fun a _ => hm a
        _ = Fintype.card ι * m := by simp
        _ ≤ p * m := Nat.mul_le_mul_right _ hp
    exact_mod_cast this
  have h_card_le_hyp_98 : (IsDedekindZetaDiffOnDiffExistsPred.card : ℝ) ≤ MatrixLinearNs332 := by
    refine h_card_hyp_116.trans ?_
    rw [hZc]
    nlinarith
  have coeff_ne_zero_of_val_lem : IsDedekindZetaDiffOnDiffExistsPred.Nonempty := ⟨h_step_hyp_4124, h_step_hyp_23086⟩
  choose sum_ne_zero_of_abs_lem h_mem_hyp_3726 h_norm_le_hyp_144 using fun u : ℂ => IsDedekindZetaDiffOnDiffExistsPred.exists_min_image (fun z => ‖u - z‖) coeff_ne_zero_of_val_lem
  have h_diff_on_diff_hyp_6 : ∀ u ∈ ball h_step_hyp_4124 (θ * ρ / 2), u ∉ IsDedekindZetaDiffOnDiffExistsPred →
      0 < ‖u - sum_ne_zero_of_abs_lem u‖ ∧ ‖u - sum_ne_zero_of_abs_lem u‖ < θ * ρ / 2 := by
    intro u hu IsConvexMeasureExistsPred82
    refine ⟨norm_pos_iff.2 (sub_ne_zero.2 fun h => IsConvexMeasureExistsPred82 (h ▸ h_mem_hyp_3726 u)), ?_⟩
    refine lt_of_le_of_lt (h_norm_le_hyp_144 u h_step_hyp_4124 h_step_hyp_23086) ?_
    simpa [dist_eq_norm] using hu
  set L : ℝ := 2 * ((μ : ℝ) + 1) / η with hL
  have val_fld_4714 : 8 ≤ L := by
    rw [hL, le_div_iff₀ hη]
    nlinarith
  have val_fld_5668 : 1 ≤ L := by linarith
  have hLμ : (μ : ℝ) ≤ L * (η / 2) := by
    have : L * (η / 2) = (μ : ℝ) + 1 := by
      rw [hL]
      field_simp
    linarith
  let Nf : Fin (μ + 1) → ℤ := fun l => ((l : ℕ) : ℤ)
  have h_step_hyp_60142 : Function.Injective Nf := fun x y h => Fin.ext (Nat.cast_injective (R := ℤ) h)
  let matrix_det_ne_zero_of_lin_indep_lem_4 : ℂ → ∀ a, Fin (μ + 1) → ℝ := fun ζ a l => ‖combinatoricsGraphDef_228 (c a) (P a) l ζ‖
  let ArtinGaloisNs636 : ℂ → Prop := fun u => ∀ a, CoreArithmeticNs3170 (matrix_det_ne_zero_of_lin_indep_lem_4 (sum_ne_zero_of_abs_lem u) a) Nf L (Real.log ‖u - sum_ne_zero_of_abs_lem u‖)
  let Flat : Set ℂ := {u | u ∈ ball h_step_hyp_4124 (θ * ρ / 2) ∧ u ∉ IsDedekindZetaDiffOnDiffExistsPred ∧ 4 * κ * ‖u - sum_ne_zero_of_abs_lem u‖ ≤ η * ρ ∧ ArtinGaloisNs636 u}
  let Shell : Set ℂ :=
    {u | u ∈ ball h_step_hyp_4124 (θ * ρ / 2) ∧ u ∉ IsDedekindZetaDiffOnDiffExistsPred ∧ ¬ (4 * κ * ‖u - sum_ne_zero_of_abs_lem u‖ ≤ η * ρ ∧ ArtinGaloisNs636 u)}
  have hcov : ball h_step_hyp_4124 (θ * ρ / 2) ⊆ ((↑IsDedekindZetaDiffOnDiffExistsPred : Set ℂ) ∪ Flat) ∪ Shell := by
    intro u hu
    by_cases IsConvexMeasureExistsPred82 : u ∈ IsDedekindZetaDiffOnDiffExistsPred
    · exact Or.inl (Or.inl IsConvexMeasureExistsPred82)
    by_cases hF : 4 * κ * ‖u - sum_ne_zero_of_abs_lem u‖ ≤ η * ρ ∧ ArtinGaloisNs636 u
    · exact Or.inl (Or.inr ⟨hu, IsConvexMeasureExistsPred82, hF.1, hF.2⟩)
    · exact Or.inr ⟨hu, IsConvexMeasureExistsPred82, hF⟩
  have matrixLinearDef_836 : CoreArithmeticNs1474 c r η (↑IsDedekindZetaDiffOnDiffExistsPred : Set ℂ) MatrixLinearNs332 := by
    refine core_arithmetic_prop_of_card_lem_2 c r η (K := IsDedekindZetaDiffOnDiffExistsPred) (fun x => {x.1}) ?_ ?_ fun x => Or.inr Set.subsingleton_singleton
    · rw [Fintype.card_coe]
      exact h_card_le_hyp_98
    · intro u hu
      exact Set.mem_iUnion.2 ⟨⟨u, hu⟩, rfl⟩
  let kf : ℂ → ι → Fin (μ + 1) := fun u a =>
    if h : CoreArithmeticNs3170 (matrix_det_ne_zero_of_lin_indep_lem_4 (sum_ne_zero_of_abs_lem u) a) Nf L (Real.log ‖u - sum_ne_zero_of_abs_lem u‖) then Classical.choose h else 0
  have matrix_linear_exists_of_mvpoly_poly_lem_80 : ∀ u ∈ Flat, ∀ a,
      ‖c a u - (u - sum_ne_zero_of_abs_lem u) ^ (kf u a : ℕ) • combinatoricsGraphDef_228 (c a) (P a) (kf u a) (sum_ne_zero_of_abs_lem u)‖ ≤
        η * (‖combinatoricsGraphDef_228 (c a) (P a) (kf u a) (sum_ne_zero_of_abs_lem u)‖ * ‖u - sum_ne_zero_of_abs_lem u‖ ^ (kf u a : ℕ)) ∧
      0 < ‖combinatoricsGraphDef_228 (c a) (P a) (kf u a) (sum_ne_zero_of_abs_lem u)‖ := by
    rintro u ⟨hu, IsConvexMeasureExistsPred82, h_norm_le_hyp_158, hG⟩ a
    obtain ⟨core_arithmetic_exists_lem_828, h_le_hyp_10174⟩ := h_diff_on_diff_hyp_6 u hu IsConvexMeasureExistsPred82
    have hg := hG a
    have hk : kf u a = Classical.choose hg := dif_pos hg
    have hspec := Classical.choose_spec hg
    rw [← hk] at hspec
    have hdom : ∀ l : Fin (μ + 1), l ≠ kf u a →
        L * ‖combinatoricsGraphDef_228 (c a) (P a) l (sum_ne_zero_of_abs_lem u)‖ * ‖u - sum_ne_zero_of_abs_lem u‖ ^ (l : ℕ) ≤
          ‖combinatoricsGraphDef_228 (c a) (P a) (kf u a) (sum_ne_zero_of_abs_lem u)‖ * ‖u - sum_ne_zero_of_abs_lem u‖ ^ (kf u a : ℕ) := by
      intro l hl
      have := hspec l hl
      simp only [matrix_det_ne_zero_of_lin_indep_lem_4, Nf, log_exp_eq_lem_10 _ core_arithmetic_exists_lem_828] at this
      exact this
    have h_step_hyp_47996 := h_step_hyp_39476 _ (h_mem_hyp_3726 u)
    have h_norm_le_hyp_120 : ‖u - sum_ne_zero_of_abs_lem u‖ ≤ ρ / 2 := by nlinarith
    refine ⟨combinatorics_graph_prop_of_norm_lem_4 (c a) (P a) μ κ ρ L η (sum_ne_zero_of_abs_lem u) u (kf u a) hρ hη val_fld_5668 hLμ core_arithmetic_exists_lem_828 h_norm_le_hyp_120 h_norm_le_hyp_158 hκ
      (fun α hP => h_mem_hyp_856 a α hP (sum_ne_zero_of_abs_lem u) h_step_hyp_47996)
      (fun α hP => witt_subspace_eq_zero_lem_174 a α hP u (h_step_hyp_38568 (h_step_hyp_57570 hu))) hdom, ?_⟩
    obtain ⟨α, hP⟩ := h_exists_hyp_2 a
    obtain ⟨-, -, convexMeasureDef_642, h_ne_zero_hyp_608, h_step_hyp_11710, -⟩ := h_mem_hyp_856 a α hP (sum_ne_zero_of_abs_lem u) h_step_hyp_47996
    have val_fld_2864 : 0 < ‖combinatoricsGraphDef_228 (c a) (P a) convexMeasureDef_642 (sum_ne_zero_of_abs_lem u)‖ := by
      refine norm_pos_iff.2 fun h => h_step_hyp_11710 ?_
      rw [← combinatorics_graph_eq_lem_3020 (c a) (P a) convexMeasureDef_642 (sum_ne_zero_of_abs_lem u) α hP, h]
      rfl
    by_cases hlk : (⟨convexMeasureDef_642, Nat.lt_succ_of_le h_ne_zero_hyp_608⟩ : Fin (μ + 1)) = kf u a
    · rw [← hlk]
      exact val_fld_2864
    · have h2 := hdom _ hlk
      simp only at h2
      have h1 : 0 < L * ‖combinatoricsGraphDef_228 (c a) (P a) convexMeasureDef_642 (sum_ne_zero_of_abs_lem u)‖ * ‖u - sum_ne_zero_of_abs_lem u‖ ^ convexMeasureDef_642 := by positivity
      by_contra hT
      have : ‖combinatoricsGraphDef_228 (c a) (P a) (kf u a) (sum_ne_zero_of_abs_lem u)‖ = 0 := le_antisymm (not_lt.1 hT) (norm_nonneg _)
      rw [this, zero_mul] at h2
      linarith
  have cF : CoreArithmeticNs1474 c r η Flat (MatrixLinearNs332 * MatrixLinearNs650 * 1) := by
    refine core_arithmetic_prop_of_card_abs_lem c r η Flat (fun u => (sum_ne_zero_of_abs_lem u, kf u)) (IsDedekindZetaDiffOnDiffExistsPred ×ˢ Finset.univ) _ 1
      (fun u _ => Finset.mem_product.2 ⟨h_mem_hyp_3726 u, Finset.mem_univ _⟩) ?_ zero_le_one ?_
    · rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul]
      apply mul_le_mul h_card_le_hyp_98 _ (by positivity) (by linarith)
      rw [hKc]
      push_cast
      exact pow_le_pow_right₀ (by linarith) hp
    rintro ⟨ζ, k⟩ _
    apply core_arithmetic_prop_lem_296
    rcases Set.eq_empty_or_nonempty {u | u ∈ Flat ∧ (sum_ne_zero_of_abs_lem u, kf u) = (ζ, k)} with he | ⟨u1, hu1, h_step_hyp_50448⟩
    · right
      rw [he]
      exact Set.subsingleton_empty
    left
    simp only [Prod.mk.injEq] at h_step_hyp_50448
    let T : ∀ a, J a → ℂ := fun a => combinatoricsGraphDef_228 (c a) (P a) (k a) ζ
    have h_lt_hyp_1728 : ∀ a, 0 < ‖T a‖ := by
      intro a
      have := (matrix_linear_exists_of_mvpoly_poly_lem_80 u1 hu1 a).2
      rw [h_step_hyp_50448.1, h_step_hyp_50448.2] at this
      exact this
    refine ⟨fun _ => 0, fun a _ => ((‖T a‖ : ℂ))⁻¹ • T a, fun u _ => by simpa using hr.le,
      fun a => differentiableOn_const _, ?_, ?_, ?_⟩
    · intro a q _
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h_lt_hyp_1728 a),
        inv_mul_cancel₀ (h_lt_hyp_1728 a).ne']
      norm_num
    · intro a
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h_lt_hyp_1728 a),
        inv_mul_cancel₀ (h_lt_hyp_1728 a).ne']
    · rintro u ⟨huF, huf⟩ a
      simp only [Prod.mk.injEq] at huf
      have hf := (matrix_linear_exists_of_mvpoly_poly_lem_80 u huF a).1
      rw [huf.1, huf.2] at hf
      obtain ⟨core_arithmetic_exists_lem_828, -⟩ := h_diff_on_diff_hyp_6 u huF.1 huF.2.1
      rw [huf.1] at core_arithmetic_exists_lem_828
      have hw : (u - ζ) ^ (k a : ℕ) ≠ 0 := pow_ne_zero _ (norm_pos_iff.1 core_arithmetic_exists_lem_828)
      have hn : ((‖T a‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (h_lt_hyp_1728 a).ne'
      refine ⟨((u - ζ) ^ (k a : ℕ) * (‖T a‖ : ℂ))⁻¹, ?_⟩
      have e : ((u - ζ) ^ (k a : ℕ) * (‖T a‖ : ℂ))⁻¹ • c a u - ((‖T a‖ : ℂ))⁻¹ • T a =
          ((u - ζ) ^ (k a : ℕ) * (‖T a‖ : ℂ))⁻¹ • (c a u - (u - ζ) ^ (k a : ℕ) • T a) := by
        rw [smul_sub, smul_smul]
        congr 2
        field_simp
      rw [e, norm_smul, norm_inv, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (h_lt_hyp_1728 a)]
      have hpos : 0 < ‖u - ζ‖ ^ (k a : ℕ) * ‖T a‖ := mul_pos (pow_pos core_arithmetic_exists_lem_828 _) (h_lt_hyp_1728 a)
      rw [inv_mul_le_iff₀ hpos]
      calc _ ≤ η * (‖T a‖ * ‖u - ζ‖ ^ (k a : ℕ)) := hf
        _ = _ := by ring
  have h_log_eq_hyp_6 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  choose cen prop_fld_860 using fun (ζ : ℂ) (a : ι) =>
    core_arithmetic_eq_lem_8138 (Fin (μ + 1)) (matrix_det_ne_zero_of_lin_indep_lem_4 ζ a) Nf L (fun i => norm_nonneg _) h_step_hyp_60142 (by linarith)
  obtain ⟨matrixLinearDef_1086, hI0, h_mem_hyp_752⟩ := card_le_lem_994 (Real.log 2) (Real.log (η * ρ / (4 * κ)))
    (Real.log (θ * ρ / 2)) h_log_eq_hyp_6
  choose h_step_hyp_46264 h_step_hyp_16554 h_step_hyp_4144 using fun (ζ : ℂ) (x : ι × Fin (Fintype.card (Fin (μ + 1)) ^ 2)) =>
    card_le_lem_994 (Real.log 2) (cen ζ x.1 x.2 - Real.log L) (cen ζ x.1 x.2 + Real.log L) h_log_eq_hyp_6
  let h_step_hyp_21910 : ℂ → Finset ℤ := fun ζ => matrixLinearDef_1086 ∪ Finset.univ.biUnion (h_step_hyp_46264 ζ)
  have h_step_hyp_8124 : ∀ ζ, ((h_step_hyp_21910 ζ).card : ℝ) ≤ MatrixLinearNs2072 * X := by
    intro ζ
    have hA := log_le_lem_1574 θ κ ρ η hκ hθ h_le_hyp_10488 hρ hη hX
    have hB : ∀ x, ((h_step_hyp_46264 ζ x).card : ℝ) ≤ (8 * μ + 14) * X := fun x =>
      (h_step_hyp_16554 ζ x).trans (log_le_lem_330 μ η L _ hη val_fld_5668 hL hX)
    have h := card_le_lem_470 matrixLinearDef_1086 (h_step_hyp_46264 ζ) (4 * X) ((8 * μ + 14) * X) (by linarith [hI0, hA]) hB
    have hcard : ((Fintype.card (ι × Fin (Fintype.card (Fin (μ + 1)) ^ 2)) : ℕ) : ℝ) ≤
        (p : ℝ) * ((μ : ℝ) + 1) ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by positivity)
    have h_dvd_hyp_98 : 0 ≤ (8 * (μ : ℝ) + 14) * X := by positivity
    have h_eq_hyp_32 := mul_le_mul_of_nonneg_right hcard h_dvd_hyp_98
    show ((matrixLinearDef_1086 ∪ Finset.univ.biUnion (h_step_hyp_46264 ζ)).card : ℝ) ≤ MatrixLinearNs2072 * X
    rw [hBc]
    nlinarith
  let IsCoreArithmeticEqPred1338 : ℂ → ℂ × ℤ := fun u => (sum_ne_zero_of_abs_lem u, ⌊Real.log ‖u - sum_ne_zero_of_abs_lem u‖ / Real.log 2⌋)
  have cS : CoreArithmeticNs1474 c r η Shell (MatrixLinearNs332 * (MatrixLinearNs2072 * X) * (100 / sig μ ^ 2 * ArtinGaloisNs2232)) := by
    refine core_arithmetic_prop_of_card_abs_lem c r η Shell IsCoreArithmeticEqPred1338 (IsDedekindZetaDiffOnDiffExistsPred.biUnion fun ζ => (h_step_hyp_21910 ζ).image fun n => (ζ, n)) _ _ ?_ ?_
      (by positivity) ?_
    · rintro u ⟨hu, IsConvexMeasureExistsPred82, hnot⟩
      obtain ⟨core_arithmetic_exists_lem_828, h_le_hyp_10174⟩ := h_diff_on_diff_hyp_6 u hu IsConvexMeasureExistsPred82
      refine Finset.mem_biUnion.2 ⟨sum_ne_zero_of_abs_lem u, h_mem_hyp_3726 u, Finset.mem_image.2 ⟨_, ?_, rfl⟩⟩
      by_cases hA : 4 * κ * ‖u - sum_ne_zero_of_abs_lem u‖ ≤ η * ρ
      · have hG : ¬ ArtinGaloisNs636 u := fun hG => hnot ⟨hA, hG⟩
        simp only [ArtinGaloisNs636, not_forall] at hG
        obtain ⟨a, ha⟩ := hG
        obtain ⟨j, hj⟩ := prop_fld_860 (sum_ne_zero_of_abs_lem u) a _ ha
        rw [abs_lt] at hj
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(a, j), Finset.mem_univ _,
          h_step_hyp_4144 (sum_ne_zero_of_abs_lem u) (a, j) _ (by linarith) (by linarith)⟩)
      · replace hA := not_le.1 hA
        have h_le_hyp_5262 : 0 < κ := by linarith
        refine Finset.mem_union_left _ (h_mem_hyp_752 _ ?_ ?_)
        · apply Real.log_le_log (by positivity)
          rw [div_le_iff₀ (by positivity)]
          linarith
        · exact Real.log_le_log core_arithmetic_exists_lem_828 h_le_hyp_10174.le
    · have h1 : (IsDedekindZetaDiffOnDiffExistsPred.biUnion fun ζ => (h_step_hyp_21910 ζ).image fun n => (ζ, n)).card ≤
          ∑ ζ ∈ IsDedekindZetaDiffOnDiffExistsPred, (h_step_hyp_21910 ζ).card :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun ζ _ => Finset.card_image_le)
      have h2 : ((IsDedekindZetaDiffOnDiffExistsPred.biUnion fun ζ => (h_step_hyp_21910 ζ).image fun n => (ζ, n)).card : ℝ) ≤
          ∑ ζ ∈ IsDedekindZetaDiffOnDiffExistsPred, ((h_step_hyp_21910 ζ).card : ℝ) := by exact_mod_cast h1
      refine h2.trans ((Finset.sum_le_sum fun ζ _ => h_step_hyp_8124 ζ).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right h_card_le_hyp_98 (by positivity)
    · rintro ⟨ζ, ν⟩ _
      refine core_arithmetic_prop_lem_3460 c P μ κ ρ r η (Real.exp (ν * Real.log 2)) h_step_hyp_4124 ζ IsDedekindZetaDiffOnDiffExistsPred sum_ne_zero_of_abs_lem _ hρ hθ h_step_hyp_13438 hr
        h_step_hyp_51420 hη (Real.exp_pos _) h_mem_hyp_856 witt_subspace_eq_zero_lem_174 h_exists_hyp_2 h_mem_hyp_3606 h_norm_le_hyp_144 ?_
      rintro u ⟨⟨hu, IsConvexMeasureExistsPred82, -⟩, huf⟩
      simp only [IsCoreArithmeticEqPred1338, Prod.mk.injEq] at huf
      obtain ⟨core_arithmetic_exists_lem_828, h_le_hyp_10174⟩ := h_diff_on_diff_hyp_6 u hu IsConvexMeasureExistsPred82
      have h1 := Int.floor_le (Real.log ‖u - sum_ne_zero_of_abs_lem u‖ / Real.log 2)
      have h2 := Int.lt_floor_add_one (Real.log ‖u - sum_ne_zero_of_abs_lem u‖ / Real.log 2)
      rw [huf.2] at h1 h2
      rw [huf.1] at h1 h2 core_arithmetic_exists_lem_828 h_le_hyp_10174
      rw [le_div_iff₀ h_log_eq_hyp_6] at h1
      rw [div_lt_iff₀ h_log_eq_hyp_6] at h2
      refine ⟨hu, huf.1, ?_, ?_, h_le_hyp_10174⟩
      · calc Real.exp (ν * Real.log 2) ≤ Real.exp (Real.log ‖u - ζ‖) := Real.exp_le_exp.2 h1
          _ = ‖u - ζ‖ := Real.exp_log core_arithmetic_exists_lem_828
      · calc ‖u - ζ‖ = Real.exp (Real.log ‖u - ζ‖) := (Real.exp_log core_arithmetic_exists_lem_828).symm
          _ < Real.exp (ν * Real.log 2 + Real.log 2) := Real.exp_lt_exp.2 (by linarith)
          _ = 2 * Real.exp (ν * Real.log 2) := by
              rw [Real.exp_add, Real.exp_log (by norm_num)]
              ring
  have core_arithmetic_eq_lem_7230 := core_arithmetic_prop_lem_1650 c r η (core_arithmetic_prop_lem_1650 c r η matrixLinearDef_836 cF) cS
  refine core_arithmetic_prop_lem_3172 c r η core_arithmetic_eq_lem_7230 hcov ?_
  have h_le_hyp_5738 : 1 ≤ ArtinGaloisNs2232 * X := by nlinarith
  have e1 : MatrixLinearNs332 + MatrixLinearNs332 * MatrixLinearNs650 * 1 + MatrixLinearNs332 * (MatrixLinearNs2072 * X) * (100 / sig μ ^ 2 * ArtinGaloisNs2232) =
      MatrixLinearNs332 * (1 + MatrixLinearNs650) + MatrixLinearNs332 * MatrixLinearNs2072 * CoreArithmeticNs3418 * (ArtinGaloisNs2232 * X) := by
    rw [h_ne_zero_hyp_604]
    ring
  rw [e1]
  have h1 : MatrixLinearNs332 * (1 + MatrixLinearNs650) ≤ MatrixLinearNs332 * (1 + MatrixLinearNs650) * (ArtinGaloisNs2232 * X) :=
    le_mul_of_one_le_right (by positivity) h_le_hyp_5738
  calc _ ≤ MatrixLinearNs332 * (1 + MatrixLinearNs650) * (ArtinGaloisNs2232 * X) + MatrixLinearNs332 * MatrixLinearNs2072 * CoreArithmeticNs3418 * (ArtinGaloisNs2232 * X) := by linarith
    _ = MatrixLinearNs332 * (1 + MatrixLinearNs650 + MatrixLinearNs2072 * CoreArithmeticNs3418) * ArtinGaloisNs2232 * X := by ring

end PolynomialRingsNs360.A.CombinatoricsGraphNs164

namespace PolynomialRingsNs360.A

open Metric PolynomialRingsNs360.A.CombinatoricsGraphNs164

theorem combinatorics_graph_eq_lem_1618 : PolynomialRingsNs360.A.ArtinGaloisNs1548 := by
  intro μ κ m p
  by_cases hκ : 1 ≤ κ
  · exact CardStruct34 μ κ m p hκ
  refine ⟨1, ?_⟩
  intro ι _ J _ c h_step_hyp_4124 ρ r η hp hm hρ h_step_hyp_1538 hnz hr h_step_hyp_51420 hη h_le_hyp_14512
  have hX := log_le_lem_26 hη h_le_hyp_14512
  have hR := combinatorics_graph_le_lem_602 hr h_step_hyp_51420
  by_cases hθ : 0 < matrixLinearDef_20 μ κ
  · have hι : IsEmpty ι := ⟨fun a => by
      obtain ⟨α, z, hz, hc⟩ := hnz a
      rcases h_step_hyp_1538 a α with h | h
      · exact hc (h z hz)
      · exact hκ (h h_step_hyp_4124 (mem_ball_self (mul_pos hθ hρ))).1⟩
    have polynomial_rings_eq_lem_148 : WittSubspaceNs76 c r η (ball h_step_hyp_4124 (matrixLinearDef_20 μ κ * ρ / 2)) :=
      ⟨fun _ => 0, fun a => isEmptyElim a, fun u _ => by simpa using hr.le,
        fun a => isEmptyElim a, fun a => isEmptyElim a, fun a => isEmptyElim a,
        fun u _ a => isEmptyElim a⟩
    refine core_arithmetic_prop_lem_3172 c r η (core_arithmetic_prop_lem_296 c r η (Or.inl polynomial_rings_eq_lem_148)) le_rfl ?_
    nlinarith
  · have he : ball h_step_hyp_4124 (matrixLinearDef_20 μ κ * ρ / 2) = ∅ := by
      rw [Metric.ball_eq_empty]
      have h_step_hyp_27092 := not_lt.1 hθ
      nlinarith
    rw [he]
    refine core_arithmetic_prop_lem_3172 c r η (artin_galois_prop_lem_2696 c r η) le_rfl ?_
    exact mul_nonneg (by positivity) (by linarith)

end PolynomialRingsNs360.A
