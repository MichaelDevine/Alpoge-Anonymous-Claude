import Mathlib
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs980AbsLe278
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs980CombinatoricsGraph180
import Proofs.CoreArithmetic.ComplexAnalyticNs116LogAbsExists
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs164NormLtAbs
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs744NormSumLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.A.CombinatoricsGraphNs980

open Metric PolynomialRingsNs360.A.CombinatoricsGraphNs164

theorem core_arithmetic_le_lem_6378 (Y η A : ℝ) (δ : ℕ) (hY : 2 ≤ Y) (h_lt_hyp_1032 : 0 < η) (h_le_hyp_6070 : η ≤ 1 / 4) (hA : 4 ≤ A) :
    2 ≤ Real.log (Y / η) ∧ 0 ≤ Real.log (1 / η) ∧ Real.log (1 / η) ≤ Real.log (Y / η) ∧
      Real.log (Y + 1) ≤ Real.log (Y / η) ∧ 0 ≤ Real.log (A * (Y + 2) ^ (2 * δ) / η) ∧
      Real.log (A * (Y + 2) ^ (2 * δ) / η) ≤ (A + 2 * δ + 1) * Real.log (Y / η) := by
  have hi : 4 ≤ 1 / η := by rw [le_div_iff₀ h_lt_hyp_1032]; linarith
  have h_step_hyp_62140 : Y / η = Y * (1 / η) := by ring
  have h_dvd_hyp_98 : 4 * Y ≤ Y / η := by rw [h_step_hyp_62140]; nlinarith
  have hℓ : 2 ≤ Real.log (Y / η) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos 1]
  have h1 : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by linarith)
  have h2 : Real.log (1 / η) ≤ Real.log (Y / η) :=
    Real.log_le_log (by positivity) (by rw [h_step_hyp_62140]; nlinarith)
  have h3 : Real.log (Y + 1) ≤ Real.log (Y / η) := Real.log_le_log (by linarith) (by linarith)
  have hp1 : (1 : ℝ) ≤ (Y + 2) ^ (2 * δ) := one_le_pow₀ (by linarith)
  have val_fld_5668 : 1 ≤ A * (Y + 2) ^ (2 * δ) / η := by
    rw [le_div_iff₀ h_lt_hyp_1032]
    nlinarith
  refine ⟨hℓ, h1, h2, h3, Real.log_nonneg val_fld_5668, ?_⟩
  have hle : A * (Y + 2) ^ (2 * δ) / η ≤ A * (Y / η) ^ (2 * δ + 1) := by
    rw [pow_succ, div_eq_mul_one_div (A * _), mul_assoc]
    have : (Y + 2) ^ (2 * δ) ≤ (Y / η) ^ (2 * δ) := pow_le_pow_left₀ (by linarith) (by linarith) _
    have : 1 / η ≤ Y / η := by rw [h_step_hyp_62140]; nlinarith
    gcongr
  refine (Real.log_le_log (by linarith) hle).trans ?_
  rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
  have : Real.log A ≤ A - 1 := Real.log_le_sub_one_of_pos (by linarith)
  push_cast
  nlinarith


theorem card_le_lem_214 {D C1 PolynomialRingsNs1866 E ℓ ArtinGaloisNs2232 Λ lL val_fld_2586 log_le_lem_130 MatrixLinearNs332 submoduleDef_248 c2 BinaryPolynomial MatrixLinearNs650 CoreArithmeticNs2718 G : ℝ} (hD : 0 ≤ D) (h_le_hyp_668 : 0 ≤ ArtinGaloisNs2232)
    (h_le_hyp_6862 : 0 ≤ Λ) (h_le_hyp_6234 : Λ ≤ D * ArtinGaloisNs2232 * ℓ) (h_le_hyp_12394 : 2 ≤ ℓ) (h_eq_hyp_2366 : 0 ≤ C1 + 1) (h_le_hyp_7214 : 0 ≤ lL)
    (h_step_hyp_45838 : lL ≤ C1 * ℓ) (norm_le_lem_26 : c2 ≤ BinaryPolynomial) (h_step_hyp_37598 : 0 ≤ c2) (hcz : submoduleDef_248 = MatrixLinearNs332) (h_le_hyp_1566 : MatrixLinearNs332 ≤ PolynomialRingsNs1866)
    (h_diff_hyp : 0 ≤ MatrixLinearNs332) (h_eq_hyp_3408 : MatrixLinearNs650 ≤ CoreArithmeticNs2718) (h_le_hyp_4528 : 0 ≤ MatrixLinearNs650) (hG : G ≤ E * ArtinGaloisNs2232) (h_ne_zero_hyp_1506 : 0 ≤ G)
    (h_le_hyp_11368 : val_fld_2586 / log_le_lem_130 + 2 ≤ 3 * ℓ) (h_mem_hyp_2608 : 0 ≤ val_fld_2586 / log_le_lem_130 + 2) :
    (max (lL / (2 * Real.pi) - 0) 0 + 2) * Λ + c2 * ((lL / Real.pi + 2) * Λ) + submoduleDef_248 * (4 * Λ) +
      MatrixLinearNs332 * (val_fld_2586 / log_le_lem_130 + 2) * MatrixLinearNs650 * G ≤
      ((C1 + 1) * D + BinaryPolynomial * (C1 + 1) * D + 2 * PolynomialRingsNs1866 * D + 2 * PolynomialRingsNs1866 * CoreArithmeticNs2718 * E) * ArtinGaloisNs2232 * ℓ ^ 2 := by
  have hπ := Real.pi_gt_three
  have h_le_hyp_7370 : lL / Real.pi ≤ lL := div_le_self h_le_hyp_7214 (by linarith)
  have h_step_hyp_3316 : lL / (2 * Real.pi) ≤ lL := div_le_self h_le_hyp_7214 (by linarith)
  have h_le_hyp_9694 : 0 ≤ PolynomialRingsNs1866 := h_diff_hyp.trans h_le_hyp_1566
  have h_le_hyp_866 : 0 ≤ D * ArtinGaloisNs2232 := mul_nonneg hD h_le_hyp_668
  have h_step_hyp_9172 : 0 ≤ (C1 + 1) * ℓ := mul_nonneg h_eq_hyp_2366 (by linarith)
  have hm : lL / Real.pi + 2 ≤ (C1 + 1) * ℓ := by nlinarith
  have t1 : (max (lL / (2 * Real.pi) - 0) 0 + 2) * Λ ≤ (C1 + 1) * D * ArtinGaloisNs2232 * ℓ ^ 2 := by
    have hm1 : max (lL / (2 * Real.pi) - 0) 0 + 2 ≤ (C1 + 1) * ℓ := by
      rw [sub_zero, max_eq_left (div_nonneg h_le_hyp_7214 (by positivity))]
      nlinarith
    calc _ ≤ ((C1 + 1) * ℓ) * (D * ArtinGaloisNs2232 * ℓ) := mul_le_mul hm1 h_le_hyp_6234 h_le_hyp_6862 h_step_hyp_9172
      _ = _ := by ring
  have t2 : c2 * ((lL / Real.pi + 2) * Λ) ≤ BinaryPolynomial * (C1 + 1) * D * ArtinGaloisNs2232 * ℓ ^ 2 := by
    have : (lL / Real.pi + 2) * Λ ≤ ((C1 + 1) * ℓ) * (D * ArtinGaloisNs2232 * ℓ) := mul_le_mul hm h_le_hyp_6234 h_le_hyp_6862 h_step_hyp_9172
    calc _ ≤ BinaryPolynomial * (((C1 + 1) * ℓ) * (D * ArtinGaloisNs2232 * ℓ)) :=
          mul_le_mul norm_le_lem_26 this (by positivity) (h_step_hyp_37598.trans norm_le_lem_26)
      _ = _ := by ring
  have matrix_linear_le_lem_2088 : submoduleDef_248 * (4 * Λ) ≤ 2 * PolynomialRingsNs1866 * D * ArtinGaloisNs2232 * ℓ ^ 2 := by
    rw [hcz]
    have h4 : 4 * ℓ ≤ 2 * ℓ ^ 2 := by nlinarith
    have : 4 * Λ ≤ 2 * (D * ArtinGaloisNs2232 * ℓ ^ 2) := by
      have := mul_le_mul_of_nonneg_left h4 h_le_hyp_866
      nlinarith
    calc _ ≤ PolynomialRingsNs1866 * (2 * (D * ArtinGaloisNs2232 * ℓ ^ 2)) := mul_le_mul h_le_hyp_1566 this (by positivity) h_le_hyp_9694
      _ = _ := by ring
  have matrix_linear_lt_lem_352 : MatrixLinearNs332 * (val_fld_2586 / log_le_lem_130 + 2) * MatrixLinearNs650 * G ≤ 2 * PolynomialRingsNs1866 * CoreArithmeticNs2718 * E * ArtinGaloisNs2232 * ℓ ^ 2 := by
    have h_eq_hyp_1388 : 3 * ℓ ≤ 2 * ℓ ^ 2 := by nlinarith
    calc _ ≤ PolynomialRingsNs1866 * (2 * ℓ ^ 2) * CoreArithmeticNs2718 * (E * ArtinGaloisNs2232) := by
          refine mul_le_mul ?_ hG h_ne_zero_hyp_1506 (mul_nonneg (mul_nonneg h_le_hyp_9694 (by positivity)) (h_le_hyp_4528.trans h_eq_hyp_3408))
          refine mul_le_mul ?_ h_eq_hyp_3408 h_le_hyp_4528 (mul_nonneg h_le_hyp_9694 (by positivity))
          exact mul_le_mul h_le_hyp_1566 (h_le_hyp_11368.trans h_eq_hyp_1388) h_mem_hyp_2608 h_le_hyp_9694
      _ = _ := by ring
  have : ((C1 + 1) * D + BinaryPolynomial * (C1 + 1) * D + 2 * PolynomialRingsNs1866 * D + 2 * PolynomialRingsNs1866 * CoreArithmeticNs2718 * E) * ArtinGaloisNs2232 * ℓ ^ 2 =
      (C1 + 1) * D * ArtinGaloisNs2232 * ℓ ^ 2 + BinaryPolynomial * (C1 + 1) * D * ArtinGaloisNs2232 * ℓ ^ 2 + 2 * PolynomialRingsNs1866 * D * ArtinGaloisNs2232 * ℓ ^ 2 +
        2 * PolynomialRingsNs1866 * CoreArithmeticNs2718 * E * ArtinGaloisNs2232 * ℓ ^ 2 := by ring
  linarith

end PolynomialRingsNs360.A.CombinatoricsGraphNs980

namespace PolynomialRingsNs360.A

open Metric PolynomialRingsNs360.A.CombinatoricsGraphNs164 PolynomialRingsNs360.A.CombinatoricsGraphNs980

set_option maxHeartbeats 400000 in
theorem combinatorics_graph_eq_lem_3460 (core_arithmetic_eq_lem_23628 : ArtinGaloisNs1548) (h7 : IsDiffOnDiffExistsPred4) : IsDiffOnDiffCardExistsPred := by
  intro N δ g m p hg
  classical
  obtain ⟨K, IsMatrixLinearEqPred1664, h_step_hyp_23234, hT⟩ := combinatorics_graph_eq_lem_1316 N δ g hg
  obtain ⟨D, hD, h_step_hyp_15028⟩ := CardDiffOnDiffStruct core_arithmetic_eq_lem_23628 h7 N δ g m p hg
  set A : ℝ := max 4 ((IsMatrixLinearEqPred1664 + K) * m * (δ + 1) * 2 ^ δ) with h_step_hyp_60346
  have val_fld_5760 : 4 ≤ A := le_max_left _ _
  set C1 : ℝ := A + 2 * δ + 1 with val_fld_5610
  set PolynomialRingsNs1866 : ℝ := 1 + p * m * (K + 1) * δ with h_exists_hyp_214
  set E : ℝ := (8 / (1 / (2 * (δ : ℝ) + 2)) + 1) ^ 2 with hE
  refine ⟨(C1 + 1) * D + p * (K + 1) ^ 2 * (C1 + 1) * D + 2 * PolynomialRingsNs1866 * D + 2 * PolynomialRingsNs1866 * (K + 1) ^ p * E, ?_⟩
  intro ι _ J _ c w r η Y hι matrix_eq_zero_lem_168 hc coeff_ne_zero_of_val_lem hr0 hr1 h_lt_hyp_1032 h_le_hyp_6070 hY
  set L : ℝ := A * (Y + 2) ^ (2 * δ) / η with h_log_abs_hyp_20
  obtain ⟨h_le_hyp_12394, h_step_hyp_34210, h_le_hyp_12416, h_step_hyp_34862, h_le_hyp_7214, h_step_hyp_45838⟩ := core_arithmetic_le_lem_6378 Y η A δ hY h_lt_hyp_1032 h_le_hyp_6070 val_fld_5760
  set ℓ := Real.log (Y / η) with h_step_hyp_52982
  have hp1 : (1 : ℝ) ≤ (Y + 2) ^ (2 * δ) := one_le_pow₀ (by linarith)
  have h_step_hyp_50598 : η * L = A * (Y + 2) ^ (2 * δ) := by rw [h_log_abs_hyp_20]; field_simp
  have val_fld_1586 : 4 ≤ L := by
    have : 4 * η ≤ A * (Y + 2) ^ (2 * δ) := by nlinarith
    rw [h_log_abs_hyp_20, le_div_iff₀ h_lt_hyp_1032]
    linarith
  have h_le_hyp_4864 : (IsMatrixLinearEqPred1664 + K) * m * (δ + 1) * 2 ^ δ * (Y + 2) ^ (2 * δ) ≤ η * L := by
    rw [h_step_hyp_50598]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hne' : ∀ a, ∃ α, coreArithmeticDef_2576 K g (w a α) ≠ 0 := by
    intro a
    obtain ⟨α, u, hu, coeff_ne_zero_of_val_lem⟩ := coeff_ne_zero_of_val_lem a
    exact ⟨α, (hT (w a α)).2 ⟨u, hu, by rwa [← hc a α u hu]⟩⟩
  have hH := combinatorics_graph_prop_of_card_norm_lem_2 matrix_linear_eq_lem_13370 g c w r η L IsMatrixLinearEqPred1664 Y m hr0 h_lt_hyp_1032.le val_fld_1586 h_step_hyp_23234 (by linarith) matrix_eq_zero_lem_168 h_le_hyp_4864
    (fun a α => (hT (w a α)).1) hne' hc
  have polynomial_rings_eq_lem_496 : ∀ a l, 0 ≤ combinatoricsGraphDef_180 K g w a l := fun a l =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hinj : Function.Injective (ArtinGaloisMemNs K) := fun x y h => Fin.ext (by simpa [ArtinGaloisMemNs] using h)
  have hA2 := fun a => core_arithmetic_eq_lem_8138 (Fin (K + 1)) (combinatoricsGraphDef_180 K g w a) (ArtinGaloisMemNs K) L (polynomial_rings_eq_lem_496 a) hinj (by linarith)
  choose cs hcs using hA2
  have hfin : ∀ (T : Type) [Fintype T] (U : T → Set ℂ) (M : ℝ), (∀ t, CoreArithmeticNs1474 c r η (U t) M) →
      CoreArithmeticNs1474 c r η (⋃ t, U t) (Fintype.card T * M) := by
    intro T _ U M hU
    have := core_arithmetic_eq_lem_19698 ι J c r η (Fintype.card T) (fun j => U ((Fintype.equivFin T).symm j))
      (fun _ => M) (fun j => hU _)
    refine core_arithmetic_prop_lem_3172 c r η this ?_ (by simp)
    intro u hu
    obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hu
    exact Set.mem_iUnion.2 ⟨Fintype.equivFin T t, by simpa using ht⟩
  have h_eq_hyp_6602 := h_step_hyp_15028 ι J c w r η hι matrix_eq_zero_lem_168 hc coeff_ne_zero_of_val_lem hr0 hr1 h_lt_hyp_1032 h_le_hyp_6070
  set Λ := D * r⁻¹ ^ 2 * Real.log (1 / η) with hΛ
  have hπ : 0 < Real.pi := Real.pi_pos
  have h1 := h_eq_hyp_6602 0 (Real.log L / (2 * Real.pi))
  have h2 := hfin (ι × Fin (Fintype.card (Fin (K + 1)) ^ 2))
    (fun x => R ∩ {u | (-cs x.1 x.2 - Real.log L) / (2 * Real.pi) ≤ u.im ∧
      u.im ≤ (-cs x.1 x.2 + Real.log L) / (2 * Real.pi)})
    ((Real.log L / Real.pi + 2) * Λ) (fun x => core_arithmetic_prop_lem_3172 c r η (h_eq_hyp_6602 _ _) le_rfl (by
      apply le_of_eq
      congr 1
      rw [show (-cs x.1 x.2 + Real.log L) / (2 * Real.pi) - (-cs x.1 x.2 - Real.log L) / (2 * Real.pi)
        = Real.log L / Real.pi by field_simp; ring, max_eq_left (div_nonneg h_le_hyp_7214 hπ.le)]))
  have h3 := hfin {z // z ∈ combinatoricsGraphDef_76 K g w}
    (fun z => R ∩ {u | (z : ℂ).im - 1 ≤ u.im ∧ u.im ≤ (z : ℂ).im + 1}) (4 * Λ)
    (fun z => core_arithmetic_prop_lem_3172 c r η (h_eq_hyp_6602 _ _) le_rfl (by
      apply le_of_eq
      rw [show (z : ℂ).im + 1 - ((z : ℂ).im - 1) = 2 by ring]
      norm_num))
  have core_arithmetic_eq_lem_7230 := core_arithmetic_prop_lem_1650 c r η (core_arithmetic_prop_lem_1650 c r η (core_arithmetic_prop_lem_1650 c r η h1 h2) h3) hH
  refine core_arithmetic_prop_lem_3172 c r η core_arithmetic_eq_lem_7230 ?_ ?_
  ·
    rintro u ⟨hR, h_mem_hyp_1758⟩
    have h_le_hyp_7180 : 1 ≤ u.im := hR.2.2
    by_cases hq : L * ‖complexAnalyticDef_42 u‖ ≤ 1
    · by_cases hg' : ∀ a, CoreArithmeticNs3170 (combinatoricsGraphDef_180 K g w a) (ArtinGaloisMemNs K) L (-2 * Real.pi * u.im)
      · by_cases hz : ∀ z ∈ combinatoricsGraphDef_76 K g w, 1 ≤ ‖u - z‖
        · exact Or.inr ⟨hR, h_mem_hyp_1758, hq, hg', hz⟩
        · push Not at hz
          obtain ⟨z, h_eq_hyp_194, matrix_linear_eq_lem_13028⟩ := hz
          refine Or.inl (Or.inr (Set.mem_iUnion.2 ⟨⟨z, h_eq_hyp_194⟩, hR, ?_⟩))
          have := Complex.abs_im_le_norm (u - z)
          rw [Complex.sub_im, abs_le] at this
          constructor <;> simp only <;> linarith
      · push Not at hg'
        obtain ⟨a, ha⟩ := hg'
        obtain ⟨j, hj⟩ := hcs a _ ha
        refine Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨(a, j), hR, ?_⟩)))
        rw [abs_lt] at hj
        constructor
        · rw [div_le_iff₀ (by positivity)]; nlinarith
        · rw [le_div_iff₀ (by positivity)]; nlinarith
    · refine Or.inl (Or.inl (Or.inl ⟨hR, by linarith, ?_⟩))
      push Not at hq
      rw [exp_norm_eq_lem_42] at hq
      have diff_on_diff_exists_lem_8 := Real.log_pos hq
      rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at diff_on_diff_exists_lem_8
      rw [le_div_iff₀ (by positivity)]
      nlinarith
  ·
    have h_le_hyp_668 : 0 ≤ r⁻¹ ^ 2 := by positivity
    have h_le_hyp_6234 : Λ ≤ D * r⁻¹ ^ 2 * ℓ := by
      rw [hΛ]
      exact mul_le_mul_of_nonneg_left h_le_hyp_12416 (by positivity)
    have h_le_hyp_6862 : 0 ≤ Λ := by rw [hΛ]; positivity
    have h_le_hyp_7370 : Real.log L / Real.pi ≤ Real.log L := div_le_self h_le_hyp_7214 (by linarith [Real.pi_gt_three])
    have h_step_hyp_3316 : Real.log L / (2 * Real.pi) ≤ Real.log L :=
      div_le_self h_le_hyp_7214 (by linarith [Real.pi_gt_three])
    have h_le_hyp_1566 : ((combinatoricsGraphDef_76 K g w).card : ℝ) ≤ PolynomialRingsNs1866 := by
      have hn : (combinatoricsGraphDef_76 K g w).card ≤ 1 + p * m * (K + 1) * δ := by
        unfold combinatoricsGraphDef_76
        refine (Finset.card_insert_le _ _).trans ?_
        have hs : (Finset.univ.biUnion fun x : (Σ a, J a × Fin (K + 1)) =>
            (ArtinGaloisNs444 K g w x.1 x.2.1 x.2.2).roots.toFinset).card ≤
            Fintype.card (Σ a, J a × Fin (K + 1)) * δ := by
          refine Finset.card_biUnion_le.trans ?_
          refine (Finset.sum_le_sum fun x _ => (Multiset.toFinset_card_le _).trans
            ((Polynomial.card_roots' _).trans (coeff_nat_deg_le_lem_70 _))).trans ?_
          simp
        have hc : Fintype.card (Σ a, J a × Fin (K + 1)) ≤ p * m * (K + 1) := by
          rw [Fintype.card_sigma]
          simp only [Fintype.card_prod, Fintype.card_fin]
          calc ∑ a, Fintype.card (J a) * (K + 1) ≤ ∑ _a : ι, m * (K + 1) :=
                Finset.sum_le_sum fun a _ => Nat.mul_le_mul_right _ (matrix_eq_zero_lem_168 a)
            _ = Fintype.card ι * (m * (K + 1)) := by simp
            _ ≤ p * (m * (K + 1)) := Nat.mul_le_mul_right _ hι
            _ = p * m * (K + 1) := by ring
        have := Nat.mul_le_mul_right δ hc
        omega
      rw [h_exists_hyp_214]
      exact_mod_cast hn
    have h_diff_hyp : (0 : ℝ) ≤ (combinatoricsGraphDef_76 K g w).card := by positivity
    have h_le_hyp_9694 : 0 ≤ PolynomialRingsNs1866 := h_diff_hyp.trans h_le_hyp_1566
    have norm_le_lem_26 : (Fintype.card (ι × Fin (Fintype.card (Fin (K + 1)) ^ 2)) : ℝ) ≤ p * (K + 1) ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hι) (by positivity)
    have h_eq_hyp_3408 : ((K : ℝ) + 1) ^ Fintype.card ι ≤ ((K : ℝ) + 1) ^ p :=
      pow_le_pow_right₀ (by linarith [(K.cast_nonneg : (0 : ℝ) ≤ K)]) hι
    have h_step_hyp_8888 : (8 / (r * (1 / (2 * (δ : ℝ) + 2))) + 2) ^ 2 ≤ E * r⁻¹ ^ 2 := by
      have hri : 4 ≤ r⁻¹ := by rw [le_inv_comm₀ (by norm_num) hr0]; linarith
      have : 8 / (r * (1 / (2 * (δ : ℝ) + 2))) + 2 ≤ (8 / (1 / (2 * (δ : ℝ) + 2)) + 1) * r⁻¹ := by
        rw [show 8 / (r * (1 / (2 * (δ : ℝ) + 2))) = 8 / (1 / (2 * (δ : ℝ) + 2)) * r⁻¹ by
          field_simp]
        linarith
      rw [hE, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) this 2
    have h_log_eq_hyp_6 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h_le_hyp_11368 : Real.log (Y + 1) / Real.log 2 + 2 ≤ 3 * ℓ := by
      have h_step_hyp_13280 : ℓ ≤ 2 * ℓ * Real.log 2 := by
        have := mul_le_mul_of_nonneg_left h_log_eq_hyp_6 (show 0 ≤ 2 * ℓ by linarith)
        linarith
      have : Real.log (Y + 1) / Real.log 2 ≤ 2 * ℓ := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      linarith
    have h_eq_hyp_2366 : 0 ≤ C1 + 1 := by rw [val_fld_5610]; linarith [val_fld_5760, (δ.cast_nonneg : (0 : ℝ) ≤ δ)]
    exact card_le_lem_214 hD h_le_hyp_668 h_le_hyp_6862 h_le_hyp_6234 h_le_hyp_12394 h_eq_hyp_2366 h_le_hyp_7214 h_step_hyp_45838 norm_le_lem_26 (by positivity) (by rw [Fintype.card_coe]) h_le_hyp_1566
      h_diff_hyp h_eq_hyp_3408 (by positivity) h_step_hyp_8888 (by positivity) h_le_hyp_11368
      (by have := Real.log_nonneg (show (1 : ℝ) ≤ Y + 1 by linarith); positivity)

end PolynomialRingsNs360.A
