module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois76
public import Proofs.ArtinGalois.ArtinGaloisNs1742ExpAbsLe
public import Proofs.ArtinGalois.ArtinGaloisNs3026SumLe1180
public import Proofs.ArtinGalois.ArtinGaloisNs1292WittSubspaceNe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_1372 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ δ : ℝ,
    (∀ F : E.ArtinGaloisNs662, E.ArtinGaloisNs1166 F.m F.r δ (E.convex_measure_ne_zero_lem_166 F.v) →
      F.γ - E.g.β * (E.Z ^ (k + 1))⁻¹ ≤ E.S.b F.IsCoreArithmeticPropPred2 (E.S.nu_2 (E.prodDef_2 F.σ F.r F.X.IsAbsLePred26))) →
    ∀ (m m' r q : ℕ) [NeZero q] (σ α : ℕ → ℝ) (τ : L ≃ₐ[ℚ] L) (i : ℕ) (v : ConvexMeasureNs1294 L) (X : towerBound → convexMeasureDef_696 E.w.D q),
      1 ≤ m → m ≤ m' → r ≤ m' → (m' : ℝ) ≤ E.Z → m' ≤ E.sc.n → i < E.CoreArithmeticNs2718 →
      Antitone σ → (∀ j, σ j ≤ E.g.β * E.Z) → (∀ j, r ≤ j → σ j = 0) →
      (∀ j, r ≤ j → α j = 0) → (∀ j, α j ≤ σ j) →
      (∀ j, α j - α (j + 1) = 0 ∨ (E.g.β / E.sc.T ≤ α j - α (j + 1) ∧ α j - α (j + 1) ≤ E.expDef_24 i)) →
      E.ArtinGaloisNs1154 m (E.convex_measure_ne_zero_lem_166 v) q → E.ArtinGaloisNs1166 m r δ (E.convex_measure_ne_zero_lem_166 v) → E.SchemesCurvesNs40 m r q →
      (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → MatrixLinearNs1134 X →
      E.artinGaloisDef_610 * ∑ j ∈ Finset.range r, α j * (v τ i j : ℝ) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.matrix_linear_exists_lem_470 (E.convex_measure_ne_zero_lem_166 v) q X) (E.S.nu_2 (E.prodDef_2 σ r X)) := by
  intro k
  obtain ⟨cS, hS⟩ := ArtinGaloisNs1742.artin_galois_le_of_exp_lem_10 (L := L)
  obtain ⟨matrixDef_390, hM⟩ := ArtinGaloisNs3026.abs_eq_zero_lem_388 (L := L) k
  refine ⟨max (max cS matrixDef_390) 1, fun E hE δ hF m m' r q _ σ α τ i v X hm1 hmm' h_lt_hyp_1362 h_le_hyp_5156 h_step_hyp_34828 hi h_step_hyp_40506 h_step_hyp_2640 h_step_hyp_25610 h_step_hyp_20712 h_step_hyp_12204
    h_step_hyp_48000 h_step_hyp_23190 h_abs_mem_hyp_16 h_step_hyp_59220 h_le_hyp_1200 hX => ?_⟩
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos val_fld_588
  have h_eq_hyp_6304 := E.exp_eventually_lem_18.1.2
  have h_le_hyp_2972 : (1 : ℝ) ≤ E.g.β := le_trans (one_le_pow₀ val_fld_5822) h_eq_hyp_6304.2.2.1
  have h_ne_zero_hyp_1696 : (0 : ℝ) ≤ E.g.β := le_trans zero_le_one h_le_hyp_2972
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  ·
    have h0 : E.prodDef_2 σ 0 X = 0 := by simp [SchemesCurvesNs564.prodDef_2]
    rw [h0, Finset.sum_range_zero, mul_zero, zero_sub]
    simp only [ConvexMeasureIncNs.nu_2, ConvexMeasureIncNs.b, Place.convex_measure_mem_lem_26, Place.convex_measure_eq_zero_lem_268]
    have : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg h_ne_zero_hyp_1696 (inv_nonneg.mpr (pow_nonneg h_diff_hyp.le k))
    linarith
  obtain ⟨S, hP, h_mem_hyp_920, hr, h_mem_hyp_2082, h_step_hyp_31284, h_ne_zero_hyp_1368, h_eq_hyp_5608, h_coeff_ne_zero_hyp_6, hAU, h_le_hyp_4488, h_subset_hyp_100, hUle, h_eq_hyp_2054, h_step_hyp_7120, htop, h_le_hyp_9124⟩ :=
    hS E (hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))) m m' r q hm1 hmm' hr1 h_lt_hyp_1362 h_le_hyp_5156 h_step_hyp_34828
      h_step_hyp_23190.2.2.2.2 h_step_hyp_59220 h_le_hyp_1200
  obtain ⟨Lt, h_le_hyp_12380⟩ := ArtinGaloisNs1292.witt_subspace_ne_zero_of_prime_spectrum_ideal_lem S h_mem_hyp_2082 X hX
  let F : E.ArtinGaloisNs662 :=
    { m := m, m' := m', r := r, σ := σ, α := α, τ := τ, i := i, v := v, S := S, X := Lt, prop_fld_1336 := hm1,
      combinatorics_graph_le_lem_680 := hmm', r_le := h_lt_hyp_1362, prop_fld_1690 := h_le_hyp_5156, prop_fld_2122 := h_step_hyp_34828, finrank_lt_of_prime_lem_2 := hi, val_fld_1466 := h_step_hyp_40506, prop_fld_866 := h_step_hyp_2640,
      prop_fld_2094 := h_step_hyp_25610, prop_fld_196 := h_step_hyp_20712, witt_subspace_le_lem_304 := h_step_hyp_12204, prop_fld_1046 := h_step_hyp_48000, matrix_linear_eq_lem_6592 := hP, prop_fld_404 := h_mem_hyp_920, r_eq := hr,
      artin_galois_le_lem_3760 := ⟨h_step_hyp_23190.1, h_step_hyp_23190.2.1, h_step_hyp_23190.2.2.1, h_step_hyp_23190.2.2.2.1, h_ne_zero_hyp_1368⟩,
      val_fld_4708 := ⟨h_step_hyp_23190.1, h_step_hyp_23190.2.1, h_step_hyp_23190.2.2.1, h_step_hyp_23190.2.2.2.1, h_eq_hyp_5608⟩,
      adm := h_coeff_ne_zero_hyp_6, val_fld_1712 := hAU, side := h_le_hyp_4488, val_fld_2532 := h_subset_hyp_100, core_arithmetic_le_lem_1444 := hUle, combinatorics_graph_le_lem_2790 := h_eq_hyp_2054, prop_fld_2048 := h_step_hyp_7120,
      top_le := htop, exp_le_fld_12 := h_le_hyp_9124 }
  have h_step_hyp_39358 := hF F h_abs_mem_hyp_16
  have h_le_hyp_14208 : MatrixLinearNs1134 Lt.IsAbsLePred26 := (convex_measure_iff_lem_102.mp Lt.deriv_norm_eventually_lem).1
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := by
      exact_mod_cast (Nat.lt_two_pow_self (n := Fintype.card E.w.D)).le
    have hP2 : (2 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by
      have h5 := E.core_arithmetic_le_lem_6742
      exact_mod_cast (by omega : 2 ≤ (E.p.1.P : ℕ))
    calc (Fintype.card E.w.D : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := h2
      _ ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := pow_le_pow_left₀ (by norm_num) hP2 _
      _ ≤ E.Z := E.pow_le
  have hcR : 1 ≤ E.matrixDef_284 := le_trans (le_max_right _ _) hE.1
  have hZT : E.Z ≤ E.sc.T := by
    have h := hE.2.1
    exact le_trans (le_self_pow₀ val_fld_588 (by omega)) h
  have h_le_hyp_5510 : E.sc.T ≤ E.sc.lo := by
    have h1 : E.sc.T ≤ E.g.β * E.sc.T := le_mul_of_one_le_left (by linarith) h_le_hyp_2972
    have h2 : E.g.β * E.sc.T ≤ (E.g.β * E.sc.T) ^ E.matrixDef_284 := le_self_pow₀ (by nlinarith) (by omega)
    exact h1.trans (h2.trans h_eq_hyp_6304.2.2.2.1)
  have h_le_hyp_814 : ((E.Υ : ℕ) : ℝ) = ((E.P : ℕ) : ℝ) ^ E.υ := by simp [SchemesCurvesNs564.Υ]
  have h_le_hyp_3136 : (1 : ℝ) ≤ E.sc.lo := val_fld_5822.trans h_le_hyp_5510
  have h_card_le_hyp_134 : (Fintype.card E.w.D : ℝ) ≤ (E.Υ : ℝ) := by
    rw [h_le_hyp_814]
    calc (Fintype.card E.w.D : ℝ) ≤ E.sc.lo := hD.trans (hZT.trans h_le_hyp_5510)
      _ ≤ E.sc.lo ^ 2 := by nlinarith
      _ ≤ _ := E.prop_fld_1228
  have h_le_hyp_11730 : (1 : ℝ) ≤ (E.Υ : ℝ) := by rw [h_le_hyp_814]; exact h_le_hyp_3136.trans ((by nlinarith : E.sc.lo ≤ E.sc.lo ^ 2).trans E.prop_fld_1228)
  have hpr : card_abs_prod_le_lem (fun o => E.w.artinGaloisDef_1058 1 X o ≠ E.w.artinGaloisDef_1058 1 Lt.IsAbsLePred26 o) ≤ (E.Υ : ℝ)⁻¹ := by
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have h_le_hyp_7518 : (q : ℝ) ≤ S.Ω := by exact_mod_cast h_mem_hyp_2082
    have h_ne_zero_hyp_572 : (0 : ℝ) < S.Ω := lt_of_lt_of_le polynomial_rings_eq_lem_1442 h_le_hyp_7518
    have h_step_hyp_57970 : ((E.P : ℝ) ^ r) * (E.Υ : ℝ) ^ 2 ≤ q := by exact_mod_cast h_step_hyp_59220.2.1
    calc card_abs_prod_le_lem (fun o => E.w.artinGaloisDef_1058 1 X o ≠ E.w.artinGaloisDef_1058 1 Lt.IsAbsLePred26 o)
        ≤ card_abs_prod_le_lem (fun o => ∃ j, (Lt.IsAbsLePred26 o j).val ≠ (X o j).val) := by
          refine ConvexMeasureNs72.convex_measure_iff_lem_124 fun o ho => ?_
          by_contra hc
          push_neg at hc
          apply ho
          simp only [AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.artinGaloisDef_1058, AnalyticZeroFree.Field.core_arithmetic_iff_lem_206]
          exact Finset.sum_congr rfl fun j _ => by rw [hc j]
      _ ≤ Fintype.card E.w.D * ((S.Ω : ℝ) - q) / S.Ω := h_le_hyp_12380
      _ ≤ Fintype.card E.w.D * ((E.P : ℝ) ^ r) / S.Ω := by
          gcongr
      _ ≤ (E.Υ : ℝ) * ((E.P : ℝ) ^ r) / ((E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2) := by
          have h_prod_le_hyp_18 : (0 : ℝ) < (E.P : ℝ) ^ r := by
            have : (0 : ℝ) < (E.P : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
            positivity
          rw [div_le_div_iff₀ h_ne_zero_hyp_572 (by positivity)]
          have := mul_le_mul h_card_le_hyp_134 (h_step_hyp_57970.trans h_le_hyp_7518) (by positivity) (by linarith)
          nlinarith [this]
      _ = (E.Υ : ℝ)⁻¹ := by
          have h_prod_le_hyp_18 : (E.P : ℝ) ^ r ≠ 0 := pow_ne_zero _ (by exact_mod_cast (NeZero.ne _))
          have h_lt_hyp_598 : (E.Υ : ℝ) ≠ 0 := by linarith
          field_simp
  have matrix_linear_mem_of_ideal_lem_42 := hM E (hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))) m r q S.Ω (E.convex_measure_ne_zero_lem_166 v) σ X Lt.IsAbsLePred26
    h_step_hyp_23190 F.val_fld_4708 hX h_le_hyp_14208 (le_trans (by exact_mod_cast h_lt_hyp_1362) h_le_hyp_5156) h_step_hyp_40506 h_step_hyp_2640 h_step_hyp_25610 hpr
  have h_lt_hyp_1880 : 2 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv, ← mul_assoc, mul_comm 2, mul_assoc]
    have hk : 0 ≤ (E.Z ^ k)⁻¹ := inv_nonneg.mpr (pow_nonneg h_diff_hyp.le k)
    have h2 : 2 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h_diff_hyp]
      linarith [E.prop_fld_1142]
    nlinarith
  have hab := (abs_le.mp matrix_linear_mem_of_ideal_lem_42).1
  have h_le_hyp_1136 : E.g.β * (2 * (E.Z ^ (k + 1))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left h_lt_hyp_1880 h_ne_zero_hyp_1696
  change E.artinGaloisDef_610 * ∑ j ∈ Finset.range r, α j * (v τ i j : ℝ) - E.g.β * (E.Z ^ (k + 1))⁻¹ ≤
    E.S.b (E.ℛ.matrix_linear_exists_lem_470 (E.convex_measure_ne_zero_lem_166 v) S.Ω Lt.IsAbsLePred26) (E.S.nu_2 (E.prodDef_2 σ r Lt.IsAbsLePred26)) at h_step_hyp_39358
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564

end
