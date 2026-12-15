import Proofs.WittSubspace.CoreArithmeticNs524WittSubspaceLe

noncomputable section
namespace Arithmetic2.AbelianHeightsStateNs.CoreArithmeticNs524
open Finset NumberField Height Module WittSubspaceNs424 V V.PolynomialRingsNs106 V.PolynomialRingsNs106.WittSubspaceNs452

theorem log_card_eq_lem_38 : IsWittSubspaceEqPred316 := by
  intro h_step_hyp_25122 h_finite_hyp_10 S Λ lead hl
  refine ⟨Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3), ?_⟩
  intro F _ _ x v hΛ h hN
  classical
  set c0 : ℝ := Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) with hc0
  have hinf := fun w : InfinitePlace F => h_step_hyp_25122 S Λ lead hl F x v h hN hΛ w
  have hfin := fun w : FinitePlace F => h_finite_hyp_10 S Λ lead hl F x v h hN hΛ w
  choose a ha hab using hinf
  choose b hb hbu h_ne_zero_hyp_1932 using hfin
  refine ⟨a, b, ha, hb, ?_⟩
  set m : {p : (S.σ → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) // S.β ∘ p.1 = S.β ∘ .inl ∧ S.β ∘ p.2 = S.β ∘ .inl} → F :=
    fun p => abelianHeightsDef_496 Λ x v p.1.1 p.1.2 with hm
  have h_le_hyp_5840 : logHeightSubmoduleDetDef S Λ x v = logHeight m := rfl
  obtain ⟨T1, val_fld_5822⟩ := fin_place_ne_zero_lem_2 x
  obtain ⟨MatrixLinearNs352, val_fld_6406⟩ := fin_place_ne_zero_lem_2 m
  obtain ⟨PolynomialRingsNs1402, val_fld_5644⟩ := fin_place_ne_zero_lem_2 (fun k : S.Frame => S.wittSubspaceDef_178 lead x v k)
  set T := T1 ∪ MatrixLinearNs352 ∪ PolynomialRingsNs1402 with hT
  have h_le_hyp_14072 : ∀ w ∉ T, w ∉ T1 := fun w hw h1 => hw (by simp [hT, h1])
  have h_step_hyp_55402 : ∀ w ∉ T, w ∉ MatrixLinearNs352 := fun w hw h2 => hw (by simp [hT, h2])
  have h_step_hyp_38248 : ∀ w ∉ T, w ∉ PolynomialRingsNs1402 := fun w hw h3 => hw (by simp [hT, h3])
  have coreArithmeticDef_2274 : m ⟨(Sum.inl, Sum.inl), rfl, rfl⟩ = 1 := by
    have core_arithmetic_eq_lem_15176 := h.2.2.1
    have diff_det_eq_of_matrix_lem_6 : (Matrix.of fun s t => v s (Sum.inl t)).det = 1 := by
      convert Matrix.det_one (n := S.σ) (R := F)
      ext s t
      simp [core_arithmetic_eq_lem_15176, Matrix.one_apply]
    show abelianHeightsDef_496 Λ x v Sum.inl Sum.inl = 1
    rw [abelianHeightsDef_496, diff_det_eq_of_matrix_lem_6, one_mul]
    refine Finset.prod_eq_one fun t _ => ?_
    split_ifs with ht
    · exact div_self (hΛ _ ht)
    · rfl
  have hnone : ∀ w ∉ T, ¬ ∃ l ∈ Λ, ∃ l', S.β l' = S.β l ∧ w (x l) < w (x l') := by
    rintro w hw ⟨l, h_step_hyp_22598, l', -, hlt⟩
    rw [val_fld_5822 w (h_le_hyp_14072 w hw) l (hΛ l h_step_hyp_22598)] at hlt
    by_cases h0 : x l' = 0
    · rw [h0, map_zero] at hlt
      exact absurd hlt (not_lt.2 zero_le_one)
    · rw [val_fld_5822 w (h_le_hyp_14072 w hw) l' h0] at hlt
      exact lt_irrefl _ hlt
  set P : InfinitePlace F → ℝ := fun w => Real.log (⨆ J, w (m J)) with hP
  set P' : FinitePlace F → ℝ := fun w => Real.log (⨆ J, w (m J)) with hP'
  set M : S.σ → InfinitePlace F → ℝ := fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) with hM
  set M' : S.σ → FinitePlace F → ℝ := fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l))
    with hM'
  set IsAbsExistsPred380 : InfinitePlace F → ℝ := fun w => Real.log (w (S.wittSubspaceDef_178 lead x v (a w))) with h_lt_hyp_794
  set h_fin_place_finite_hyp : FinitePlace F → ℝ := fun w => Real.log (w (S.wittSubspaceDef_178 lead x v (b w))) with h_lt_hyp_1398
  set ind : FinitePlace F → ℝ := fun w => @ite _ (∃ t, w (S.wittSubspaceDef_840 lead x (b w) t) ≠ 1) (Classical.propDecidable _)
    (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 with hind
  set card_le_of_mvpoly_poly_lem_20 : FinitePlace F → ℝ := fun w => @ite _ (∃ l ∈ Λ, ∃ l', S.β l' = S.β l ∧ w (x l) < w (x l'))
    (Classical.propDecidable _) (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 with h_step_hyp_51620
  have hH : logHeight m = ∑ w : InfinitePlace F, (w.mult : ℝ) * P w + ∑ w ∈ T, P' w :=
    inf_place_sum_mem_of_fin_place_log_height_lem m ⟨(Sum.inl, Sum.inl), rfl, rfl⟩ coreArithmeticDef_2274 T fun w hw i hi => val_fld_6406 w (h_step_hyp_55402 w hw) i hi
  have hB : ∀ s, logHeightDef S.β x (S.β (.inl s)) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ w ∈ T, M' s w := fun s =>
    inf_place_sum_mem_of_fin_place_log_height_lem (fun l : {l // S.β l = S.β (.inl s)} => x l) ⟨.inl (lead (S.β (.inl s))), hl s⟩ (hN.2 s) T
      fun w hw l hl' => val_fld_5822 w (h_le_hyp_14072 w hw) l hl'
  have hF : infPlaceFinPlaceDef_4 (S.wittSubspaceDef_178 lead x v) (S.wittSubspaceDef_840 lead x) a b =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * IsAbsExistsPred380 w + ∑ w ∈ T, (h_fin_place_finite_hyp w - ind w) := by
    rw [infPlaceFinPlaceDef_4]
    congr 1
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra h_mem_hyp_3222
    apply hw
    have hu : ¬ ∃ t, w (S.wittSubspaceDef_840 lead x (b w) t) ≠ 1 := fun hu => hnone w h_mem_hyp_3222 (hbu w hu)
    simp only [hu, ↓reduceIte, sub_zero]
    rw [val_fld_5644 w (h_step_hyp_38248 w h_mem_hyp_3222) (b w) (hb w).1, Real.log_one]
  have hC : IsMvpolyPolyFinPlaceExistsPred2 S.β Λ x = ∑ w ∈ T, card_le_of_mvpoly_poly_lem_20 w := by
    rw [IsMvpolyPolyFinPlaceExistsPred2]
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra h_mem_hyp_3222
    apply hw
    simp only [hnone w h_mem_hyp_3222, ↓reduceIte]
  have hvb : ∀ w : InfinitePlace F, P w ≤ IsAbsExistsPred380 w + ∑ s, M s w + c0 := by
    intro w
    have h_lt_hyp_600 : 0 < w (S.wittSubspaceDef_178 lead x v (a w)) := w.1.pos (ha w).1
    have h_lt_hyp_2154 : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)}) (by rw [hN.2 s, map_one]))
    have h_lt_hyp_200 : 0 < ⨆ J, w (m J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨(Sum.inl, Sum.inl), rfl, rfl⟩ (by rw [coreArithmeticDef_2274, map_one]))
    have hK : 0 < ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ := by positivity
    have mvpoly_poly_tot_deg_le_lem_206 : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := Finset.prod_pos fun s _ => h_lt_hyp_2154 s
    have hle : (⨆ J, w (m J)) ≤ (((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ) *
        ((∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.wittSubspaceDef_178 lead x v (a w))) :=
      Real.iSup_le (fun J => hab w J.1.1 J.1.2 J.2.1 J.2.2) (by positivity)
    have diff_on_diff_exists_lem_8 := Real.log_le_log h_lt_hyp_200 hle
    rw [Real.log_mul hK.ne' (mul_pos mvpoly_poly_tot_deg_le_lem_206 h_lt_hyp_600).ne', Real.log_mul mvpoly_poly_tot_deg_le_lem_206.ne' h_lt_hyp_600.ne',
      Real.log_prod (fun s _ => (h_lt_hyp_2154 s).ne'), ← mul_pow, Real.log_pow] at diff_on_diff_exists_lem_8
    simp only [hP, h_lt_hyp_794, hM, hc0]
    linarith
  have hwb : ∀ w : FinitePlace F, P' w ≤ h_fin_place_finite_hyp w + ∑ s, M' s w := by
    intro w
    have h_lt_hyp_600 : 0 < w (S.wittSubspaceDef_178 lead x v (b w)) := w.1.pos (hb w).1
    have h_lt_hyp_2154 : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)}) (by rw [hN.2 s, map_one]))
    have h_lt_hyp_200 : 0 < ⨆ J, w (m J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨(Sum.inl, Sum.inl), rfl, rfl⟩ (by rw [coreArithmeticDef_2274, map_one]))
    have mvpoly_poly_tot_deg_le_lem_206 : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := Finset.prod_pos fun s _ => h_lt_hyp_2154 s
    have hle : (⨆ J, w (m J)) ≤
        (∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.wittSubspaceDef_178 lead x v (b w)) :=
      Real.iSup_le (fun J => h_ne_zero_hyp_1932 w J.1.1 J.1.2 J.2.1 J.2.2) (by positivity)
    have diff_on_diff_exists_lem_8 := Real.log_le_log h_lt_hyp_200 hle
    rw [Real.log_mul mvpoly_poly_tot_deg_le_lem_206.ne' h_lt_hyp_600.ne', Real.log_prod (fun s _ => (h_lt_hyp_2154 s).ne')] at diff_on_diff_exists_lem_8
    simp only [hP', h_lt_hyp_1398, hM']
    linarith
  have hic : ∀ w, ind w ≤ card_le_of_mvpoly_poly_lem_20 w := by
    intro w
    simp only [hind, h_step_hyp_51620]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (hbu w h1) h2
    · exact Real.log_natCast_nonneg _
    · exact le_rfl
  have h_step_hyp_6248 : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have e1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * IsAbsExistsPred380 w +
      ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + c0 * finrank ℚ F := by
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤
          ∑ w : InfinitePlace F, ((w.mult : ℝ) * IsAbsExistsPred380 w + ∑ s, (w.mult : ℝ) * M s w + (w.mult : ℝ) * c0) :=
        Finset.sum_le_sum fun w _ => by
          rw [← Finset.mul_sum, ← mul_add, ← mul_add]
          exact mul_le_mul_of_nonneg_left (hvb w) (Nat.cast_nonneg _)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_mul, h_step_hyp_6248,
          mul_comm (finrank ℚ F : ℝ)]
  have e2 : ∑ w ∈ T, P' w ≤ ∑ w ∈ T, (h_fin_place_finite_hyp w - ind w) + ∑ s, ∑ w ∈ T, M' s w + ∑ w ∈ T, card_le_of_mvpoly_poly_lem_20 w := by
    calc ∑ w ∈ T, P' w ≤ ∑ w ∈ T, ((h_fin_place_finite_hyp w - ind w) + ∑ s, M' s w + card_le_of_mvpoly_poly_lem_20 w) :=
        Finset.sum_le_sum fun w _ => by linarith [hwb w, hic w]
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
  have matrix_linear_eq_lem_9940 : ∑ s, logHeightDef S.β x (S.β (.inl s)) =
      ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ s, ∑ w ∈ T, M' s w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => hB s
  rw [h_le_hyp_5840, hH, hF, matrix_linear_eq_lem_9940, hC]
  linarith

end Arithmetic2.AbelianHeightsStateNs.CoreArithmeticNs524
