module
public import Proofs.WittSubspace.WittSubspaceNs66MvpolyPolyLog
public import Proofs.WittSubspace.WittSubspaceNs452FinPlaceNe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs66
open Finset NumberField Height Module Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310 Arithmetic2.V.PolynomialRingsNs106 WittSubspaceNs424 System
  WittSubspaceNs452 WittSubspaceNs582

private theorem inf_place_fin_place_log_height_exists_lem (S : System) (lead : S.B → S.σ) (hl : S.IsWittSubspaceEqPred1426 lead)
    (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F)
    (h : S.MatrixLinearNs104 x v) (hN : S.IsWittSubspaceNeZeroPred14 lead x) :
    ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.wittSubspaceDef_178 lead x v (a w) ≠ 0) ∧ (∀ w, S.wittSubspaceDef_178 lead x v (b w) ≠ 0) ∧
      logHeight (S.wittSubspaceDef_430 v) ≤ infPlaceFinPlaceDef_4 (S.wittSubspaceDef_178 lead x v) (S.wittSubspaceDef_840 lead x) a b +
        ∑ s, logHeightDef S.β x (S.β (.inl s)) +
        Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) * finrank ℚ F := by
  classical
  set c0 : ℝ := Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) with hc0
  choose a ha hab using fun w : InfinitePlace F => card_prod_ne_zero_of_inf_place_lem S h hl hN w
  choose b hb hbu h_ne_zero_hyp_1932 using fun w : FinitePlace F => prod_ne_zero_of_fin_place_lem S h hl hN w
  refine ⟨a, b, fun w => (ha w).1, fun w => (hb w).1, ?_⟩
  obtain ⟨T1, val_fld_5822⟩ := fin_place_ne_zero_lem_2 x
  obtain ⟨MatrixLinearNs352, val_fld_6406⟩ := fin_place_ne_zero_lem_2 (S.wittSubspaceDef_430 v)
  obtain ⟨PolynomialRingsNs1402, val_fld_5644⟩ := fin_place_ne_zero_lem_2 (fun k : S.Frame => S.wittSubspaceDef_178 lead x v k)
  set T := T1 ∪ MatrixLinearNs352 ∪ PolynomialRingsNs1402 with hT
  have h_le_hyp_14072 : ∀ w ∉ T, w ∉ T1 := fun w hw h1 => hw (by simp [hT, h1])
  have h_step_hyp_55402 : ∀ w ∉ T, w ∉ MatrixLinearNs352 := fun w hw h2 => hw (by simp [hT, h2])
  have h_step_hyp_38248 : ∀ w ∉ T, w ∉ PolynomialRingsNs1402 := fun w hw h3 => hw (by simp [hT, h3])
  have coreArithmeticDef_2274 : S.wittSubspaceDef_430 v ⟨Sum.inl, rfl⟩ = 1 := by
    change (Matrix.of fun s t => v s (Sum.inl t)).det = 1
    convert Matrix.det_one (n := S.σ) (R := F)
    ext s t
    simp [h.2.2.1, Matrix.one_apply]
  set P : InfinitePlace F → ℝ := fun w => Real.log (⨆ J, w (S.wittSubspaceDef_430 v J)) with hP
  set P' : FinitePlace F → ℝ := fun w => Real.log (⨆ J, w (S.wittSubspaceDef_430 v J)) with hP'
  set M : S.σ → InfinitePlace F → ℝ :=
    fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) with hM
  set M' : S.σ → FinitePlace F → ℝ :=
    fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) with hM'
  set IsAbsExistsPred380 : InfinitePlace F → ℝ := fun w => Real.log (w (S.wittSubspaceDef_178 lead x v (a w))) with h_lt_hyp_794
  set h_fin_place_finite_hyp : FinitePlace F → ℝ := fun w => Real.log (w (S.wittSubspaceDef_178 lead x v (b w))) with h_lt_hyp_1398
  have hH : logHeight (S.wittSubspaceDef_430 v) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * P w + ∑ w ∈ T, P' w :=
    inf_place_sum_mem_of_fin_place_log_height_lem (S.wittSubspaceDef_430 v) ⟨Sum.inl, rfl⟩ coreArithmeticDef_2274 T fun w hw i hi => val_fld_6406 w (h_step_hyp_55402 w hw) i hi
  have hB : ∀ s, logHeightDef S.β x (S.β (.inl s)) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ w ∈ T, M' s w := fun s =>
    inf_place_sum_mem_of_fin_place_log_height_lem (fun l : {l // S.β l = S.β (.inl s)} => x l)
      ⟨.inl (lead (S.β (.inl s))), hl s⟩ (hN.2 s) T fun w hw l hl' => val_fld_5822 w (h_le_hyp_14072 w hw) l hl'
  have hF : infPlaceFinPlaceDef_4 (S.wittSubspaceDef_178 lead x v) (S.wittSubspaceDef_840 lead x) a b =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * IsAbsExistsPred380 w + ∑ w ∈ T, h_fin_place_finite_hyp w := by
    rw [infPlaceFinPlaceDef_4]
    congr 1
    refine (finsum_congr (g := h_fin_place_finite_hyp) fun w => ?_).trans ?_
    · have hn : ¬ ∃ i, w (S.wittSubspaceDef_840 lead x (b w) i) ≠ 1 := fun ⟨i, hi⟩ => hi (hbu w i)
      simp only [hn, ↓reduceIte, sub_zero, h_lt_hyp_1398]
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra h_mem_hyp_3222
    apply hw
    dsimp only
    rw [val_fld_5644 w (h_step_hyp_38248 w h_mem_hyp_3222) (b w) (hb w).1, Real.log_one]
  have hvb : ∀ w : InfinitePlace F, P w ≤ IsAbsExistsPred380 w + ∑ s, M s w + c0 := by
    intro w
    have h_lt_hyp_600 : 0 < w (S.wittSubspaceDef_178 lead x v (a w)) := w.1.pos (ha w).1
    have h_eq_hyp_8578 : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)})
        (by rw [hN.2 s, map_one]))
    have h_eq_hyp_998 : 0 < ⨆ J, w (S.wittSubspaceDef_430 v J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [coreArithmeticDef_2274, map_one]))
    have hK : 0 < ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ := by
      positivity
    have mvpoly_poly_tot_deg_le_lem_206 : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) :=
      Finset.prod_pos fun s _ => h_eq_hyp_8578 s
    have hle : (⨆ J, w (S.wittSubspaceDef_430 v J)) ≤
        (((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ) *
        ((∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.wittSubspaceDef_178 lead x v (a w))) :=
      Real.iSup_le (hab w) (by positivity)
    have diff_on_diff_exists_lem_8 := Real.log_le_log h_eq_hyp_998 hle
    rw [Real.log_mul hK.ne' (mul_pos mvpoly_poly_tot_deg_le_lem_206 h_lt_hyp_600).ne', Real.log_mul mvpoly_poly_tot_deg_le_lem_206.ne' h_lt_hyp_600.ne',
      Real.log_prod (fun s _ => (h_eq_hyp_8578 s).ne'), ← mul_pow, Real.log_pow] at diff_on_diff_exists_lem_8
    simp only [hP, h_lt_hyp_794, hM, hc0]
    linarith
  have hwb : ∀ w : FinitePlace F, P' w ≤ h_fin_place_finite_hyp w + ∑ s, M' s w := by
    intro w
    have h_lt_hyp_600 : 0 < w (S.wittSubspaceDef_178 lead x v (b w)) := w.1.pos (hb w).1
    have h_eq_hyp_8578 : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)})
        (by rw [hN.2 s, map_one]))
    have h_eq_hyp_998 : 0 < ⨆ J, w (S.wittSubspaceDef_430 v J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [coreArithmeticDef_2274, map_one]))
    have mvpoly_poly_tot_deg_le_lem_206 : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) :=
      Finset.prod_pos fun s _ => h_eq_hyp_8578 s
    have hle : (⨆ J, w (S.wittSubspaceDef_430 v J)) ≤
        (∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.wittSubspaceDef_178 lead x v (b w)) :=
      Real.iSup_le (h_ne_zero_hyp_1932 w) (by positivity)
    have diff_on_diff_exists_lem_8 := Real.log_le_log h_eq_hyp_998 hle
    rw [Real.log_mul mvpoly_poly_tot_deg_le_lem_206.ne' h_lt_hyp_600.ne', Real.log_prod (fun s _ => (h_eq_hyp_8578 s).ne')] at diff_on_diff_exists_lem_8
    simp only [hP', h_lt_hyp_1398, hM']
    linarith
  have h_step_hyp_6248 : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have e1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * IsAbsExistsPred380 w +
        ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + c0 * finrank ℚ F := by
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤
          ∑ w : InfinitePlace F,
            ((w.mult : ℝ) * IsAbsExistsPred380 w + ∑ s, (w.mult : ℝ) * M s w + (w.mult : ℝ) * c0) :=
        Finset.sum_le_sum fun w _ => by
          rw [← Finset.mul_sum, ← mul_add, ← mul_add]
          exact mul_le_mul_of_nonneg_left (hvb w) (Nat.cast_nonneg _)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_mul,
          h_step_hyp_6248, mul_comm (finrank ℚ F : ℝ)]
  have e2 : ∑ w ∈ T, P' w ≤ ∑ w ∈ T, h_fin_place_finite_hyp w + ∑ s, ∑ w ∈ T, M' s w := by
    calc ∑ w ∈ T, P' w ≤ ∑ w ∈ T, (h_fin_place_finite_hyp w + ∑ s, M' s w) := Finset.sum_le_sum fun w _ => hwb w
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm]
  have matrix_linear_eq_lem_9940 : ∑ s, logHeightDef S.β x (S.β (.inl s)) =
      ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ s, ∑ w ∈ T, M' s w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => hB s
  rw [hH, hF, matrix_linear_eq_lem_9940]
  linarith

private theorem log_card_le_lem_272 {a : ℕ} {G G' : ℕ → ℕ} (hS : CoreArithmeticNs24 a G G')
    (σ ν : Type) [Fintype σ] [Fintype ν] :
    Fintype.card σ * Real.log (((Fintype.card σ : ℝ) + 1) * 3) ≤
      G' (Fintype.card (σ ⊕ ν)) := by
  set n := Fintype.card σ
  set m := Fintype.card (σ ⊕ ν)
  have hnm : n ≤ m := by simp [n, m, Fintype.card_sum]
  have he : 3 ≤ (a + 10) ^ 2 :=
    (by norm_num : 3 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)
  have coreArithmeticDef_2274 : ∀ b, b ≤ G b := fun b =>
    ((show b ≤ a + b + 2 by omega).trans (Nat.le_self_pow (by positivity) _)).trans (hS.1.2 b)
  have hG : G m ≤ G' m := by
    have h_eq_hyp_32 : G^[9] m = G^[8] (G m) := Function.iterate_succ_apply G 8 m
    exact (Function.id_le_iterate_of_id_le coreArithmeticDef_2274 8 (G m)).trans (h_eq_hyp_32 ▸ hS.2 m)
  have deriv_coeff_nat_deg_le_lem_6 : n * ((n + 1) * 3) ≤ coreArithmeticDef_1626 a m := by
    have hn' : n * ((n + 1) * 3) ≤ m * ((m + 1) * 3) := Nat.mul_le_mul hnm (by omega)
    have h4 : m * ((m + 1) * 3) ≤ (m + 2) ^ 3 := by
      rw [pow_succ, pow_two]
      nlinarith
    have h5 : (m + 2) ^ 3 ≤ (a + m + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have core_arithmetic_eq_lem_23628 : (a + m + 2) ^ 3 ≤ (a + m + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) he
    exact hn'.trans (h4.trans (h5.trans core_arithmetic_eq_lem_23628))
  have diff_on_diff_exists_lem_8 : Real.log (((n : ℝ) + 1) * 3) ≤ ((n : ℝ) + 1) * 3 := Real.log_le_self (by positivity)
  calc (n : ℝ) * Real.log (((n : ℝ) + 1) * 3) ≤ n * (((n : ℝ) + 1) * 3) :=
        mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (Nat.cast_nonneg _)
    _ ≤ G' m := by exact_mod_cast (deriv_coeff_nat_deg_le_lem_6.trans (hS.1.2 m)).trans hG

theorem witt_subspace_eq_lem_2586 : MatrixLinearNs1300 IsInfPlaceFinPlaceLogHeightExistsPred := by
  intro a G G' hS S lead hl F _ _ x v h hN
  obtain ⟨a, b, ha, hb, hle⟩ := inf_place_fin_place_log_height_exists_lem S lead hl F x v h hN
  refine ⟨a, b, ha, hb, hle.trans ?_⟩
  gcongr
  exact log_card_le_lem_272 hS S.σ S.ν

end Arithmetic2.V.WittSubspaceNs66
