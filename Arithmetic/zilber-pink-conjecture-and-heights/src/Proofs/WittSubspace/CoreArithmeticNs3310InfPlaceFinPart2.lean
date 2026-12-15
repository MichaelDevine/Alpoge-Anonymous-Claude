module
public import Proofs.WittSubspace.CoreArithmeticNs3310MvpolyPolyLe
public import Proofs.WittSubspace.WittSubspaceNs452FinPlaceNe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
open Finset NumberField Height Module Arithmetic2.V.PolynomialRingsNs106 System WittSubspaceNs424 WittSubspaceNs452 WittSubspaceNs582
open Fintype (card)

private theorem inf_place_fin_place_log_height_exists_lem_4 (S : System) (lead : S.B → S.σ) (hl : S.IsWittSubspaceEqPred1426 lead) (F : Type) [Field F]
    [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (h : S.MatrixLinearNs104 x v) (hN : S.IsWittSubspaceNeZeroPred14 lead x) :
    ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.wittSubspaceDef_178 lead x v (a w) ≠ 0) ∧ (∀ w, S.wittSubspaceDef_178 lead x v (b w) ≠ 0) ∧
      logHeight (S.wittSubspaceDef_430 v) ≤ infPlaceFinPlaceDef_4 (S.wittSubspaceDef_178 lead x v) (S.wittSubspaceDef_840 lead x) a b +
        ∑ s, logHeightDef S.β x (S.β (.inl s)) +
          Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) * finrank ℚ F := by
  classical
  set c0 : ℝ := Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) with hc0
  have hinf := fun w : InfinitePlace F => card_prod_ne_zero_of_inf_place_lem S h hl hN w
  have hfin := fun w : FinitePlace F => prod_ne_zero_of_fin_place_lem S h hl hN w
  choose a ha hab using hinf
  choose b hb hbu h_ne_zero_hyp_1932 using hfin
  refine ⟨a, b, fun w => (ha w).1, fun w => (hb w).1, ?_⟩
  obtain ⟨T1, val_fld_5822⟩ := fin_place_ne_zero_lem_2 x
  obtain ⟨MatrixLinearNs352, val_fld_6406⟩ := fin_place_ne_zero_lem_2 (S.wittSubspaceDef_430 v)
  obtain ⟨PolynomialRingsNs1402, val_fld_5644⟩ := fin_place_ne_zero_lem_2 (fun k : S.Frame => S.wittSubspaceDef_178 lead x v k)
  set T := T1 ∪ MatrixLinearNs352 ∪ PolynomialRingsNs1402 with hT
  have h_le_hyp_14072 : ∀ w ∉ T, w ∉ T1 := fun w hw h1 => hw (by simp [hT, h1])
  have h_step_hyp_55402 : ∀ w ∉ T, w ∉ MatrixLinearNs352 := fun w hw h2 => hw (by simp [hT, h2])
  have h_step_hyp_38248 : ∀ w ∉ T, w ∉ PolynomialRingsNs1402 := fun w hw h3 => hw (by simp [hT, h3])
  have coreArithmeticDef_2274 : S.wittSubspaceDef_430 v ⟨Sum.inl, rfl⟩ = 1 := by
    have core_arithmetic_eq_lem_15176 := h.2.2.1
    show (Matrix.of fun s t => v s (Sum.inl t)).det = 1
    convert Matrix.det_one (n := S.σ) (R := F)
    ext s t
    simp [core_arithmetic_eq_lem_15176, Matrix.one_apply]
  set P : InfinitePlace F → ℝ := fun w => Real.log (⨆ J, w (S.wittSubspaceDef_430 v J)) with hP
  set P' : FinitePlace F → ℝ := fun w => Real.log (⨆ J, w (S.wittSubspaceDef_430 v J)) with hP'
  set M : S.σ → InfinitePlace F → ℝ := fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) with hM
  set M' : S.σ → FinitePlace F → ℝ := fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l))
    with hM'
  set IsAbsExistsPred380 : InfinitePlace F → ℝ := fun w => Real.log (w (S.wittSubspaceDef_178 lead x v (a w))) with h_lt_hyp_794
  set h_fin_place_finite_hyp : FinitePlace F → ℝ := fun w => Real.log (w (S.wittSubspaceDef_178 lead x v (b w))) with h_lt_hyp_1398
  have hH : logHeight (S.wittSubspaceDef_430 v) = ∑ w : InfinitePlace F, (w.mult : ℝ) * P w + ∑ w ∈ T, P' w :=
    inf_place_sum_mem_of_fin_place_log_height_lem (S.wittSubspaceDef_430 v) ⟨Sum.inl, rfl⟩ coreArithmeticDef_2274 T fun w hw i hi => val_fld_6406 w (h_step_hyp_55402 w hw) i hi
  have hB : ∀ s, logHeightDef S.β x (S.β (.inl s)) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ w ∈ T, M' s w := fun s =>
    inf_place_sum_mem_of_fin_place_log_height_lem (fun l : {l // S.β l = S.β (.inl s)} => x l) ⟨.inl (lead (S.β (.inl s))), hl s⟩ (hN.2 s) T
      fun w hw l hl' => val_fld_5822 w (h_le_hyp_14072 w hw) l hl'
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
    show Real.log (w (S.wittSubspaceDef_178 lead x v (b w))) = 0
    rw [val_fld_5644 w (h_step_hyp_38248 w h_mem_hyp_3222) (b w) (hb w).1, Real.log_one]
  have hvb : ∀ w : InfinitePlace F, P w ≤ IsAbsExistsPred380 w + ∑ s, M s w + c0 := by
    intro w
    have h_lt_hyp_600 : 0 < w (S.wittSubspaceDef_178 lead x v (a w)) := w.1.pos (ha w).1
    have h_lt_hyp_2154 : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)}) (by rw [hN.2 s, map_one]))
    have h_lt_hyp_200 : 0 < ⨆ J, w (S.wittSubspaceDef_430 v J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [coreArithmeticDef_2274, map_one]))
    have hK : 0 < ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ := by positivity
    have mvpoly_poly_tot_deg_le_lem_206 : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := Finset.prod_pos fun s _ => h_lt_hyp_2154 s
    have hle : (⨆ J, w (S.wittSubspaceDef_430 v J)) ≤ (((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ) *
        ((∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.wittSubspaceDef_178 lead x v (a w))) :=
      Real.iSup_le (hab w) (by positivity)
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
    have h_lt_hyp_200 : 0 < ⨆ J, w (S.wittSubspaceDef_430 v J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [coreArithmeticDef_2274, map_one]))
    have mvpoly_poly_tot_deg_le_lem_206 : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := Finset.prod_pos fun s _ => h_lt_hyp_2154 s
    have hle : (⨆ J, w (S.wittSubspaceDef_430 v J)) ≤
        (∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.wittSubspaceDef_178 lead x v (b w)) :=
      Real.iSup_le (h_ne_zero_hyp_1932 w) (by positivity)
    have diff_on_diff_exists_lem_8 := Real.log_le_log h_lt_hyp_200 hle
    rw [Real.log_mul mvpoly_poly_tot_deg_le_lem_206.ne' h_lt_hyp_600.ne', Real.log_prod (fun s _ => (h_lt_hyp_2154 s).ne')] at diff_on_diff_exists_lem_8
    simp only [hP', h_lt_hyp_1398, hM']
    linarith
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
  have e2 : ∑ w ∈ T, P' w ≤ ∑ w ∈ T, h_fin_place_finite_hyp w + ∑ s, ∑ w ∈ T, M' s w := by
    calc ∑ w ∈ T, P' w ≤ ∑ w ∈ T, (h_fin_place_finite_hyp w + ∑ s, M' s w) := Finset.sum_le_sum fun w _ => hwb w
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm]
  have matrix_linear_eq_lem_9940 : ∑ s, logHeightDef S.β x (S.β (.inl s)) =
      ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ s, ∑ w ∈ T, M' s w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => hB s
  rw [hH, hF, matrix_linear_eq_lem_9940]
  linarith

private theorem abs_le_lem_394 {k n : ℕ} (hk : k ≤ n) : k * ((k + 1) * 3) ≤ (n + 2) ^ (n + 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.le_zero.mp hk]
  have h3 : n + 2 ≤ (n + 2) ^ n := Nat.le_self_pow hn.ne' _
  have hp : (n + 2) ^ (n + 2) = (n + 2) ^ n * (n + 2) ^ 2 := pow_add _ _ _
  have h_le_hyp_916 : k * ((k + 1) * 3) ≤ n * ((n + 1) * 3) := Nat.mul_le_mul hk (Nat.mul_le_mul_right _ (by omega))
  rw [hp]
  nlinarith

private theorem abelian_heights_le_lem_6 {G G' : ℕ → ℕ} (hG : Lift G G') (k n : ℕ) (hk : k ≤ n) :
    (k : ℝ) * Real.log (((k : ℝ) + 1) * 3) ≤ G' n := by
  have coreArithmeticDef_2274 : id ≤ G := fun b => (Nat.le_self_pow (by omega) b).trans
    ((Nat.pow_le_pow_left (by omega) _).trans (hG.1.2 b))
  have core_arithmetic_le_of_exp_norm_lem : G n ≤ G^[99] n := by
    rw [Function.iterate_succ_apply]
    exact Function.id_le_iterate_of_id_le coreArithmeticDef_2274 98 (G n)
  have log_height_abs_le_lem : k * ((k + 1) * 3) ≤ G' n := ((abs_le_lem_394 hk).trans (hG.1.2 n)).trans (core_arithmetic_le_of_exp_norm_lem.trans (hG.2 n))
  have diff_on_diff_exists_lem_8 : Real.log (((k : ℝ) + 1) * 3) ≤ ((k : ℝ) + 1) * 3 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  calc (k : ℝ) * Real.log (((k : ℝ) + 1) * 3) ≤ (k : ℝ) * (((k : ℝ) + 1) * 3) :=
        mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (Nat.cast_nonneg _)
    _ ≤ G' n := by exact_mod_cast log_height_abs_le_lem

theorem witt_subspace_eq_lem_1618 : IsWittSubspaceEqPred174 := by
  intro G G' hG S lead hl F _ _ x v h hN
  obtain ⟨a, b, ha, hb, hle⟩ := inf_place_fin_place_log_height_exists_lem_4 S lead hl F x v h hN
  refine ⟨a, b, ha, hb, hle.trans ?_⟩
  have hc := abelian_heights_le_lem_6 hG (card S.σ) (card (S.σ ⊕ S.ν)) (by rw [Fintype.card_sum]; omega)
  gcongr

end Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
