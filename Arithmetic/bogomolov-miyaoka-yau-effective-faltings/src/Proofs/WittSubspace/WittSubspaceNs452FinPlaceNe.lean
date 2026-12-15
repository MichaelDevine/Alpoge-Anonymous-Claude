module
public import Proofs.WittSubspace.WittSubspaceNs582WittSubspaceExists

@[expose] public section

noncomputable section
namespace Arithmetic2.V.PolynomialRingsNs106.WittSubspaceNs452
open Finset NumberField Height Module

theorem fin_place_ne_zero_lem_2 {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι] (f : ι → F) :
    ∃ T : Finset (FinitePlace F), ∀ w ∉ T, ∀ i, f i ≠ 0 → w (f i) = 1 := by
  classical
  have hfin : (⋃ i ∈ {i | f i ≠ 0}, Function.mulSupport fun w : FinitePlace F => w (f i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine ⟨hfin.toFinset, fun w hw i hi => ?_⟩
  by_contra coeff_ne_zero_of_val_lem
  apply hw
  rw [Set.Finite.mem_toFinset]
  exact Set.mem_biUnion hi coeff_ne_zero_of_val_lem

theorem inf_place_sum_mem_of_fin_place_log_height_lem {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι] (y : ι → F) (i0 : ι)
    (hy : y i0 = 1) (T : Finset (FinitePlace F)) (hT : ∀ w ∉ T, ∀ i, y i ≠ 0 → w (y i) = 1) :
    logHeight y = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (⨆ i, v (y i)) +
      ∑ w ∈ T, Real.log (⨆ i, w (y i)) := by
  have hy0 : y ≠ 0 := fun h0 => by
    have := congrFun h0 i0
    rw [hy, Pi.zero_apply] at this
    exact one_ne_zero this
  have hinf : ∀ v : InfinitePlace F, 1 ≤ ⨆ i, v (y i) := fun v =>
    le_ciSup_of_le (Finite.bddAbove_range _) i0 (by rw [hy, map_one])
  have hfin : ∀ w : FinitePlace F, 1 ≤ ⨆ i, w (y i) := fun w =>
    le_ciSup_of_le (Finite.bddAbove_range _) i0 (by rw [hy, map_one])
  have hout : ∀ w ∉ T, (⨆ i, w (y i)) = 1 := fun w hw =>
    le_antisymm (Real.iSup_le (fun i => by
      by_cases hi : y i = 0
      · rw [hi, map_zero]; exact zero_le_one
      · rw [hT w hw i hi]) zero_le_one) (hfin w)
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hy0,
    finprod_eq_prod_of_mulSupport_subset (s := T) _ (fun w hw => by
      by_contra h_mem_hyp_3222
      exact hw (hout w h_mem_hyp_3222))]
  have h1 : 0 < ∏ v : InfinitePlace F, (⨆ i, v (y i)) ^ v.mult :=
    Finset.prod_pos fun v _ => pow_pos (lt_of_lt_of_le zero_lt_one (hinf v)) _
  have h2 : 0 < ∏ w ∈ T, ⨆ i, w (y i) := Finset.prod_pos fun w _ => lt_of_lt_of_le zero_lt_one (hfin w)
  rw [Real.log_mul h1.ne' h2.ne', Real.log_prod (fun v _ => (pow_pos (lt_of_lt_of_le zero_lt_one (hinf v)) _).ne'),
    Real.log_prod (fun w _ => (lt_of_lt_of_le zero_lt_one (hfin w)).ne')]
  simp only [Real.log_pow]

end Arithmetic2.V.PolynomialRingsNs106.WittSubspaceNs452

namespace Arithmetic2.V.PolynomialRingsNs106
open Finset NumberField Height Module System WittSubspaceNs424 WittSubspaceNs452 WittSubspaceNs582

theorem log_card_eq_lem_46 : IsInfPlaceFinPlaceLogHeightExistsPred4 := by
  intro S lead hl
  refine ⟨Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3), ?_⟩
  intro F _ _ x v h hN
  classical
  set c0 : ℝ := Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) with hc0
  have hinf := fun w : InfinitePlace F => card_prod_ne_zero_of_inf_place_lem S h hl hN w
  have hfin := fun w : FinitePlace F => prod_ne_zero_of_fin_place_lem S h hl hN w
  choose a ha hab using hinf
  choose b hb hbu h_ne_zero_hyp_1932 using hfin
  refine ⟨a, b, ha, hb, ?_⟩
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
      rw [if_neg hn, sub_zero, h_lt_hyp_1398]
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra h_mem_hyp_3222
    apply hw
    simp only [h_lt_hyp_1398]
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

end Arithmetic2.V.PolynomialRingsNs106
