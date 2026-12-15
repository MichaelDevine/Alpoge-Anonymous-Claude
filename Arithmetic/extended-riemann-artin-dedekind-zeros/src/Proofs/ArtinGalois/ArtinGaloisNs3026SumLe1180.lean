module

public import Proofs.ArtinGalois.SchemesCurvesNs564Prod2
public import Proofs.CoreArithmetic.CoreArithmeticNs3248CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinGaloisNs36ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs736Sqrt2
public import Proofs.ConvexMeasure.AnalyticZeroFreeBoxConvexMeasureLe
public import Proofs.ConvexMeasure.AnalyticZeroFreePrimeZmodLe
public import Proofs.ArtinGalois.QuantitativeCoreArithmeticLe
public import Proofs.ArtinGalois.ArtinGaloisNs848ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs3054ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisHostNsHostArtinGaloisEq
public import Proofs.ConvexMeasure.ConvexMeasureNs2096ConvexMeasureLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3026
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.Local2.CoreArithmeticNs3248

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sum_le_lem_1180 {K : Type} [Field K] {W : ConvexMeasureNs210 K} {ι : Type} (s : Finset ι) (u v : ι → W.M.F) :
    dist (core_arithmetic_prop_lem_1546 s u) (core_arithmetic_prop_lem_1546 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  have key : ∀ l : List ι, dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      exact (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add le_rfl ih)
  unfold core_arithmetic_prop_lem_1546
  rw [← Finset.sum_map_toList]
  exact key _

theorem sum_le_lem_644 {σ : ℕ → ℝ} {r : ℕ} (hσ : Antitone σ) (hr : ∀ j, r ≤ j → σ j = 0) :
    ∑ j ∈ Finset.range r, ((σ j - σ (j + 1)).toNNReal : ℝ) ≤ σ 0 := by
  have h1 : ∀ j ∈ Finset.range r, ((σ j - σ (j + 1)).toNNReal : ℝ) = σ j - σ (j + 1) := fun j _ =>
    Real.coe_toNNReal _ (sub_nonneg.2 (hσ (Nat.le_succ j)))
  have h2 : ∑ j ∈ Finset.range r, (σ j - σ (j + 1)) = σ 0 - σ r := Finset.sum_range_sub' σ r
  rw [Finset.sum_congr rfl h1, h2, hr r le_rfl]
  linarith

theorem sqrt_le_lem_56 (E : SchemesCurvesNs564 L) {σ : ℕ → ℝ} {r m q : ℕ} [NeZero q] {X : towerBound → convexMeasureDef_696 E.w.D q} (hX : MatrixLinearNs1134 X)
    (hσ : Antitone σ) (hr : ∀ j, r ≤ j → σ j = 0) (hq : ConvexMeasureNs1540 E.w E.sc m q) :
    norm_integral_eq_of_measurable_lem (E.prodDef_2 σ r X) ≤ σ 0 * Real.sqrt E.sc.T := by
  unfold SchemesCurvesNs564.prodDef_2
  refine (AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs3054.sum_le_lem_1500 E.w _ _).trans ?_
  have h1 : ∀ j ∈ Finset.range r, norm_integral_eq_of_measurable_lem ((σ j - σ (j + 1)).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 (j + 1) X)) ≤
      ((σ j - σ (j + 1)).toNNReal : ℝ) * Real.sqrt E.sc.T := by
    intro j _
    rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_6884]
    exact mul_le_mul_of_nonneg_left (AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1748.core_arithmetic_le_of_zmod_lem_10 E.w hX
      (fun x => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (E.P ^ (j + 1)) (core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) x)) hq.2) (by positivity)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_le_lem_644 hσ hr) (Real.sqrt_nonneg _)

theorem artin_galois_le_of_log_card_lem_6 (E : SchemesCurvesNs564 L) {σ : ℕ → ℝ} {r q q' : ℕ} [NeZero q] [NeZero q'] {X : towerBound → convexMeasureDef_696 E.w.D q}
    {X' : towerBound → convexMeasureDef_696 E.w.D q'} (hX : MatrixLinearNs1134 X) (hX' : MatrixLinearNs1134 X') (hσ : Antitone σ) (hr : ∀ j, r ≤ j → σ j = 0)
    {x F : ℝ} (hx : card_abs_prod_le_lem (fun o => E.w.artinGaloisDef_1058 1 X o ≠ E.w.artinGaloisDef_1058 1 X' o) ≤ x) (hx2 : x ≤ 1 / 2)
    (hF : (r : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) ≤ F) :
    dist (E.prodDef_2 σ r X) (E.prodDef_2 σ r X') ≤ σ 0 * (2 * coreArithmeticDef_620 x F) := by
  unfold SchemesCurvesNs564.prodDef_2
  refine (sum_le_lem_1180 _ _ _).trans ?_
  have h1 : ∀ j ∈ Finset.range r, dist ((σ j - σ (j + 1)).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 (j + 1) X))
      ((σ j - σ (j + 1)).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 (j + 1) X')) ≤
      ((σ j - σ (j + 1)).toNNReal : ℝ) * (2 * coreArithmeticDef_620 x F) := by
    intro j hj
    haveI : NeZero (E.P ^ (j + 1)) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
    rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hc : Real.log (Fintype.card (convexMeasureDef_696 E.w.D (E.P ^ (j + 1)))) ≤ F := by
      rw [E.w.card_le_lem_32]
      push_cast
      rw [Real.log_pow, Real.log_pow]
      push_cast
      have hj' : ((j : ℝ) + 1) ≤ r := by exact_mod_cast Finset.mem_range.1 hj
      have hl : 0 ≤ Real.log (E.P : ℝ) := Real.log_natCast_nonneg _
      have h3 := mul_le_mul_of_nonneg_right hj' (mul_nonneg (Nat.cast_nonneg (Fintype.card E.w.D)) hl)
      linarith
    refine convex_measure_le_of_log_card_lem_4 E.w.W
      (hX.1.comp (fun x => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (E.P ^ (j + 1)) (core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) x)))
      (hX'.1.comp (fun x => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (E.P ^ (j + 1)) (core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) x))) ?_ hx2 hc
    refine le_trans (AnalyticZeroFree.prime_zmod_le_lem_10 (B := fun o => E.w.artinGaloisDef_1058 1 X o ≠ E.w.artinGaloisDef_1058 1 X' o) fun o h he => h ?_) hx
    show zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (E.P ^ (j + 1)) (E.w.artinGaloisDef_1058 1 X o) = zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (E.P ^ (j + 1)) (E.w.artinGaloisDef_1058 1 X' o)
    rw [he]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul]
  have h0 : 0 ≤ 2 * coreArithmeticDef_620 x F := by unfold coreArithmeticDef_620; positivity
  exact mul_le_mul_of_nonneg_right (sum_le_lem_644 hσ hr) h0

theorem abs_eq_zero_lem_388 : ∀ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m r q q' : ℕ) [NeZero q] [NeZero q'] (a : ConvexMeasureNs884 L) (σ : ℕ → ℝ) (X : towerBound → convexMeasureDef_696 E.w.D q)
      (X' : towerBound → convexMeasureDef_696 E.w.D q'), E.ArtinGaloisNs1154 m a q → E.ArtinGaloisNs1154 m a q' → MatrixLinearNs1134 X → MatrixLinearNs1134 X' → (r : ℝ) ≤ E.Z →
      Antitone σ → (∀ j, σ j ≤ E.g.β * E.Z) → (∀ j, r ≤ j → σ j = 0) →
      card_abs_prod_le_lem (fun o => E.w.artinGaloisDef_1058 1 X o ≠ E.w.artinGaloisDef_1058 1 X' o) ≤ (E.Υ : ℝ)⁻¹ →
      |E.S.b (E.ℛ.matrix_linear_exists_lem_470 a q X) (E.S.nu_2 (E.prodDef_2 σ r X)) - E.S.b (E.ℛ.matrix_linear_exists_lem_470 a q' X') (E.S.nu_2 (E.prodDef_2 σ r X'))| ≤
        E.g.β * (E.Z ^ (k + 1))⁻¹ := by
  intro k
  obtain ⟨c₀, hc₀⟩ := ArtinDedekindLSeries.ArtinGaloisNs736.sqrt_prop_lem_2 (L := L)
  refine ⟨max c₀ (k + 40), ?_⟩
  intro E hE m r q q' _ _ a σ X X' h_eq_hyp_5914 h_step_hyp_10744 hX hX' h_lin_indep_hyp_70 hσ h_step_hyp_20204 h_step_hyp_59072 hpr
  have hc : k + 40 ≤ E.matrixDef_284 := le_trans (le_max_right _ _) hE.1
  have hT : 100 ≤ E.sc.T := E.sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < E.sc.T := by linarith
  have val_fld_5822 : 1 ≤ E.sc.T := by linarith
  have val_fld_588 : 1 ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_diff_hyp : 0 < E.Z := by linarith
  have hZT : E.Z ^ (k + 2) ≤ E.sc.T :=
    (pow_le_pow_right₀ val_fld_588 (by omega : k + 2 ≤ max c₀ (k + 40))).trans hE.2.1
  have h_prod_le_hyp_14 : E.Z ≤ E.sc.T := (le_self_pow₀ val_fld_588 (by omega : k + 2 ≠ 0)).trans hZT
  obtain ⟨⟨⟨he, h_mem_hyp_2884⟩, hW⟩, _⟩ := E.exp_eventually_lem_18
  obtain ⟨_, _, h_step_hyp_55652, h_le_hyp_10894, _⟩ := hW
  have h_le_hyp_2972 : 1 ≤ E.g.β := (one_le_pow₀ val_fld_5822).trans h_step_hyp_55652
  have h_ne_zero_hyp_1696 : 0 < E.g.β := by linarith
  have h_le_hyp_5008 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have val_fld_4958 : E.g.β * E.sc.T ≤ (E.g.β * E.sc.T) ^ E.matrixDef_284 := le_self_pow₀ h_le_hyp_5008 (by omega)
  have polynomial_rings_le_lem_644 : E.sc.T ^ 40 ≤ (E.g.β * E.sc.T) ^ E.matrixDef_284 :=
    (pow_le_pow_right₀ val_fld_5822 (by omega : 40 ≤ E.matrixDef_284)).trans (pow_le_pow_left₀ val_fld_2864.le (by nlinarith) _)
  have h_le_hyp_1752 : (E.g.β * E.sc.T) ^ E.matrixDef_284 ≤ (E.Υ : ℝ) := by
    have h1 : (1 : ℝ) ≤ (E.g.β * E.sc.T) ^ E.matrixDef_284 := one_le_pow₀ h_le_hyp_5008
    have h2 := E.prop_fld_1228
    have h3 : (E.Υ : ℝ) = ((E.p.1.P : ℕ) : ℝ) ^ E.υ := by simp [SchemesCurvesNs564.Υ, SchemesCurvesNs564.P]
    have h4 : (E.g.β * E.sc.T) ^ E.matrixDef_284 * (E.g.β * E.sc.T) ^ E.matrixDef_284 ≤ E.sc.lo * E.sc.lo :=
      mul_le_mul h_le_hyp_10894 h_le_hyp_10894 (by positivity) (by linarith)
    rw [h3]
    nlinarith
  have h_le_hyp_13412 : 2 * E.g.β ≤ (E.Υ : ℝ) := by nlinarith
  have h_le_hyp_6538 : (E.Υ : ℝ)⁻¹ ≤ E.sc.τ / 2 := by
    calc (E.Υ : ℝ)⁻¹ ≤ (2 * E.g.β)⁻¹ := inv_anti₀ (by positivity) h_le_hyp_13412
      _ = E.g.β⁻¹ / 2 := by ring
      _ ≤ E.sc.τ / 2 := by linarith
  have h_le_hyp_5176 : (E.Υ : ℝ)⁻¹ ≤ (E.sc.T ^ 40)⁻¹ := inv_anti₀ (by positivity) (polynomial_rings_le_lem_644.trans h_le_hyp_1752)
  have h_lt_hyp_598 : (0 : ℝ) ≤ (E.Υ : ℝ)⁻¹ := by positivity
  have h_step_hyp_57772 : (E.Υ : ℝ)⁻¹ ≤ 1 / 2 := by
    have h_eq_hyp_5498 : (2 : ℝ) ≤ E.sc.T ^ 40 := by
      have := le_self_pow₀ val_fld_5822 (by norm_num : 40 ≠ 0)
      linarith
    refine h_le_hyp_5176.trans ?_
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h_eq_hyp_5498
  have h_le_hyp_11494 : 0 ≤ σ 0 := by
    have := hσ (Nat.zero_le r)
    rw [h_step_hyp_59072 r le_rfl] at this
    exact this
  have h_le_hyp_1176 : σ 0 ≤ E.g.β * E.Z := h_step_hyp_20204 0
  have h_step_hyp_36928 : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m a := ⟨h_eq_hyp_5914.1, h_eq_hyp_5914.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h_eq_hyp_5914.2.2.2.1⟩
  have hy : dist (E.ℛ.matrix_linear_exists_lem_470 a q X) (E.ℛ.matrix_linear_exists_lem_470 a q' X') ≤ E.sc.e * E.sc.T ^ 2 :=
    E.ℛ.artin_galois_le_lem_2136 (by omega) h_step_hyp_36928 h_eq_hyp_5914.2.2.2.2 h_step_hyp_10744.2.2.2.2 hX hX' (hpr.trans h_le_hyp_6538)
  have hy2 : dist (E.ℛ.matrix_linear_exists_lem_470 a q X) (E.ℛ.matrix_linear_exists_lem_470 a q' X') ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ * E.sc.T ^ 2 :=
    hy.trans (mul_le_mul_of_nonneg_right he (by positivity))
  obtain ⟨z', h_step_hyp_24330, h_step_hyp_56560⟩ := hc₀ E (hE.mono (le_max_left _ _)) m q' a X' h_step_hyp_10744 hX'
  have h_norm_le_hyp_16 : norm_integral_eq_of_measurable_lem z' ≤ Real.sqrt E.sc.T :=
    ConvexMeasureNs2096.convex_measure_le_lem_708 E.w.W.mass (Real.sqrt_nonneg _) h_step_hyp_24330
  have hsq : Real.sqrt E.sc.T ≤ E.sc.T := by
    calc Real.sqrt E.sc.T ≤ Real.sqrt (E.sc.T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = E.sc.T := Real.sqrt_sq val_fld_2864.le
  have h_le_hyp_10088 : (E.sc.T ^ 3)⁻¹ ≤ E.sc.T := by
    have : (1 : ℝ) ≤ E.sc.T ^ 3 := one_le_pow₀ val_fld_5822
    calc (E.sc.T ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
      _ ≤ E.sc.T := val_fld_5822
  have h_step_hyp_10584 : norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 a q' X') ≤ 2 * E.sc.T := by
    have h1 : norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 a q' X') ≤ dist (E.ℛ.matrix_linear_exists_lem_470 a q' X') z' + norm_integral_eq_of_measurable_lem z' := by
      show dist _ 0 ≤ dist _ z' + dist z' 0
      exact dist_triangle _ _ _
    linarith
  have core_arithmetic_le_lem_1142 : E.S.norm_iff_lem.convex_measure_eq_lem_7024 (E.S.nu_2 (E.prodDef_2 σ r X)) = 0 := AnalyticZeroFree.Field.Quantitative.ArtinGaloisHostNs.artin_galois_eq_zero_lem_230 E.S.norm_iff_lem _
  have h_eq_hyp_1548 : E.S.norm_iff_lem.convex_measure_eq_lem_7024 (E.S.nu_2 (E.prodDef_2 σ r X')) = 0 := AnalyticZeroFree.Field.Quantitative.ArtinGaloisHostNs.artin_galois_eq_zero_lem_230 E.S.norm_iff_lem _
  have hL := E.S.norm_iff_lem.abs_le_lem_2274 (E.ℛ.matrix_linear_exists_lem_470 a q X) (E.ℛ.matrix_linear_exists_lem_470 a q' X') core_arithmetic_le_lem_1142
  have hR := E.S.norm_iff_lem.abs_le_lem_950 (E.ℛ.matrix_linear_exists_lem_470 a q' X') core_arithmetic_le_lem_1142 h_eq_hyp_1548
  have h_le_hyp_3500 : dist (E.S.nu_2 (E.prodDef_2 σ r X)) Chain2.o ≤ E.g.β * E.Z * E.sc.T := by
    refine le_trans (le_of_eq (E.S.norm_iff_lem.abs_eq_zero_lem_38 _)) ?_
    refine (FilteredRingGrading.matrix_linear_le_lem_668 E.S.norm_iff_lem.convex_measure_eq_lem_1214 _).trans ((sqrt_le_lem_56 E hX hσ h_step_hyp_59072 h_eq_hyp_5914.2.2.2.2).trans ?_)
    exact mul_le_mul h_le_hyp_1176 hsq (Real.sqrt_nonneg _) (by positivity)
  have h_log_le_hyp_12 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ E.Z := by
    have hP0 : (0 : ℝ) < (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.pos
    rw [← Real.log_pow]
    calc Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) ≤ Real.log E.Z := Real.log_le_log (by positivity) E.pow_le
      _ ≤ E.Z - 1 := Real.log_le_sub_one_of_pos h_diff_hyp
      _ ≤ E.Z := by linarith
  have h_log_le_hyp_998 : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hF : (r : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) ≤ E.sc.T ^ 20 := by
    calc (r : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) ≤ E.Z * E.Z :=
          mul_le_mul h_lin_indep_hyp_70 h_log_le_hyp_12 h_log_le_hyp_998 h_diff_hyp.le
      _ ≤ E.sc.T * E.sc.T := mul_le_mul h_prod_le_hyp_14 h_prod_le_hyp_14 h_diff_hyp.le val_fld_2864.le
      _ = E.sc.T ^ 2 := by ring
      _ ≤ E.sc.T ^ 20 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have hf := AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs848.artin_galois_le_lem_1670 hT h_lt_hyp_598 h_le_hyp_5176
  have hdn : dist (E.S.nu_2 (E.prodDef_2 σ r X)) (E.S.nu_2 (E.prodDef_2 σ r X')) ≤ E.g.β * E.Z * (4 * (E.sc.T ^ 10)⁻¹) := by
    refine (AnalyticZeroFree.Field.Quantitative.ArtinGaloisHostNs.core_arithmetic_le_lem_6818 E.S.norm_iff_lem _ _).trans
      ((artin_galois_le_of_log_card_lem_6 E hX hX' hσ h_step_hyp_59072 hpr h_step_hyp_57772 hF).trans ?_)
    have h0 : 0 ≤ 2 * coreArithmeticDef_620 (E.Υ : ℝ)⁻¹ (E.sc.T ^ 20) := by unfold coreArithmeticDef_620; positivity
    calc σ 0 * (2 * coreArithmeticDef_620 (E.Υ : ℝ)⁻¹ (E.sc.T ^ 20)) ≤ (E.g.β * E.Z) * (2 * (2 * (E.sc.T ^ 10)⁻¹)) :=
          mul_le_mul h_le_hyp_1176 (by linarith) h0 (by positivity)
      _ = E.g.β * E.Z * (4 * (E.sc.T ^ 10)⁻¹) := by ring
  have h_ne_zero_hyp_1368 : 0 < E.Z ^ (k + 1) := by positivity
  have h_mem_hyp_714 : E.Z * E.Z ^ (k + 1) ≤ E.sc.T := by
    have : E.Z * E.Z ^ (k + 1) = E.Z ^ (k + 2) := by ring
    rw [this]
    exact hZT
  have val_fld_1524 : 4 * E.sc.T ^ 3 * (E.Z * E.Z ^ (k + 1)) ≤ E.sc.T ^ E.matrixDef_284 := by
    have h5 : E.sc.T ^ 5 ≤ E.sc.T ^ E.matrixDef_284 := pow_le_pow_right₀ val_fld_5822 (by omega)
    have core_arithmetic_eq_lem_23628 : 4 * E.sc.T ^ 3 * (E.Z * E.Z ^ (k + 1)) ≤ 4 * E.sc.T ^ 3 * E.sc.T :=
      mul_le_mul_of_nonneg_left h_mem_hyp_714 (by positivity)
    calc 4 * E.sc.T ^ 3 * (E.Z * E.Z ^ (k + 1)) ≤ 4 * E.sc.T ^ 3 * E.sc.T := core_arithmetic_eq_lem_23628
      _ = E.sc.T ^ 4 * 4 := by ring
      _ ≤ E.sc.T ^ 4 * E.sc.T := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = E.sc.T ^ 5 := by ring
      _ ≤ E.sc.T ^ E.matrixDef_284 := h5
  have h_ne_zero_hyp_2010 : 32 * E.sc.T * (E.Z * E.Z ^ (k + 1)) ≤ E.sc.T ^ 10 := by
    have h_dvd_hyp_98 : E.sc.T ≤ E.sc.T ^ 8 := le_self_pow₀ val_fld_5822 (by norm_num)
    have core_arithmetic_eq_lem_23628 : 32 * E.sc.T * (E.Z * E.Z ^ (k + 1)) ≤ 32 * E.sc.T * E.sc.T :=
      mul_le_mul_of_nonneg_left h_mem_hyp_714 (by positivity)
    calc 32 * E.sc.T * (E.Z * E.Z ^ (k + 1)) ≤ 32 * E.sc.T * E.sc.T := core_arithmetic_eq_lem_23628
      _ = E.sc.T ^ 2 * 32 := by ring
      _ ≤ E.sc.T ^ 2 * E.sc.T ^ 8 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = E.sc.T ^ 10 := by ring
  have artin_galois_eq_lem_6348 : 2 * dist (E.ℛ.matrix_linear_exists_lem_470 a q X) (E.ℛ.matrix_linear_exists_lem_470 a q' X') * dist (E.S.nu_2 (E.prodDef_2 σ r X)) Chain2.o ≤
      E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 := by
    calc 2 * dist (E.ℛ.matrix_linear_exists_lem_470 a q X) (E.ℛ.matrix_linear_exists_lem_470 a q' X') * dist (E.S.nu_2 (E.prodDef_2 σ r X)) Chain2.o
        ≤ 2 * ((E.sc.T ^ E.matrixDef_284)⁻¹ * E.sc.T ^ 2) * (E.g.β * E.Z * E.sc.T) := by
          gcongr
      _ = (2 * E.sc.T ^ 3 * E.Z * E.g.β) * (E.sc.T ^ E.matrixDef_284)⁻¹ := by ring
      _ ≤ (2 * E.sc.T ^ 3 * E.Z * E.g.β) * (4 * E.sc.T ^ 3 * (E.Z * E.Z ^ (k + 1)))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) val_fld_1524) (by positivity)
      _ = E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 := by field_simp; ring
  have core_arithmetic_eq_of_matrix_lem_356 : 2 * norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 a q' X') * dist (E.S.nu_2 (E.prodDef_2 σ r X)) (E.S.nu_2 (E.prodDef_2 σ r X')) ≤
      E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 := by
    calc 2 * norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 a q' X') * dist (E.S.nu_2 (E.prodDef_2 σ r X)) (E.S.nu_2 (E.prodDef_2 σ r X'))
        ≤ 2 * (2 * E.sc.T) * (E.g.β * E.Z * (4 * (E.sc.T ^ 10)⁻¹)) := by
          gcongr
      _ = (16 * E.sc.T * E.Z * E.g.β) * (E.sc.T ^ 10)⁻¹ := by ring
      _ ≤ (16 * E.sc.T * E.Z * E.g.β) * (32 * E.sc.T * (E.Z * E.Z ^ (k + 1)))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h_ne_zero_hyp_2010) (by positivity)
      _ = E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 := by field_simp; ring
  calc |E.S.b (E.ℛ.matrix_linear_exists_lem_470 a q X) (E.S.nu_2 (E.prodDef_2 σ r X)) - E.S.b (E.ℛ.matrix_linear_exists_lem_470 a q' X') (E.S.nu_2 (E.prodDef_2 σ r X'))|
      ≤ |E.S.b (E.ℛ.matrix_linear_exists_lem_470 a q X) (E.S.nu_2 (E.prodDef_2 σ r X)) - E.S.b (E.ℛ.matrix_linear_exists_lem_470 a q' X') (E.S.nu_2 (E.prodDef_2 σ r X))| +
        |E.S.b (E.ℛ.matrix_linear_exists_lem_470 a q' X') (E.S.nu_2 (E.prodDef_2 σ r X)) - E.S.b (E.ℛ.matrix_linear_exists_lem_470 a q' X') (E.S.nu_2 (E.prodDef_2 σ r X'))| :=
        abs_sub_le _ _ _
    _ ≤ 2 * dist (E.ℛ.matrix_linear_exists_lem_470 a q X) (E.ℛ.matrix_linear_exists_lem_470 a q' X') * dist (E.S.nu_2 (E.prodDef_2 σ r X)) Chain2.o +
        2 * norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 a q' X') * dist (E.S.nu_2 (E.prodDef_2 σ r X)) (E.S.nu_2 (E.prodDef_2 σ r X')) := add_le_add hL hR
    _ ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 + E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 := add_le_add artin_galois_eq_lem_6348 core_arithmetic_eq_of_matrix_lem_356
    _ = E.g.β * (E.Z ^ (k + 1))⁻¹ := by ring

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3026

end
