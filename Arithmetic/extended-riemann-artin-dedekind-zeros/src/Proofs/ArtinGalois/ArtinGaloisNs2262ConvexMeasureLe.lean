module
public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.SchemesCurvesNs564Star
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois3100
public import Proofs.ConvexMeasure.ArtinGaloisNs764ConvexMeasureEq
public import Proofs.ArtinGalois.ArtinGaloisNs2142ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs1242ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs2472CoreArithmeticTendsto
public import Proofs.ArtinGalois.ArtinGaloisNs2994CardLe466
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2262
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem convex_measure_le_lem_1508 {R : Type*} [MetricSpace R] [CoreArithmeticNs3666 R] [CoreArithmeticNs176 R] (x y : R) :
    norm_integral_eq_of_measurable_lem (x ⊞₂ y) ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y := by
  have h := convex_measure_eq_lem_7224 x y (0 : R) 0
  have h0 : (0 : R) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

theorem log_card_sum_le_lem {R : Type*} [MetricSpace R] [CoreArithmeticNs3666 R] [CoreArithmeticNs176 R] (A A'' U B B' h_step_hyp_5836 : R) (δ N : ℝ)
    (hU : dist U B ≤ δ) (hA : dist A A'' ≤ δ) (hK : tensorLiouvilleDef_126 A'' B ≤ tensorLiouvilleDef_126 A'' B' + δ) (hB' : dist h_step_hyp_5836 B' ≤ δ)
    (norm_le_lem : norm_integral_eq_of_measurable_lem A ≤ N) (matrix_linear_le_lem_1332 : norm_integral_eq_of_measurable_lem B ≤ N) (h_norm_hyp_62 : norm_integral_eq_of_measurable_lem B' ≤ N) :
    tensorLiouvilleDef_126 A U ≤ tensorLiouvilleDef_126 A h_step_hyp_5836 + δ * (1 + 4 * N) := by
  have f1 := (abs_le.1 (CoreArithmeticNs3666.abs_le_lem_896 A U B)).2
  have f2 := (abs_le.1 (CoreArithmeticNs3666.abs_le_lem_896 B A A'')).2
  have linear_recurrence_eq_lem_228 := (abs_le.1 (CoreArithmeticNs3666.abs_le_lem_896 B' A'' A)).2
  have linear_recurrence_eq_lem_836 := (abs_le.1 (CoreArithmeticNs3666.abs_le_lem_896 A B' h_step_hyp_5836)).2
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 B A, CoreArithmeticNs3666.convex_measure_eq_lem_500 B A''] at f2
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 B' A'', CoreArithmeticNs3666.convex_measure_eq_lem_500 B' A] at linear_recurrence_eq_lem_228
  have g1 : norm_integral_eq_of_measurable_lem A * dist U B ≤ N * δ := mul_le_mul norm_le_lem hU dist_nonneg ((CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 A).trans norm_le_lem)
  have g2 : norm_integral_eq_of_measurable_lem B * dist A A'' ≤ N * δ := mul_le_mul matrix_linear_le_lem_1332 hA dist_nonneg ((CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 B).trans matrix_linear_le_lem_1332)
  have coreArithmeticDef_2204 : norm_integral_eq_of_measurable_lem B' * dist A'' A ≤ N * δ :=
    mul_le_mul h_norm_hyp_62 (by rw [dist_comm]; exact hA) dist_nonneg ((CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 B').trans h_norm_hyp_62)
  have artin_galois_eq_lem_10278 : norm_integral_eq_of_measurable_lem A * dist B' h_step_hyp_5836 ≤ N * δ :=
    mul_le_mul norm_le_lem (by rw [dist_comm]; exact hB') dist_nonneg ((CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 A).trans norm_le_lem)
  linarith

theorem core_arithmetic_le_lem_4212 {Z : ℝ} (IsConvexMeasureExistsPred82 : 100 ≤ Z) (k κ : ℕ) :
    (Z ^ (k + κ + 3))⁻¹ * (1 + 4 * (2 * Z + Z ^ (κ + 1))) ≤ (Z ^ k)⁻¹ := by
  have h_diff_hyp : 0 < Z := by linarith
  have h1 : Z ≤ Z ^ (κ + 1) := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ (κ + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : 1 ≤ Z ^ (κ + 1) := le_trans (by linarith) h1
  have hZ2 : (13 : ℝ) ≤ Z ^ 2 := by nlinarith
  have h3 : Z ^ (κ + 1) * 13 ≤ Z ^ (κ + 1) * Z ^ 2 := mul_le_mul_of_nonneg_left hZ2 (by positivity)
  have hW : 1 + 4 * (2 * Z + Z ^ (κ + 1)) ≤ Z ^ (κ + 1) * Z ^ 2 := by linarith
  have deriv_coeff_nat_deg_le_lem_6 : Z ^ (k + κ + 3) = Z ^ k * (Z ^ (κ + 1) * Z ^ 2) := by ring
  rw [deriv_coeff_nat_deg_le_lem_6]
  have hpos : 0 < Z ^ (κ + 1) * Z ^ 2 := by positivity
  have hk : 0 < Z ^ k := by positivity
  have h_lt_hyp_1972 := hpos.ne'
  have hk' := hk.ne'
  calc (Z ^ k * (Z ^ (κ + 1) * Z ^ 2))⁻¹ * (1 + 4 * (2 * Z + Z ^ (κ + 1)))
      ≤ (Z ^ k * (Z ^ (κ + 1) * Z ^ 2))⁻¹ * (Z ^ (κ + 1) * Z ^ 2) :=
        mul_le_mul_of_nonneg_left hW (by positivity)
    _ = (Z ^ k)⁻¹ := by field_simp

theorem matrix_linear_prop_of_matrix_lem : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r e : ℕ) (a₁ a₀ s₁ s₀ : ConvexMeasureNs884 L) (a b : ν → ConvexMeasureNs884 L)
      (X : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e))
      (T : ν → towerBound → convexMeasureDef_696 E.w.D (E.P ^ e)),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.ArtinGaloisNs1154 m a₁ (E.P ^ e * E.Υ ^ 2) → E.ArtinGaloisNs1154 m a₀ (E.P ^ e) → E.ArtinGaloisNs1154 m a₀ (E.P ^ e * E.Υ ^ 4) →
      E.ArtinGaloisNs1154 m s₀ (E.P ^ e) → E.ArtinGaloisNs1154 m s₀ (E.P ^ e * E.Υ ^ 2) → E.ArtinGaloisNs1154 m s₁ (E.P ^ e) →
      E.ArtinGaloisNs1154 m s₁ (E.P ^ e * E.Υ ^ 2) → E.ArtinGaloisNs1154 m s₁ (E.P ^ e * E.Υ ^ 4) →
      (∀ z, E.ArtinGaloisNs1154 m (a z) (E.P ^ e)) → (∀ z, E.ArtinGaloisNs1154 m (b z) (E.P ^ e)) →
      E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ a₁ → E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ a₀ → E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ s₀ →
      E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ (a z)) →
      (∀ z, E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ (b z)) →
      E.SchemesCurvesNs40 m r (E.P ^ e) → E.SchemesCurvesNs40 m r (E.P ^ e * E.Υ ^ 2) → E.SchemesCurvesNs40 m r (E.P ^ e * E.Υ ^ 4) →
      MatrixLinearNs1134 (fun ω => (X ω, Y ω, fun z => T z ω)) →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 a₁ _ X ⊞₂ E.ℛ.matrix_linear_exists_lem_470 a₀ _ Y ⊞₂ E.artinGaloisDef_332 a (fun _ => E.P ^ e) T))
               (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 s₁ _ (E.mvpoly_poly_deriv_exists_lem_52 X Y) ⊞₂ E.ℛ.matrix_linear_exists_lem_470 s₀ _ Y ⊞₂ E.artinGaloisDef_332 b (fun _ => E.P ^ e) T)) ≤
        tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 a₁ _ X ⊞₂ E.ℛ.matrix_linear_exists_lem_470 a₀ _ Y ⊞₂ E.artinGaloisDef_332 a (fun _ => E.P ^ e) T))
          (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 s₀ _ X ⊞₂ E.ℛ.matrix_linear_exists_lem_470 s₁ _ Y ⊞₂ E.artinGaloisDef_332 b (fun _ => E.P ^ e) T)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, hSt⟩ := star (L := L) κ (k + κ + 3)
  obtain ⟨k₂, c₂, hR⟩ := ArtinGaloisNs2994.card_le_lem_466 (L := L) κ (k + κ + 3)
  obtain ⟨c₃, hK⟩ := ArtinGaloisNs2472.core_arithmetic_prop_of_tendsto_lem_2 (L := L) κ (k + κ + 3)
  obtain ⟨c₄, hN1⟩ := artin_galois_le_lem_2974 (L := L)
  obtain ⟨h_step_hyp_20200, h_supp_mem_hyp_60⟩ := card_le_lem_878 (L := L) κ
  refine ⟨max k₁ k₂, c₁ + c₂ + c₃ + c₄ + h_step_hyp_20200, ?_⟩
  intro E hE ν _ _ m r e a₁ a₀ s₁ s₀ a b X Y T hν hr core_arithmetic_eq_of_has_deriv_lem_2 hs h_step_hyp_42162 h_step_hyp_34856 h_step_hyp_25440 h_step_hyp_3356 h_step_hyp_5186 fs₁ h_step_hyp_50520 h_step_hyp_19960 fa fb
    h_step_hyp_7610 h_step_hyp_51026 rs₀ rs₁ mvpoly_poly_tot_deg_exists_lem_18 IsCoreArithmeticEqPred2272 h_step_hyp_55256 h_step_hyp_13340 h_step_hyp_50766 hU
  have h_step_hyp_23638 : E.ConvexMeasureSitesNs2 c₁ := hE.mono (by omega)
  have h_step_hyp_29610 : E.ConvexMeasureSitesNs2 c₂ := hE.mono (by omega)
  have h_eq_hyp_5152 : E.ConvexMeasureSitesNs2 c₃ := hE.mono (by omega)
  have h_ne_zero_hyp_986 : E.ConvexMeasureSitesNs2 c₄ := hE.mono (by omega)
  have h_step_hyp_44676 : E.ConvexMeasureSitesNs2 h_step_hyp_20200 := hE.mono (by omega)
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) ≤ E.Z := by linarith
  have val_fld_588 : (1 : ℝ) ≤ E.Z := by linarith
  have hl₁ : (E.Z ^ (max k₁ k₂))⁻¹ ≤ (E.Z ^ k₁)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_588 (le_max_left _ _))
  have hl₂ : (E.Z ^ (max k₁ k₂))⁻¹ ≤ (E.Z ^ k₂)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_588 (le_max_right _ _))
  have m₁ : ∀ s, E.ArtinGaloisNs1166 m r (E.Z ^ (max k₁ k₂))⁻¹ s → E.ArtinGaloisNs1166 m r (E.Z ^ k₁)⁻¹ s :=
    fun s h => ArtinGaloisNs1166.mono le_rfl le_rfl hl₁ h
  have m₂ : ∀ s, E.ArtinGaloisNs1166 m r (E.Z ^ (max k₁ k₂))⁻¹ s → E.ArtinGaloisNs1166 m r (E.Z ^ k₂)⁻¹ s :=
    fun s h => ArtinGaloisNs1166.mono le_rfl le_rfl hl₂ h
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  obtain ⟨H, hH⟩ := ArtinGaloisNs764.convex_measure_eq_lem_214 (Θ := convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) _ hU
  have h_le_hyp_8378 := ArtinGaloisNs1242.artin_galois_eq_lem_10398 hH
  have h_step_hyp_18170 := ArtinGaloisNs2142.artin_galois_eq_lem_7572 E r e X Y H T core_arithmetic_eq_of_has_deriv_lem_2 h_le_hyp_8378
  have hUV : MatrixLinearNs1134 (fun ω => (X ω, E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4) ω, fun z => T z ω)) := by
    have h1 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_18170
      ({ toFun := fun p => (p.1, fun j => p.2.1 j - (((p.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)), p.2.2)
         invFun := fun p => (p.1, fun j => p.2.1 j + (((p.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)), p.2.2)
         left_inv := fun p => by simp
         right_inv := fun p => by simp } :
        convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2) × convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 4) × (ν → convexMeasureDef_696 E.w.D (E.P ^ e)) ≃
          convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2) × convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 4) × (ν → convexMeasureDef_696 E.w.D (E.P ^ e)))
    convert h1 using 1
    funext ω
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext j
    show _ = E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) X ω j - (((X ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4))
    simp [SchemesCurvesNs564.mvpoly_poly_deriv_exists_lem_52]
  have h_step_hyp_17554 : MatrixLinearNs1134 X := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E' := fun ω => (Y ω, fun z => T z ω)) hU
  have h_eq_hyp_4784 := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (E := X) (E' := fun ω => (Y ω, fun z => T z ω)) hU
  have h_step_hyp_18576 : MatrixLinearNs1134 Y := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E' := fun ω (z : ν) => T z ω) h_eq_hyp_4784
  have IsMvpolyPolyMatrixExistsPred32 : ∀ z, MatrixLinearNs1134 (T z) := (convex_measure_iff_lem_316.1 (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (E := Y) (E' := fun ω (z : ν) => T z ω) h_eq_hyp_4784)).1
  have h_step_hyp_23610 : MatrixLinearNs1134 (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E' := fun ω (z : ν) => T z ω)
      (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (E := X) (E' := fun ω => (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4) ω, fun z => T z ω)) hUV)
  have coreArithmeticDef_854 : MatrixLinearNs1134 (E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) X) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E' := fun ω (z : ν) => T z ω) (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (E := X) h_step_hyp_18170)
  have n1 : ∀ (q : ℕ) [NeZero q] (s : ConvexMeasureNs884 L) (W : towerBound → convexMeasureDef_696 E.w.D q), E.ArtinGaloisNs1154 m s q → MatrixLinearNs1134 W →
      norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 s q W) ≤ E.Z := by
    intro q _ s W hf hw
    exact (pow_le_pow_iff_left₀ (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) h_diff_hyp two_ne_zero).1 (hN1 E h_ne_zero_hyp_986 m q s W hf hw)
  have convexMeasureDef_106 : ∀ x₁ x₂ x₃ : E.w.W.M.F, norm_integral_eq_of_measurable_lem x₁ ≤ E.Z → norm_integral_eq_of_measurable_lem x₂ ≤ E.Z → norm_integral_eq_of_measurable_lem x₃ ≤ E.Z ^ (κ + 1) →
      norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (x₁ ⊞₂ x₂ ⊞₂ x₃)) ≤ 2 * E.Z + E.Z ^ (κ + 1) := by
    intro x₁ x₂ x₃ h₁ h₂ h₃
    have hn : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (x₁ ⊞₂ x₂ ⊞₂ x₃)) = norm_integral_eq_of_measurable_lem (x₁ ⊞₂ x₂ ⊞₂ x₃) := (E.S.res.convex_measure_eq_lem_1674 _).2
    rw [hn]
    have := convex_measure_le_lem_1508 (x₁ ⊞₂ x₂) x₃
    have := convex_measure_le_lem_1508 x₁ x₂
    linarith
  have h_eq_hyp_7480 := h_supp_mem_hyp_60 E h_step_hyp_44676 m a (fun _ => E.P ^ e) T hν fa IsMvpolyPolyMatrixExistsPred32
  have h_eq_hyp_1892 := h_supp_mem_hyp_60 E h_step_hyp_44676 m b (fun _ => E.P ^ e) T hν fb IsMvpolyPolyMatrixExistsPred32
  have hd : dist (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 s₁ _ (E.mvpoly_poly_deriv_exists_lem_52 X Y) ⊞₂ E.ℛ.matrix_linear_exists_lem_470 s₀ _ Y ⊞₂ E.artinGaloisDef_332 b (fun _ => E.P ^ e) T))
      (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 s₁ _ (E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.matrix_linear_exists_lem_470 s₀ _ X ⊞₂
        E.artinGaloisDef_332 b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ (k + κ + 3))⁻¹ :=
    (hSt E h_step_hyp_23638 m r e s₀ s₁ b X Y H T hν hr core_arithmetic_eq_of_has_deriv_lem_2 hs h_step_hyp_3356 h_step_hyp_5186 h_step_hyp_50520 h_step_hyp_19960 fb (m₁ _ rs₀) (m₁ _ rs₁)
      (fun z => m₁ _ (IsCoreArithmeticEqPred2272 z)) h_step_hyp_55256 h_step_hyp_50766 h_le_hyp_8378).1
  have hA := hR E h_step_hyp_29610 m r e a₁ a₀ a X Y H T hν hr core_arithmetic_eq_of_has_deriv_lem_2 h_step_hyp_42162 h_step_hyp_34856 h_step_hyp_25440 fa (m₂ _ h_step_hyp_7610) (m₂ _ h_step_hyp_51026)
    (fun z => m₂ _ (mvpoly_poly_tot_deg_exists_lem_18 z)) h_step_hyp_55256 h_step_hyp_13340 h_step_hyp_50766 h_le_hyp_8378
  have hB := hR E h_step_hyp_29610 m r e s₀ s₁ b X Y H T hν hr core_arithmetic_eq_of_has_deriv_lem_2 h_step_hyp_5186 fs₁ h_step_hyp_19960 fb (m₂ _ rs₀) (m₂ _ rs₁)
    (fun z => m₂ _ (IsCoreArithmeticEqPred2272 z)) h_step_hyp_55256 h_step_hyp_13340 h_step_hyp_50766 h_le_hyp_8378
  have h_step_hyp_18030 := hK E h_eq_hyp_5152 m r e a₁ a₀ s₁ s₀ a b X (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) T hν hr core_arithmetic_eq_of_has_deriv_lem_2 h_step_hyp_42162 h_step_hyp_25440
    h_step_hyp_19960 h_step_hyp_5186 fa fb h_step_hyp_55256 h_step_hyp_13340 h_step_hyp_50766 hUV
  rw [convex_measure_eq_lem_5090 (E.ℛ.matrix_linear_exists_lem_470 s₁ _ (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4))) (E.ℛ.matrix_linear_exists_lem_470 s₀ _ X)] at h_step_hyp_18030
  have key := log_card_sum_le_lem _ _ _ _ _ _ _ (2 * E.Z + E.Z ^ (κ + 1)) hd hA h_step_hyp_18030 hB
    (convexMeasureDef_106 _ _ _ (n1 _ _ _ h_step_hyp_42162 h_step_hyp_17554) (n1 _ _ _ h_step_hyp_34856 h_step_hyp_18576) h_eq_hyp_7480)
    (convexMeasureDef_106 _ _ _ (n1 _ _ _ h_step_hyp_19960 coreArithmeticDef_854) (n1 _ _ _ h_step_hyp_5186 h_step_hyp_17554) h_eq_hyp_1892)
    (convexMeasureDef_106 _ _ _ (n1 _ _ _ h_step_hyp_5186 h_step_hyp_17554) (n1 _ _ _ h_step_hyp_19960 h_step_hyp_23610) h_eq_hyp_1892)
  have := core_arithmetic_le_lem_4212 IsConvexMeasureExistsPred82 k κ
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2262

end
