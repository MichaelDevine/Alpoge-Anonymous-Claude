module
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureEq
public import Proofs.ConvexMeasure.CoreArithmeticNs2200LogExpLe
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.CoreArithmeticNs3244CoreArithmeticEq
public import Proofs.ConvexMeasure.CoreArithmeticNs3244ConvexMeasureEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

open Classical

theorem core_arithmetic_eq_lem_1128 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {σ : Type} {P : σ → AbelianHeightsNs136} {CoreArithmeticNs842 : ℕ} [NeZero CoreArithmeticNs842]
    {t t' : σ} (ht : t = t') (j : w.ConvexMeasureNs1206 sc CoreArithmeticNs842 ((P t).convex_measure_eq_lem_2594 h η)) :
    (cast (congrArg (fun u => w.ConvexMeasureNs1206 sc CoreArithmeticNs842 ((P u).convex_measure_eq_lem_2594 h η)) ht) j).toArtinGaloisNs814.toConvexMeasureNs1988 = j.toArtinGaloisNs814.toConvexMeasureNs1988 := by
  subst ht
  rfl

theorem core_arithmetic_eq_lem_4626 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {σ σ' : Type} [Fintype σ] [DecidableEq σ]
    [Fintype σ'] [DecidableEq σ'] {P : σ → AbelianHeightsNs136} {q : σ → ℕ} [∀ α, NeZero (q α)] {D R o ε : ℝ} (d : σ' ≃ σ)
    (s : AbelianHeightsNs16 w sc h η P q D R o ε) :
    ∃ s' : AbelianHeightsNs16 w sc h η (fun a => P (d a)) (fun a => q (d a)) D R o ε,
      ∀ lo U δ : ℝ, ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η P) s.y lo U δ →
        ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η fun a => P (d a)) s'.y lo U δ := by
  have hcard : Fintype.card σ' = Fintype.card σ := Fintype.card_congr d
  let g : Box (fun a => q (d a)) ≃ Box q := Equiv.piCongrLeft (fun α => ZMod (q α)) d
  have hgd : ∀ X : Box (fun a => q (d a)), (fun a => g X (d a)) = X := fun X =>
    funext fun a => Equiv.piCongrLeft_apply_apply _ _ _ _
  have h_step_hyp_39352 : ∀ (X : Box fun a => q (d a)) (α : σ), (g X α).val = (X (d.symm α)).val := by
    intro X α
    obtain ⟨a, rfl⟩ := d.surjective α
    have h1 : g X (d a) = X a := Equiv.piCongrLeft_apply_apply _ _ _ _
    rw [h1]
    have key : ∀ a' (ha : a' = a), (X a').val = (X a).val := by rintro _ rfl; rfl
    exact (key _ (d.symm_apply_apply a)).symm
  refine ⟨⟨fun a => s.ζ (d a), fun a => s.good (d a), PolynomialRingsNs52.tensorLiouvilleDef_10 g (PolynomialRingsNs52.convex_measure_eq_lem_4216 g) s.y,
    PolynomialRingsNs52.convex_measure_prop_lem_496 (PolynomialRingsNs52.convex_measure_eq_lem_4216 g) s.rat, ?_⟩, ?_⟩
  · intro X hX
    have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun o => g (X o) := PolynomialRingsNs52.convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 g) X hX
    have h1 := s.sum_ne_zero_of_abs_lem _ IsConvexMeasureExistsPred82
    have h2 := core_arithmetic_eq_lem_1460 d (fun α => (s.ζ α).toConvexMeasureNs1988) _ IsConvexMeasureExistsPred82
    have h3 : (fun o a => g (X o) (d a)) = X := funext fun o => hgd (X o)
    rw [h3] at h2
    show dist (s.y.Y fun o => g (X o)) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun a => (s.ζ (d a)).toConvexMeasureNs1988).Y X) ≤ _
    rw [← h2, hcard]
    exact h1
  · intro lo U δ hA Q' _ hQ' h_step_hyp_18144 J'
    let J : ∀ α, w.ConvexMeasureNs1206 sc (Q' (d.symm α)) ((P α).convex_measure_eq_lem_2594 h η) := fun α =>
      cast (congrArg (fun t => w.ConvexMeasureNs1206 sc (Q' (d.symm α)) ((P t).convex_measure_eq_lem_2594 h η)) (d.apply_symm_apply α))
        (J' (d.symm α))
    have matrix_eq_zero_lem_168 : ∀ α, (J α).toArtinGaloisNs814.toConvexMeasureNs1988 = (J' (d.symm α)).toArtinGaloisNs814.toConvexMeasureNs1988 := fun α =>
      core_arithmetic_eq_lem_1128 (d.apply_symm_apply α) _
    have hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q' (d.symm α) := fun α => by
      have h1 := hQ' (d.symm α)
      simp only [Equiv.apply_symm_apply] at h1
      exact h1
    have hA' := hA (fun α => Q' (d.symm α)) hQ (fun α => h_step_hyp_18144 (d.symm α)) J
    have h1 := convex_measure_eq_lem_6596 hA' (PolynomialRingsNs52.convex_measure_eq_lem_4216 g)
    let coreArithmeticDef_482 : (∀ a, ZMod (Q' a)) ≃ ∀ α, ZMod (Q' (d.symm α)) :=
      (Equiv.piCongrLeft (fun a => ZMod (Q' a)) d.symm).symm
    have h2 := convex_measure_eq_lem_4032 h1 coreArithmeticDef_482
    have h_step_hyp_47996 : MatrixLinearExpansionNs (PolynomialRingsNs52.tensorLiouvilleDef_10 coreArithmeticDef_482 (PolynomialRingsNs52.convex_measure_eq_lem_4216 coreArithmeticDef_482) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988))
        (ConvexMeasureNs1988.coreArithmeticDef_34 fun a => (J' a).toArtinGaloisNs814.toConvexMeasureNs1988) 0 := by
      intro A h_not_hyp_8
      have h4 := core_arithmetic_eq_lem_1460 d.symm (fun a => (J' a).toArtinGaloisNs814.toConvexMeasureNs1988) A h_not_hyp_8
      have hpi : (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) = ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' (d.symm α)).toArtinGaloisNs814.toConvexMeasureNs1988 := by
        congr 1
        funext α
        exact matrix_eq_zero_lem_168 α
      show dist ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y fun o => coreArithmeticDef_482 (A o)) _ ≤ 0
      rw [hpi, h4]
      exact le_of_eq (dist_eq_zero.mpr rfl)
    have h3 := convex_measure_prop_lem_472 h2 h_step_hyp_47996
    rw [mul_zero, add_zero, ← hcard] at h3
    convert h3 using 1
    funext A X a
    obtain ⟨α, rfl⟩ := d.symm.surjective a
    show _ = (Equiv.piCongrLeft (fun a => ZMod (Q' a)) d.symm) (IsZmodZmodEqPred20 (coreArithmeticDef_482 A) (g X)) (d.symm α)
    rw [Equiv.piCongrLeft_apply_apply]
    show A (d.symm α) + ((X (d.symm α)).val : ZMod (Q' (d.symm α))) =
      coreArithmeticDef_482 A α + ((g X α).val : ZMod (Q' (d.symm α)))
    rw [h_step_hyp_39352]
    rfl

theorem log_prop_of_sum_lem (η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) (e : ℕ → ℕ) :
    0 ≤ ∑ α : Λ × Fin (m + 1), AbelianHeightsNs136.wt (convexMeasureDef_310 m f α) η m 0 (logDef_38 η) * e α.2 * Real.log 2 := by
  apply Finset.sum_nonneg
  intro α _
  refine mul_nonneg (mul_nonneg ?_ (Nat.cast_nonneg _)) (Real.log_nonneg (by norm_num))
  unfold AbelianHeightsNs136.wt
  apply Finset.sum_nonneg
  intro j _
  apply Finset.sum_nonneg
  intro k hk
  obtain ⟨core_arithmetic_exists_lem_758, schemes_curves_mem_lem_272⟩ := Finset.mem_Ico.mp hk
  rcases le_or_gt η 0 with hη | hη
  · exfalso
    have hw : logDef_38 η ≤ 0 := by
      unfold logDef_38
      apply Int.ceil_le.mpr
      push_cast
      exact div_nonpos_iff.mpr (Or.inl ⟨Real.log_nonneg (by norm_num), hη⟩)
    omega
  · apply mul_nonneg (NNReal.coe_nonneg _)
    rw [sub_nonneg]
    apply Real.exp_le_exp.mpr
    have : ((k : ℝ) + 1) * η = k * η + η := by ring
    linarith

theorem log_le_lem_36 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {qs : ℕ} [NeZero qs]
    {D R o ε S S₁ h_step_hyp_30626 ν : ℝ} (e : ℕ → ℕ) (N : ℕ) {E ρ o' ε' : ℝ},
    ConvexMeasureNs1482.IsTendstoEqPred20 sc → sc.e ≤ (sc.T ^ c)⁻¹ → ConvexMeasureNs848 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (convexMeasureDef_310 m f α).ConvexMeasureSitesNs2 m k₀ k₁) → 0 < h →
    zc ≤ Real.log qs → Real.log qs ≤ z → 1 ≤ z → zc ≤ lo →
    (∀ s ≤ m, zc ≤ e s * Real.log 2) → (∀ s ≤ m, (2 : ℝ) ^ e s * sc.T ^ 4 ≤ qs) →
    PolynomialRingsNs52.ConvexMeasureStruct30 S S₁ h_step_hyp_30626 → 1 ≤ N →
    (N * Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    (N * Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ S₁ → (N : ℝ) ≤ S₁ →
    R ≤ S₁ / 2 → R ^ 2 ≤ N → 10 * Real.sqrt N * (ν + o + 1) * Real.log S₁ ≤ S₁ / 2 →
    N * D + S₁ ^ 5 * Real.log S ≤ S / 10 ^ 10 → 1 ≤ ν + o →
    Real.log qs + 40 * Real.log sc.T ≤ U → lo + (c + 60) * Real.log sc.T ≤ U →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    N * D + 3 * S₁ ^ 6 * Real.log S ≤ h * (N * Fintype.card (Λ × Fin (m + 1))) * E →
    10 * Real.sqrt N * (ν + o + 1) * Real.log S₁ +
        100 * Real.sqrt (N * Fintype.card (Λ × Fin (m + 1)) * z) * Real.log S₁ ≤
      ρ * Real.sqrt (N * Fintype.card (Λ × Fin (m + 1))) →
    Real.sqrt N * o + 1 / S₁ + 5 * h_step_hyp_30626 ≤ o' → ε + 2 * o₁ sc ≤ ε' →
    ∀ s : AbelianHeightsNs16 w sc h η (convexMeasureDef_310 m f) (fun _ => qs) D R o ε, coreArithmeticDef_414 s.y ≤ ν →
      ∃ S' : ConvexMeasureStruct144 w sc h η m (Λ := Fin N × Λ) (fun α => f α.2) e E ρ o' ε',
        ∀ δ : ℝ, ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_884 h η m f) s.y lo U δ →
          ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_884 h η m (Λ := Fin N × Λ) fun α => f α.2) S'.y lo (U - 20 * Real.log sc.T)
            (δ + 2 * o₁ sc) := by
  obtain ⟨c₁, hc₁⟩ := log_card_le_lem_4
  obtain ⟨c₂, hc₂⟩ := log_card_le_lem_160
  refine ⟨max c₁ c₂, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Λ _ _ _ f qs _ D R o ε S S₁ h_step_hyp_30626 ν e N E ρ o' ε' h_step_hyp_56632 he hSup h_step_hyp_2238 hh deriv_card_coeff_prop_lem
    hqz matrix_linear_eq_lem_13028 h_log_le_hyp_308 h_step_hyp_40174 h_step_hyp_14030 h_card_lt_hyp hN1 h_card_hyp_30 h_mem_hyp_1054 h_le_hyp_12420 hRS h_mem_hyp_1210 hR1 h_mem_hyp_3828 h_le_hyp_8874 h_mem_hyp_3974 h_log_le_hyp_304 hUT hDE hρ ho' hε' s h_sum_hyp_34
  have hT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) h_step_hyp_56632.1
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_log_height_hyp_12 : 0 ≤ Real.log sc.T := Real.log_nonneg hT
  have ho₁ : 0 ≤ o₁ sc := by
    unfold o₁ ConvexMeasureNs1482.tendstoDef
    exact Real.rpow_nonneg val_fld_2864.le _
  have h_le_hyp_7976 : (1 : ℝ) ≤ S₁ := by linarith [h_card_lt_hyp.prop_fld_2148]
  have h_log_hyp_372 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [h_card_lt_hyp.prop_fld_1016])
  have hS0 : 0 ≤ S := by linarith [h_card_lt_hyp.prop_fld_1016]
  have val_fld_2704 : 0 ≤ S₁ ^ 5 * Real.log S := by positivity
  have h_le_hyp_9868 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have prop_fld_1538 : (0 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := Nat.cast_nonneg _
  have h_le_hyp_6090 : sc.e ≤ (sc.T ^ c₁)⁻¹ :=
    he.trans (inv_anti₀ (pow_pos val_fld_2864 _) (pow_le_pow_right₀ hT (le_max_left _ _)))
  have h_eq_hyp_1844 : sc.e ≤ (sc.T ^ c₂)⁻¹ :=
    he.trans (inv_anti₀ (pow_pos val_fld_2864 _) (pow_le_pow_right₀ hT (le_max_right _ _)))
  have h_ne_zero_hyp_434 : 0 ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z := mul_nonneg prop_fld_1538 (by linarith)
  have hcz : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ (N * Fintype.card (Λ × Fin (m + 1)) : ℝ) * z := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h_le_hyp_9868) h_ne_zero_hyp_434]
  have h_eq_hyp_3928 : (N : ℝ) * D ≤ S / 10 ^ 10 := by linarith
  have hD : D ≤ S / 10 ^ 10 := by
    rcases le_or_gt 0 D with hD0 | hD0
    · nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_9868 hD0]
    · have : 0 ≤ S / 10 ^ 10 := by positivity
      linarith
  have h_le_hyp_9304 : (c₁ : ℝ) ≤ ((max c₁ c₂ : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
  have h_le_hyp_3842 : (c₂ : ℝ) ≤ ((max c₁ c₂ : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
  have h_step_hyp_59634 : lo + (c₁ + 30) * Real.log sc.T ≤ U := by
    have := mul_le_mul_of_nonneg_right (show (c₁ : ℝ) + 30 ≤ (max c₁ c₂ : ℕ) + 60 by linarith) h_log_height_hyp_12
    linarith
  have h_log_hyp_174 : lo + (c₂ + 30) * Real.log sc.T ≤ U := by
    have := mul_le_mul_of_nonneg_right (show (c₂ : ℝ) + 30 ≤ (max c₁ c₂ : ℕ) + 60 by linarith) h_log_height_hyp_12
    linarith
  have h_log_hyp_408 : Real.log qs + 30 * Real.log sc.T ≤ U := by linarith
  obtain ⟨s1, h_step_hyp_42200, -⟩ := hc₁ (P := convexMeasureDef_310 m f) (q := fun _ => qs) N h_step_hyp_56632 h_le_hyp_6090 hSup h_step_hyp_2238 (fun _ => deriv_card_coeff_prop_lem)
    (fun _ => hqz) matrix_linear_eq_lem_13028 (hcz.trans h_card_hyp_30) h_card_lt_hyp hRS (hcz.trans h_mem_hyp_1054) hD (fun _ => h_log_hyp_408) h_step_hyp_59634 h_log_le_hyp_308 hUT hN1 h_le_hyp_12420 h_eq_hyp_3928
    h_mem_hyp_1210 h_le_hyp_8874 Fintype.card_pos s h_sum_hyp_34
  have h_step_hyp_8424 : (Fintype.card (Fin N × (Λ × Fin (m + 1))) : ℝ) = (N * Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have h_step_hyp_37998 : ∀ p : Fin N × (Λ × Fin (m + 1)), (convexMeasureDef_632 m e p.2 : ℝ) * sc.T ^ 4 ≤ ((fun _ => qs) p : ℕ) :=
    fun p => by
      simp only [convexMeasureDef_632]
      push_cast
      exact h_step_hyp_14030 _ (Nat.lt_succ_iff.mp p.2.2.isLt)
  have h_step_hyp_35632 : ∀ p : Fin N × (Λ × Fin (m + 1)), zc ≤ Real.log (convexMeasureDef_632 m e p.2) := fun p => by
    simp only [convexMeasureDef_632]
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    exact h_step_hyp_40174 _ (Nat.lt_succ_iff.mp p.2.2.isLt)
  have hpos : 0 < Fintype.card (Fin N × (Λ × Fin (m + 1))) :=
    Fintype.card_pos_iff.mpr ⟨(⟨0, hN1⟩, Classical.arbitrary Λ, 0)⟩
  obtain ⟨s2, -, h_mem_hyp_3042⟩ := hc₂ (q' := fun p : Fin N × (Λ × Fin (m + 1)) => convexMeasureDef_632 m e p.2) h_step_hyp_56632 h_eq_hyp_1844 hSup
    (fun p => h_step_hyp_2238 p.2) (fun _ => deriv_card_coeff_prop_lem) (fun _ => hqz) matrix_linear_eq_lem_13028 (by rw [h_step_hyp_8424]; exact h_card_hyp_30) h_card_lt_hyp hR1
    (by rw [h_step_hyp_8424]; exact h_mem_hyp_1054) h_mem_hyp_3828 (fun _ => h_log_hyp_408) h_log_hyp_174 h_log_le_hyp_308 hUT h_step_hyp_37998 h_step_hyp_35632 hpos s1
  obtain ⟨witt_subspace_eq_lem_2272, h_step_hyp_21448⟩ := core_arithmetic_eq_lem_4626 (Equiv.prodAssoc (Fin N) Λ (Fin (m + 1))) s2
  have h_step_hyp_42050 : (Fintype.card ((Fin N × Λ) × Fin (m + 1)) : ℝ) = (N * Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have h_le_hyp_344 : S₁ ^ 5 * Real.log S ≤ S₁ ^ 6 * Real.log S :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_le_hyp_7976 (by norm_num)) h_log_hyp_372
  have hsum := log_prop_of_sum_lem η m (fun α : Fin N × Λ => f α.2) e
  obtain ⟨witt_subspace_eq_lem_3180, h_le_hyp_1842⟩ := AbelianHeightsNs16.mono (D' := logCardSumDef_2 h η m (fun α : Fin N × Λ => f α.2) e E)
    (R' := ρ * Real.sqrt (Fintype.card ((Fin N × Λ) × Fin (m + 1)))) (o' := o') (ε' := ε')
    (by
      unfold logCardSumDef_2
      rw [h_step_hyp_42050]
      have := mul_nonneg hh.le hsum
      linarith)
    (by
      rw [h_step_hyp_42050, h_step_hyp_8424]
      exact hρ)
    ho' (by linarith) (show AbelianHeightsNs16 w sc h η (convexMeasureDef_310 m fun α : Fin N × Λ => f α.2) (convexMeasureDef_632 m e) _ _ _ _ from witt_subspace_eq_lem_2272)
  refine ⟨witt_subspace_eq_lem_3180, fun δ hA => ?_⟩
  have h1 : ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η fun p : Fin N × (Λ × Fin (m + 1)) => convexMeasureDef_310 m f p.2) s1.y lo U δ := by
    rw [h_step_hyp_42200]
    exact convex_measure_eq_lem_950 hN1 hA
  have h3 := h_step_hyp_21448 lo (U - 10 * Real.log sc.T) (δ + o₁ sc) (h_mem_hyp_3042 δ h1)
  have h4 : ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_884 h η m fun α : Fin N × Λ => f α.2) witt_subspace_eq_lem_2272.y lo (U - 10 * Real.log sc.T)
      (δ + o₁ sc) := h3
  rw [h_le_hyp_1842]
  exact convex_measure_prop_lem_32 (by linarith) (by linarith) h4

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244
