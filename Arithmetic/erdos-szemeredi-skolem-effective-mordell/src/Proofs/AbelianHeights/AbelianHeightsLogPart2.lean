module
public import Proofs.WittSubspace.AbelianHeightsMvpolyPoly220
public import Proofs.WittSubspace.AbelianHeightsValue2

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial NumberField Height Module WittSubspaceNs254

private lemma abelian_heights_prop_of_log_exp_lem (𝒞 : Cone) {L L' : Type} [Field L] [Field L'] [NumberField L']
    [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L') {s₀ : L} {H B PolynomialRingsNs2010 : ℝ}
    (hB : 0 ≤ B) (hLc : 0 ≤ PolynomialRingsNs2010) (hH : B < H) {N : ℕ} (val_fld_4070 : 0 < N) (hN1 : Real.exp H ≤ N)
    (hN2 : (N : ℝ) ≤ Real.exp (H + 1)) (hint : ∀ a, IsIntegral ℤ (s₀ * t a))
    (h_step_hyp_10920 : ∀ j, IsIntegral ℤ (algebraMap L L' s₀ ^ 𝒞.wt j * y j))
    (h_step_hyp_48842 : ∀ φ : L →+* ℂ, ∃ a, H - B ≤ Real.log ‖φ (s₀ * t a)‖ ∧
      ∀ a', Real.log ‖φ (s₀ * t a')‖ ≤ H + B)
    (hy : ∀ (φ : L' →+* ℂ) j, ‖φ (y j)‖ ≤
      Real.exp PolynomialRingsNs2010 * (⨆ a, ‖φ (algebraMap L L' (t a))‖) ^ 𝒞.wt j) :
    (∀ v, IsIntegral ℤ (𝒞.wittPolyDef s₀ t y v)) ∧
    (∀ (φ : L' →+* ℂ) v, ‖φ (𝒞.wittPolyDef s₀ t y v)‖ ≤
      Real.exp (PolynomialRingsNs2010 + (H + B) * (1 + ∑ j, (𝒞.wt j : ℝ)))) ∧
    (∀ v, 𝒞.wittPolyDef (s₀ / N) t y v = 𝒞.wittPolyDef s₀ t y v / (N : L') ^ 𝒞.mvpolyPolyIdealDef v) ∧
    (∀ φ : L' →+* ℂ, (∃ a, Real.exp (-(B + 1)) ≤ ‖φ (𝒞.wittPolyDef (s₀ / N) t y (Sum.inl a))‖) ∧
      ∀ v, ‖φ (𝒞.wittPolyDef (s₀ / N) t y v)‖ ≤ Real.exp (PolynomialRingsNs2010 + B * (1 + ∑ j, (𝒞.wt j : ℝ)))) ∧
    ∀ v, logHeight₁ (𝒞.wittPolyDef (s₀ / N) t y v) ≤
      finrank ℚ L' * (PolynomialRingsNs2010 + (H + B) * (1 + ∑ j, (𝒞.wt j : ℝ)) +
        (1 + ∑ j, (𝒞.wt j : ℝ)) * (H + 1)) := by
  classical
  have h_le_hyp_3870 : 0 ≤ H + B := by linarith
  have h_ne_zero_hyp_1684 : (0 : ℝ) < N := by exact_mod_cast val_fld_4070
  have hw0 : (0 : ℝ) ≤ ∑ j, (𝒞.wt j : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have mvpoly_poly_ideal_exists_lem_42 : ∀ (φ : L' →+* ℂ) a, ‖φ (algebraMap L L' (s₀ * t a))‖ ≤ Real.exp (H + B) := by
    intro φ a
    obtain ⟨-, _, h⟩ := h_step_hyp_48842 (φ.comp (algebraMap L L'))
    exact log_exp_norm_le_lem_2 (h a)
  have hxt : ∀ (φ : L' →+* ℂ) v,
      ‖φ (𝒞.wittPolyDef s₀ t y v)‖ ≤ Real.exp (PolynomialRingsNs2010 + (H + B) * 𝒞.mvpolyPolyIdealDef v) := by
    intro φ v
    rcases v with a | j
    · simp only [Cone.wittPolyDef, Sum.elim_inl, Cone.mvpolyPolyIdealDef, Nat.cast_one, mul_one]
      exact (mvpoly_poly_ideal_exists_lem_42 φ a).trans (Real.exp_le_exp.mpr (by linarith))
    · simp only [Cone.wittPolyDef, Sum.elim_inr, Cone.mvpolyPolyIdealDef, map_mul, map_pow, norm_mul,
        norm_pow]
      have h_norm_le_hyp_82 : 0 ≤ ⨆ a, ‖φ (algebraMap L L' (t a))‖ :=
        Real.iSup_nonneg fun _ => norm_nonneg _
      have hsup : ‖φ (algebraMap L L' s₀)‖ * (⨆ a, ‖φ (algebraMap L L' (t a))‖) ≤
          Real.exp (H + B) := by
        rw [Real.mul_iSup_of_nonneg (norm_nonneg _)]
        refine Real.iSup_le (fun a => ?_) (Real.exp_pos _).le
        have := mvpoly_poly_ideal_exists_lem_42 φ a
        rwa [map_mul, map_mul, norm_mul] at this
      calc ‖φ (algebraMap L L' s₀)‖ ^ 𝒞.wt j * ‖φ (y j)‖
          ≤ ‖φ (algebraMap L L' s₀)‖ ^ 𝒞.wt j *
              (Real.exp PolynomialRingsNs2010 * (⨆ a, ‖φ (algebraMap L L' (t a))‖) ^ 𝒞.wt j) :=
            mul_le_mul_of_nonneg_left (hy φ j) (by positivity)
        _ = Real.exp PolynomialRingsNs2010 *
              (‖φ (algebraMap L L' s₀)‖ * ⨆ a, ‖φ (algebraMap L L' (t a))‖) ^ 𝒞.wt j := by
            ring
        _ ≤ Real.exp PolynomialRingsNs2010 * Real.exp (H + B) ^ 𝒞.wt j := by
            gcongr
        _ = Real.exp (PolynomialRingsNs2010 + (H + B) * 𝒞.wt j) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            congr 1
            ring
  have log_height_le_lem_26 : ∀ v, 𝒞.wittPolyDef (s₀ / N) t y v =
      𝒞.wittPolyDef s₀ t y v / (N : L') ^ 𝒞.mvpolyPolyIdealDef v := by
    rintro (a | j)
    · simp only [Cone.wittPolyDef, Sum.elim_inl, Cone.mvpolyPolyIdealDef, pow_one, map_mul, map_div₀,
        map_natCast]
      ring
    · simp only [Cone.wittPolyDef, Sum.elim_inr, Cone.mvpolyPolyIdealDef, map_div₀, map_natCast, div_pow]
      ring
  have h_exp_hyp_102 : ∀ v, Real.exp (H * 𝒞.mvpolyPolyIdealDef v) ≤ (N : ℝ) ^ 𝒞.mvpolyPolyIdealDef v := by
    intro v
    rw [mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hN1 _
  have h_step_hyp_24654 : ∀ (φ : L' →+* ℂ) v,
      ‖φ (𝒞.wittPolyDef s₀ t y v)‖ ≤ Real.exp (PolynomialRingsNs2010 + (H + B) * (1 + ∑ j, (𝒞.wt j : ℝ))) := by
    intro φ v
    refine (hxt φ v).trans (Real.exp_le_exp.mpr ?_)
    have := sum_le_lem_242 𝒞 v
    nlinarith
  have h_step_hyp_32044 : ∀ v, IsIntegral ℤ (𝒞.wittPolyDef s₀ t y v) := by
    rintro (a | j)
    · simp only [Cone.wittPolyDef, Sum.elim_inl]
      exact (hint a).map (algebraMap L L').toIntAlgHom
    · simpa [Cone.wittPolyDef] using h_step_hyp_10920 j
  refine ⟨h_step_hyp_32044, h_step_hyp_24654, log_height_le_lem_26, fun φ => ⟨?_, fun v => ?_⟩, fun v => ?_⟩
  · obtain ⟨a, ha, -⟩ := h_step_hyp_48842 (φ.comp (algebraMap L L'))
    refine ⟨a, ?_⟩
    rw [log_height_le_lem_26]
    simp only [Cone.wittPolyDef, Sum.elim_inl, Cone.mvpolyPolyIdealDef, pow_one, map_div₀, map_natCast,
      norm_div, Complex.norm_natCast]
    have h1 : Real.exp (H - B) ≤ ‖φ (algebraMap L L' (s₀ * t a))‖ :=
      exp_norm_le_of_log_lem (by linarith) ha
    rw [le_div_iff₀ h_ne_zero_hyp_1684]
    calc Real.exp (-(B + 1)) * N ≤ Real.exp (-(B + 1)) * Real.exp (H + 1) := by gcongr
      _ = Real.exp (H - B) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := h1
  · rw [log_height_le_lem_26, map_div₀, map_pow, map_natCast, norm_div, norm_pow, Complex.norm_natCast,
      div_le_iff₀ (by positivity)]
    calc ‖φ (𝒞.wittPolyDef s₀ t y v)‖ ≤ Real.exp (PolynomialRingsNs2010 + (H + B) * 𝒞.mvpolyPolyIdealDef v) := hxt φ v
      _ = Real.exp (PolynomialRingsNs2010 + B * 𝒞.mvpolyPolyIdealDef v) * Real.exp (H * 𝒞.mvpolyPolyIdealDef v) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (PolynomialRingsNs2010 + B * (1 + ∑ j, (𝒞.wt j : ℝ))) * (N : ℝ) ^ 𝒞.mvpolyPolyIdealDef v := by
          gcongr
          · exact sum_le_lem_242 𝒞 v
          · exact h_exp_hyp_102 v
  · rw [log_height_le_lem_26, div_eq_mul_inv]
    have h_log_le_hyp_632 : Real.log N ≤ H + 1 := by
      rw [Real.log_le_iff_le_exp h_ne_zero_hyp_1684]
      exact hN2
    have h_log_le_hyp_270 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast val_fld_4070)
    have hW := sum_le_lem_242 𝒞 v
    have h1 := log_height_finrank_le_of_exp_norm_lem (h_step_hyp_32044 v)
      (by positivity : (0 : ℝ) ≤ PolynomialRingsNs2010 + (H + B) * (1 + ∑ j, (𝒞.wt j : ℝ))) (h_step_hyp_24654 · v)
    have h2 : logHeight₁ (((N : L') ^ 𝒞.mvpolyPolyIdealDef v)⁻¹) ≤
        (1 + ∑ j, (𝒞.wt j : ℝ)) * (finrank ℚ L' * (H + 1)) := by
      rw [logHeight₁_inv, logHeight₁_pow]
      have h3 := log_height_finrank_log_le_lem_42 (K := L') N val_fld_4070.ne'
      have hd : (0 : ℝ) ≤ finrank ℚ L' := Nat.cast_nonneg _
      have h4 : logHeight₁ (N : L') ≤ finrank ℚ L' * (H + 1) :=
        h3.trans (mul_le_mul_of_nonneg_left h_log_le_hyp_632 hd)
      exact mul_le_mul hW h4 (zero_le_logHeight₁ _) (by linarith)
    calc logHeight₁ (𝒞.wittPolyDef s₀ t y v * ((N : L') ^ 𝒞.mvpolyPolyIdealDef v)⁻¹)
        ≤ logHeight₁ (𝒞.wittPolyDef s₀ t y v) + logHeight₁ (((N : L') ^ 𝒞.mvpolyPolyIdealDef v)⁻¹) :=
          logHeight₁_mul_le _ _
      _ ≤ _ := by nlinarith

private lemma abelian_heights_prop_lem_560 {FP IsFinrankExistsPred178 IsMvpolyPolyIdealEqZeroPred12 coreArithmeticDef_1042 MatrixLinearNs1232 : ℕ → ℕ} (h_step_hyp_12104 : IsLogHeightDiscrFinrankExistsPred6 FP)
    (h_step_hyp_48964 : IsLogHeightDiscrFinrankExistsPred18 IsFinrankExistsPred178) (h_step_hyp_45158 : IsLogHeightFinrankExpExistsPred2 IsMvpolyPolyIdealEqZeroPred12)
    (prop_fld_480 : IsExpNormEqZeroPred coreArithmeticDef_1042) (h_finite_hyp_38 : IsLogHeightDiscrFinrankEqZeroPred MatrixLinearNs1232)
    (𝒞 : Cone) (N g d K : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A) (hs : 𝒞.AbelianHeightsNs38 N) (hg : g ≤ N)
    (hd : d ≤ N) (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L') (h_step_hyp_58940 : 𝒞.IsAbelianHeightsPropPred26 d (K : ℝ) a₀ α t y) :
    ∃ D : CoreArithmeticNs3828 𝒞 L L', D.IsSumNeZeroPred2 g t y ∧
      D.IsExpNormExistsPred14 (logCardSuppDef 𝒞 (FP N) (IsFinrankExistsPred178 N) (IsMvpolyPolyIdealEqZeroPred12 N) (coreArithmeticDef_1042 N) (MatrixLinearNs1232 N) d K) t y ∧
      logHeight ![(1 : L'), D.val_fld_3814] / finrank ℚ L' ≤
        logCardSuppDef 𝒞 (FP N) (IsFinrankExistsPred178 N) (IsMvpolyPolyIdealEqZeroPred12 N) (coreArithmeticDef_1042 N) (MatrixLinearNs1232 N) d K * (logHeightFinrankDef_4 t + 1) ∧
      logHeight ![(1 : L), D.mvpolyPolyDef_720] / finrank ℚ L ≤
        logCardSuppDef 𝒞 (FP N) (IsFinrankExistsPred178 N) (IsMvpolyPolyIdealEqZeroPred12 N) (coreArithmeticDef_1042 N) (MatrixLinearNs1232 N) d K * (logHeightFinrankDef_4 t + 1) ∧
      (∀ v, logHeight ![(1 : L'), D.core_arithmetic_nonempty_lem t y v] / finrank ℚ L' ≤
        logCardSuppDef 𝒞 (FP N) (IsFinrankExistsPred178 N) (IsMvpolyPolyIdealEqZeroPred12 N) (coreArithmeticDef_1042 N) (MatrixLinearNs1232 N) d K * (logHeightFinrankDef_4 t + 1)) ∧
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤
        logCardSuppDef 𝒞 (FP N) (IsFinrankExistsPred178 N) (IsMvpolyPolyIdealEqZeroPred12 N) (coreArithmeticDef_1042 N) (MatrixLinearNs1232 N) d K * (logHeightFinrankDef_4 t + 1) ∧
      ∀ f, logHeight ![(1 : L'), D.A f] / finrank ℚ L' ≤
        logCardSuppDef 𝒞 (FP N) (IsFinrankExistsPred178 N) (IsMvpolyPolyIdealEqZeroPred12 N) (coreArithmeticDef_1042 N) (MatrixLinearNs1232 N) d K * (logHeightFinrankDef_4 t + 1) := by
  obtain ⟨_, _, _, _, _, _, h_le_hyp_7372, _, h_nat_deg_lt_hyp_10, _⟩ := id hs
  have h_le_hyp_1434 := h_step_hyp_12104 N d hd
  have hCB := h_step_hyp_48964 N d 𝒞.θ hd h_le_hyp_7372
  have h_eq_hyp_64 := h_step_hyp_48964 N d 𝒞.Φ hd h_nat_deg_lt_hyp_10
  have h_eq_hyp_8466 := h_step_hyp_45158 N d g 𝒞.Φ hd hg h_nat_deg_lt_hyp_10
  have val_fld_4704 := prop_fld_480 𝒞 N hs
  have hCD := h_finite_hyp_38 𝒞 N d hs hd
  generalize h_step_hyp_300 : ((FP N : ℕ) : ℝ) = CP at h_le_hyp_1434
  generalize h_step_hyp_22438 : ((IsFinrankExistsPred178 N : ℕ) : ℝ) = CoreArithmeticNs2008 at hCB
  generalize h_step_hyp_13904 : ((IsFinrankExistsPred178 N : ℕ) : ℝ) = h_step_hyp_50068 at h_eq_hyp_64
  generalize h_step_hyp_38798 : ((IsMvpolyPolyIdealEqZeroPred12 N : ℕ) : ℝ) = IsDiffExistsPred4 at h_eq_hyp_8466
  generalize h_step_hyp_7226 : ((coreArithmeticDef_1042 N : ℕ) : ℝ) = CoreArithmeticNs2082 at val_fld_4704
  generalize h_step_hyp_58490 : ((MatrixLinearNs1232 N : ℕ) : ℝ) = MatrixLinearNs1104 at hCD
  obtain ⟨P, h_step_hyp_50862⟩ : ∃ P : ℝ, P = |CP| := ⟨_, rfl⟩
  obtain ⟨B, h_step_hyp_21066⟩ : ∃ B : ℝ, B = |CoreArithmeticNs2008| := ⟨_, rfl⟩
  obtain ⟨B', h_step_hyp_10286⟩ : ∃ B' : ℝ, B' = |h_step_hyp_50068| := ⟨_, rfl⟩
  obtain ⟨Z, h_step_hyp_32496⟩ : ∃ Z : ℝ, Z = |IsDiffExistsPred4| := ⟨_, rfl⟩
  obtain ⟨PolynomialRingsNs2010, h_step_hyp_56794⟩ : ∃ PolynomialRingsNs2010 : ℝ, PolynomialRingsNs2010 = |CoreArithmeticNs2082| := ⟨_, rfl⟩
  obtain ⟨CoreArithmeticNs1616, h_step_hyp_32952⟩ : ∃ CoreArithmeticNs1616 : ℝ, CoreArithmeticNs1616 = 1 + ∑ j, (𝒞.wt j : ℝ) := ⟨_, rfl⟩
  obtain ⟨k, h_step_hyp_5224⟩ : ∃ k : ℝ, k = (𝒞.k₁ : ℝ) := ⟨_, rfl⟩
  obtain ⟨core_arithmetic_mem_lem_1062, h_step_hyp_47342⟩ : ∃ core_arithmetic_mem_lem_1062 : ℝ, core_arithmetic_mem_lem_1062 = ∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| :=
    ⟨_, rfl⟩
  obtain ⟨val_fld_826, h_step_hyp_24166⟩ : ∃ val_fld_826 : ℕ, val_fld_826 = ∑ f, (𝒞.W f).totalDegree := ⟨_, rfl⟩
  obtain ⟨CoreArithmeticNs2664, h_step_hyp_25620⟩ : ∃ CoreArithmeticNs2664 : ℝ, CoreArithmeticNs2664 = PolynomialRingsNs2010 + B * CoreArithmeticNs1616 := ⟨_, rfl⟩
  obtain ⟨CoreArithmeticNs1612, h_step_hyp_19698⟩ : ∃ CoreArithmeticNs1612 : ℝ, CoreArithmeticNs1612 = Real.log (core_arithmetic_mem_lem_1062 + 1) + CoreArithmeticNs2664 * val_fld_826 := ⟨_, rfl⟩
  obtain ⟨Δ, h_step_hyp_61278⟩ : ∃ Δ : ℝ, Δ = d * (|(K : ℝ)| + |MatrixLinearNs1104|) := ⟨_, rfl⟩
  obtain ⟨C₁, h_step_hyp_35406⟩ : ∃ C₁ : ℝ, C₁ = (P + B + 1) * (Δ + d + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨C₂, h_step_hyp_61756⟩ : ∃ C₂ : ℝ, C₂ = B' * (d * (C₁ * k + k + CoreArithmeticNs1612) + Δ + 1) + B' + 1 :=
    ⟨_, rfl⟩
  have hP0 : 0 ≤ P := h_step_hyp_50862 ▸ abs_nonneg _
  have hB0 : 0 ≤ B := h_step_hyp_21066 ▸ abs_nonneg _
  have h_le_hyp_490 : 0 ≤ B' := h_step_hyp_10286 ▸ abs_nonneg _
  have h_diff_hyp : 0 ≤ Z := h_step_hyp_32496 ▸ abs_nonneg _
  have h_le_hyp_9404 : 0 ≤ PolynomialRingsNs2010 := h_step_hyp_56794 ▸ abs_nonneg _
  have val_fld_3716 : 1 ≤ CoreArithmeticNs1616 := by
    have : (0 : ℝ) ≤ ∑ j, (𝒞.wt j : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    rw [h_step_hyp_32952]; linarith
  have core_arithmetic_exists_lem_758 : 0 ≤ k := h_step_hyp_5224 ▸ Nat.cast_nonneg _
  have h_sum_le_hyp_104 : 0 ≤ core_arithmetic_mem_lem_1062 :=
    h_step_hyp_47342 ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h_le_hyp_13628 : 0 ≤ CoreArithmeticNs2664 := by rw [h_step_hyp_25620]; positivity
  have h_le_hyp_12774 : 0 ≤ CoreArithmeticNs1612 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ core_arithmetic_mem_lem_1062 + 1 by linarith)
    rw [h_step_hyp_19698]; positivity
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h_le_hyp_10234 : 0 ≤ Δ := by rw [h_step_hyp_61278]; positivity
  have hC₁ : P + B + 2 ≤ C₁ := by
    have : (P + B + 1) * 1 ≤ (P + B + 1) * (Δ + d + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [h_step_hyp_35406]; linarith
  have hC₂ : B' + 1 ≤ C₂ := by
    have : 0 ≤ B' * (d * (C₁ * k + k + CoreArithmeticNs1612) + Δ + 1) := by
      have : 0 ≤ C₁ * k := mul_nonneg (by linarith) core_arithmetic_exists_lem_758
      positivity
    rw [h_step_hyp_61756]; linarith
  obtain ⟨C, h_step_hyp_33144⟩ : ∃ C : ℝ, C = (P + 1) + (CoreArithmeticNs2664 + B + 1) + (B' + 1) + Z * (B' + 2) +
    (2 * C₁ + P + 1) + (CoreArithmeticNs2664 + CoreArithmeticNs1616 + 2 * CoreArithmeticNs1616 * C₁) + (2 * C₂ + B' + 1 + 2 * k * C₁ + 2 * k + CoreArithmeticNs1612) +
    Z * (Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) := ⟨_, rfl⟩
  have h_step_hyp_42240 : 0 ≤ Z * (B' + 2) := by positivity
  have h_le_hyp_776 : 0 ≤ Z * (Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) := by
    have : 0 ≤ C₂ := by linarith
    positivity
  have h_le_hyp_7960 : 0 ≤ 2 * CoreArithmeticNs1616 * C₁ := by
    have : 0 ≤ C₁ := by linarith
    positivity
  have det_ne_zero_fld : 0 ≤ 2 * k * C₁ := by
    have : 0 ≤ C₁ := by linarith
    positivity
  have h_le_hyp_15034 : P + 1 ≤ C ∧ CoreArithmeticNs2664 + B + 1 ≤ C ∧ B' + 1 ≤ C ∧ Z * (B' + 2) ≤ C ∧
      2 * C₁ + P + 1 ≤ C ∧ CoreArithmeticNs2664 + CoreArithmeticNs1616 + 2 * CoreArithmeticNs1616 * C₁ ≤ C ∧
      2 * C₂ + B' + 1 + 2 * k * C₁ + 2 * k + CoreArithmeticNs1612 ≤ C ∧
      Z * (Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) ≤ C := by
    have h_le_hyp_3296 : 0 ≤ C₁ := by linarith only [hC₁, hP0, hB0]
    have h_le_hyp_9922 : 0 ≤ C₂ := by linarith only [hC₂, h_le_hyp_490]
    rw [h_step_hyp_33144]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith only [hP0, hB0, h_le_hyp_490, h_step_hyp_42240, h_le_hyp_776, h_le_hyp_3296, h_le_hyp_9922, h_le_hyp_7960, det_ne_zero_fld, h_le_hyp_13628, h_le_hyp_12774, val_fld_3716, core_arithmetic_exists_lem_758]
  obtain ⟨h_step_hyp_34680, h_step_hyp_27844, h_step_hyp_39512, h_step_hyp_20348, h_step_hyp_3598, h_step_hyp_34656, h_step_hyp_55322, hCA⟩ := h_le_hyp_15034
  have h_le_hyp_10592 : CP ≤ P := h_step_hyp_50862 ▸ le_abs_self CP
  have h_le_hyp_1194 : CoreArithmeticNs2008 ≤ B := h_step_hyp_21066 ▸ le_abs_self CoreArithmeticNs2008
  have h_le_hyp_7860 : h_step_hyp_50068 ≤ B' := h_step_hyp_10286 ▸ le_abs_self h_step_hyp_50068
  have h_le_hyp_2252 : CoreArithmeticNs2082 ≤ PolynomialRingsNs2010 := h_step_hyp_56794 ▸ le_abs_self CoreArithmeticNs2082
  have h_step_hyp_17180 : PolynomialRingsNs2010 + B * (1 + ∑ j, (𝒞.wt j : ℝ)) = CoreArithmeticNs2664 := by rw [h_step_hyp_25620, h_step_hyp_32952]
  have h_step_hyp_50554 : C = logCardSuppDef 𝒞 (FP N) (IsFinrankExistsPred178 N) (IsMvpolyPolyIdealEqZeroPred12 N) (coreArithmeticDef_1042 N) (MatrixLinearNs1232 N) d K := by
    subst h_step_hyp_33144 h_step_hyp_61756 h_step_hyp_35406 h_step_hyp_19698 h_step_hyp_25620 h_step_hyp_61278 h_step_hyp_50862 h_step_hyp_21066 h_step_hyp_10286 h_step_hyp_32496 h_step_hyp_56794 h_step_hyp_32952 h_step_hyp_5224
      h_step_hyp_47342 h_step_hyp_24166 h_step_hyp_300 h_step_hyp_22438 h_step_hyp_13904 h_step_hyp_38798 h_step_hyp_7226 h_step_hyp_58490
    simp only [logCardSuppDef, value_2, Nat.abs_cast]
  rw [← h_step_hyp_50554]
  obtain ⟨IsPolyCoeffNatDegLePred6, hgen, hrel, -, matrix_linear_exists_lem_1318, ⟨f₀, hf₀⟩, hdisc⟩ := h_step_hyp_58940
  have h_finrank_le_hyp_96 : (1 : ℝ) ≤ finrank ℚ L := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ L)
  have h_finrank_le_hyp_108 : (1 : ℝ) ≤ finrank ℚ L' := by
    exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ L')
  have h_finrank_le_hyp_154 : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast IsPolyCoeffNatDegLePred6
  have h_lt_hyp_1466 : 0 ≤ logHeightFinrankDef_4 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨T, h_step_hyp_60652⟩ : ∃ T : ℝ, T = logHeightFinrankDef_4 t + 1 := ⟨_, rfl⟩
  rw [← h_step_hyp_60652]
  rw [← h_step_hyp_60652] at hdisc
  have val_fld_5822 : 1 ≤ T := by linarith only [h_lt_hyp_1466, h_step_hyp_60652]
  have h_eq_hyp_7622 : logHeight t + finrank ℚ L = finrank ℚ L * T := by
    rw [h_step_hyp_60652, logHeightFinrankDef_4]
    field_simp
  obtain ⟨h_finrank_le_hyp_44, hDL, h_step_hyp_49894⟩ := discr_finrank_log_le_lem_8 IsPolyCoeffNatDegLePred6 val_fld_5822 h_eq_hyp_7622 hdisc (hCD L L' IsPolyCoeffNatDegLePred6 t y hgen hrel)
  rw [← h_step_hyp_61278] at hDL h_step_hyp_49894
  have h_finrank_le_hyp_4 : (finrank ℚ L : ℝ) ≤ d := by exact_mod_cast h_finrank_le_hyp_44
  have h_log_height_le_hyp_14 : logHeight t ≤ d * T := by
    have := mul_le_mul_of_nonneg_right h_finrank_le_hyp_4 (by linarith only [val_fld_5822] : (0 : ℝ) ≤ T)
    linarith only [this, h_eq_hyp_7622, h_finrank_le_hyp_96]
  have h_log_abs_le_hyp_2 : 0 ≤ Real.log |(discr L : ℝ)| := Real.log_nonneg (by
    have := NumberField.discr_ne_zero L
    exact_mod_cast Int.one_le_abs this)
  have h_log_abs_le_hyp_10 : 0 ≤ Real.log |(discr L' : ℝ)| := Real.log_nonneg (by
    have := NumberField.discr_ne_zero L'
    exact_mod_cast Int.one_le_abs this)
  obtain ⟨H, h_step_hyp_47006⟩ : ∃ H : ℝ, H = C₁ * T := ⟨_, rfl⟩
  have h_le_hyp_5638 : C₁ ≤ H := by
    have := mul_le_mul_of_nonneg_left val_fld_5822 (show 0 ≤ C₁ by linarith only [hC₁, hP0, hB0])
    rw [h_step_hyp_47006]; linarith only [this]
  have h_le_hyp_12056 : P + B + 2 ≤ H := hC₁.trans h_le_hyp_5638
  have h_ne_zero_hyp_280 : 0 ≤ H := by linarith only [h_le_hyp_12056, hP0, hB0]
  have h_step_hyp_27652 : P * (Δ + 1) ≤ C₁ := by
    have : 0 ≤ P * d + (B + 1) * (Δ + d + 1) := by positivity
    rw [h_step_hyp_35406]; linarith only [this]
  have h_step_hyp_39268 : B * (d + Δ + 1) ≤ C₁ := by
    have : 0 ≤ (P + 1) * (Δ + d + 1) := by positivity
    rw [h_step_hyp_35406]; linarith only [this]
  have h_step_hyp_1404 : ∀ D : ℝ, 0 ≤ D → D ≤ Δ * T → CP * (D + 1) ≤ H := by
    intro D hD0 hD
    calc CP * (D + 1) ≤ P * (D + 1) := mul_le_mul_of_nonneg_right h_le_hyp_10592 (by linarith only [hD0])
      _ ≤ P * ((Δ + 1) * T) := mul_le_mul_of_nonneg_left (by linarith only [hD, val_fld_5822]) hP0
      _ = (P * (Δ + 1)) * T := by ring
      _ ≤ C₁ * T := mul_le_mul_of_nonneg_right h_step_hyp_27652 (by linarith only [val_fld_5822])
      _ = H := h_step_hyp_47006.symm
  have h_step_hyp_14418 : CoreArithmeticNs2008 * (logHeight t + Real.log |(discr L : ℝ)| + 1) ≤ H := by
    have h0 : 0 ≤ logHeight t + Real.log |(discr L : ℝ)| + 1 := by
      have := logHeight_nonneg t; linarith only [this, h_log_abs_le_hyp_2]
    calc CoreArithmeticNs2008 * (logHeight t + Real.log |(discr L : ℝ)| + 1)
        ≤ B * (logHeight t + Real.log |(discr L : ℝ)| + 1) :=
          mul_le_mul_of_nonneg_right h_le_hyp_1194 h0
      _ ≤ B * ((d + Δ + 1) * T) := mul_le_mul_of_nonneg_left (by linarith only [h_log_height_le_hyp_14, hDL, val_fld_5822]) hB0
      _ = (B * (d + Δ + 1)) * T := by ring
      _ ≤ C₁ * T := mul_le_mul_of_nonneg_right h_step_hyp_39268 (by linarith only [val_fld_5822])
      _ = H := h_step_hyp_47006.symm
  obtain ⟨N, val_fld_4070, hN1, hN2⟩ := exp_le_lem_54 h_ne_zero_hyp_280
  have h_ne_zero_hyp_354 : (N : L) ≠ 0 := Nat.cast_ne_zero.mpr val_fld_4070.ne'
  obtain ⟨θ, h_step_hyp_26250, h_le_hyp_10488, h_step_hyp_16452, h_step_hyp_19684⟩ := h_le_hyp_1434 L h_finrank_le_hyp_44 H (h_step_hyp_1404 _ h_log_abs_le_hyp_2 hDL)
  obtain ⟨θ', h_step_hyp_51298, h_step_hyp_56266, h_step_hyp_3050, h_step_hyp_50354⟩ := h_le_hyp_1434 L' IsPolyCoeffNatDegLePred6 H (h_step_hyp_1404 _ h_log_abs_le_hyp_10 h_step_hyp_49894)
  have h_lt_hyp_272 : CP < H := by linarith only [h_le_hyp_10592, h_le_hyp_12056, hB0]
  obtain ⟨h_step_hyp_32672, core_arithmetic_eq_lem_20200, h_step_hyp_23946, h_step_hyp_22522⟩ := norm_eq_of_log_height_finrank_lem θ h_step_hyp_26250 h_lt_hyp_272 h_le_hyp_10488 h_step_hyp_16452 h_step_hyp_19684 val_fld_4070 hN1 hN2
  obtain ⟨h_step_hyp_24898, h_step_hyp_29128, h_step_hyp_20904, h_step_hyp_9768⟩ :=
    norm_eq_of_log_height_finrank_lem θ' h_step_hyp_51298 h_lt_hyp_272 h_step_hyp_56266 h_step_hyp_3050 h_step_hyp_50354 val_fld_4070 hN1 hN2
  have htne : t ≠ 0 := fun h => matrix_linear_exists_lem_1318 (by rw [h]; rfl)
  obtain ⟨s₀, hs₀, hint, h_step_hyp_48842⟩ := hCB L h_finrank_le_hyp_44 t htne H h_step_hyp_14418
  obtain ⟨h_step_hyp_10920, hy⟩ := val_fld_4704 L L' t y hrel
  have h_step_hyp_11822 : ∀ φ : L →+* ℂ, ∃ a, H - B ≤ Real.log ‖φ (s₀ * t a)‖ ∧
      ∀ a', Real.log ‖φ (s₀ * t a')‖ ≤ H + B := by
    intro φ
    obtain ⟨a, h1, h2⟩ := h_step_hyp_48842 φ
    exact ⟨a, by linarith only [h1, h_le_hyp_1194], fun a' => (h2 a').trans (by linarith only [h_le_hyp_1194])⟩
  have hy' : ∀ (φ : L' →+* ℂ) j, ‖φ (y j)‖ ≤
      Real.exp PolynomialRingsNs2010 * (⨆ a, ‖φ (algebraMap L L' (t a))‖) ^ 𝒞.wt j := fun φ j =>
    (hy φ j).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h_le_hyp_2252)
      (pow_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _) _))
  have h_lt_hyp_1598 : B < H := by linarith only [h_le_hyp_12056, hP0]
  obtain ⟨h_step_hyp_17710, h_step_hyp_38030, -, hxb, hxh⟩ :=
    abelian_heights_prop_of_log_exp_lem 𝒞 t y hB0 h_le_hyp_9404 h_lt_hyp_1598 val_fld_4070 hN1 hN2 hint (h_step_hyp_10920 s₀ hint) h_step_hyp_11822 hy'
  rw [h_step_hyp_17180] at hxb
  rw [← h_step_hyp_32952] at hxh
  have h_ne_zero_hyp_106 : (N : L') ≠ 0 := Nat.cast_ne_zero.mpr val_fld_4070.ne'
  obtain ⟨u, h_step_hyp_42056⟩ : ∃ u : 𝒞.Φ → L',
      u = fun f => aeval (𝒞.wittPolyDef (s₀ / N) t y) (𝒞.W f) := ⟨_, rfl⟩
  have hW : ∀ f, aeval (𝒞.wittPolyDef s₀ t y) (𝒞.W f) =
      (N : L') ^ 𝒞.k₁ * aeval (𝒞.wittPolyDef (s₀ / N) t y) (𝒞.W f) := by
    intro f
    simp only [witt_subspace_eq_lem_3406, map_div₀, map_natCast, div_pow]
    field_simp
  have combinatoricsGraphDef_132 : ∀ (φ : L' →+* ℂ) f, ‖φ (aeval (𝒞.wittPolyDef (s₀ / N) t y) (𝒞.W f))‖ ≤
      Real.exp CoreArithmeticNs1612 := fun φ f => by
    have := log_exp_le_of_norm_lem_10 𝒞 φ _ h_le_hyp_13628 (hxb φ).2 f
    rwa [← h_step_hyp_47342, ← h_step_hyp_24166, ← h_step_hyp_19698] at this
  obtain ⟨h_step_hyp_14616, h_step_hyp_59984⟩ := log_height_finrank_le_of_exp_norm_lem_6 𝒞 _ _ val_fld_4070 h_ne_zero_hyp_280 h_le_hyp_12774 hN2 h_step_hyp_17710 hW combinatoricsGraphDef_132
  rw [← h_step_hyp_5224] at h_step_hyp_14616 h_step_hyp_59984
  have h_log_height_hyp_38 : ∀ f, logHeight₁ (u f) ≤ finrank ℚ L' * (2 * k * (H + 1) + CoreArithmeticNs1612) := by
    rw [h_step_hyp_42056]; exact h_step_hyp_14616
  have hsN : algebraMap L L' (s₀ / N) ≠ 0 :=
    (map_ne_zero _).mpr (div_ne_zero hs₀ h_ne_zero_hyp_354)
  have h_ne_zero_hyp_446 : u ≠ 0 := by
    intro h
    have h' := congrFun h f₀
    simp only [h_step_hyp_42056, witt_subspace_eq_lem_3406, Pi.zero_apply] at h'
    exact mul_ne_zero (pow_ne_zero _ hsN) hf₀ h'
  have h_le_hyp_1004 : 0 ≤ k * (H + 1) + CoreArithmeticNs1612 := by positivity
  have h_log_height_le_hyp_22 : logHeight u ≤ d * ((C₁ * k + k + CoreArithmeticNs1612) * T) := by
    have h2 : k * (H + 1) + CoreArithmeticNs1612 ≤ (C₁ * k + k + CoreArithmeticNs1612) * T := by
      have a1 : k * 1 ≤ k * T := mul_le_mul_of_nonneg_left val_fld_5822 core_arithmetic_exists_lem_758
      have a2 : CoreArithmeticNs1612 * 1 ≤ CoreArithmeticNs1612 * T := mul_le_mul_of_nonneg_left val_fld_5822 h_le_hyp_12774
      rw [h_step_hyp_47006]; linarith only [a1, a2]
    rw [h_step_hyp_42056]
    exact h_step_hyp_59984.trans (mul_le_mul h_finrank_le_hyp_154 h2 h_le_hyp_1004 core_arithmetic_exists_lem_828)
  obtain ⟨H', h_step_hyp_9856⟩ : ∃ H' : ℝ, H' = C₂ * T := ⟨_, rfl⟩
  have h_le_hyp_2236 : C₂ ≤ H' := by
    have := mul_le_mul_of_nonneg_left val_fld_5822 (show 0 ≤ C₂ by linarith only [hC₂, h_le_hyp_490])
    rw [h_step_hyp_9856]; linarith only [this]
  have prop_fld_520 : 0 ≤ H' := by linarith only [h_le_hyp_2236, hC₂, h_le_hyp_490]
  have h_step_hyp_55492 : h_step_hyp_50068 * (logHeight u + Real.log |(discr L' : ℝ)| + 1) ≤ H' := by
    have h0 : 0 ≤ logHeight u + Real.log |(discr L' : ℝ)| + 1 := by
      have := logHeight_nonneg u; linarith only [this, h_log_abs_le_hyp_10]
    have core_arithmetic_prop_lem_2620 : logHeight u + Real.log |(discr L' : ℝ)| + 1 ≤
        (d * (C₁ * k + k + CoreArithmeticNs1612) + Δ + 1) * T := by linarith only [h_log_height_le_hyp_22, h_step_hyp_49894, val_fld_5822]
    calc h_step_hyp_50068 * (logHeight u + Real.log |(discr L' : ℝ)| + 1)
        ≤ B' * (logHeight u + Real.log |(discr L' : ℝ)| + 1) :=
          mul_le_mul_of_nonneg_right h_le_hyp_7860 h0
      _ ≤ B' * ((d * (C₁ * k + k + CoreArithmeticNs1612) + Δ + 1) * T) := mul_le_mul_of_nonneg_left core_arithmetic_prop_lem_2620 h_le_hyp_490
      _ = (B' * (d * (C₁ * k + k + CoreArithmeticNs1612) + Δ + 1)) * T := by ring
      _ ≤ C₂ * T := by
          have : B' * (d * (C₁ * k + k + CoreArithmeticNs1612) + Δ + 1) ≤ C₂ := by rw [h_step_hyp_61756]; linarith only [h_le_hyp_490]
          exact mul_le_mul_of_nonneg_right this (by linarith only [val_fld_5822])
      _ = H' := h_step_hyp_9856.symm
  obtain ⟨s', hs', hint', h_step_hyp_43086⟩ := h_eq_hyp_64 L' IsPolyCoeffNatDegLePred6 u h_ne_zero_hyp_446 H' h_step_hyp_55492
  have h_step_hyp_2770 : ∀ φ : L' →+* ℂ, ∃ f, H' - B' ≤ Real.log ‖φ (s' * u f)‖ ∧
      ∀ f', Real.log ‖φ (s' * u f')‖ ≤ H' + B' := by
    intro φ
    obtain ⟨f, h1, h2⟩ := h_step_hyp_43086 φ
    exact ⟨f, by linarith only [h1, h_le_hyp_7860], fun f' => (h2 f').trans (by linarith only [h_le_hyp_7860])⟩
  have h_lt_hyp_1168 : B' < H' := by linarith only [h_le_hyp_2236, hC₂]
  obtain ⟨N', h_step_hyp_43518, h_le_hyp_7014, h_le_hyp_12070⟩ := exp_le_lem_54 prop_fld_520
  obtain ⟨G, A, hG, hsum, hω, hA, h_step_hyp_59874, h_step_hyp_20170⟩ :=
    witt_subspace_prop_of_log_height_log_lem g u hs' h_le_hyp_490 h_lt_hyp_1168 h_step_hyp_43518 h_le_hyp_7014 h_le_hyp_12070 hint' h_step_hyp_2770 h_log_height_hyp_38 (h_eq_hyp_8466 L' IsPolyCoeffNatDegLePred6)
  rw [← h_step_hyp_32496] at hA h_step_hyp_20170
  have h_step_hyp_37700 : ∀ {X h n : ℝ}, X ≤ C * T → 0 < n → h ≤ n * X → h / n ≤ C * T := by
    intro X h n hX hn hh
    rw [div_le_iff₀ hn]
    calc h ≤ n * X := hh
      _ ≤ n * (C * T) := mul_le_mul_of_nonneg_left hX hn.le
      _ = C * T * n := by ring
  have h_finrank_lt_hyp_6 : (0 : ℝ) < finrank ℚ L := by linarith only [h_finrank_le_hyp_96]
  have h_finrank_lt_hyp : (0 : ℝ) < finrank ℚ L' := by linarith only [h_finrank_le_hyp_108]
  have h_le_hyp_12826 : 2 * H + CP + 1 ≤ C * T := by
    have a1 : (P + 1) * 1 ≤ (P + 1) * T := mul_le_mul_of_nonneg_left val_fld_5822 (by linarith only [hP0])
    have a2 : (2 * C₁ + P + 1) * T ≤ C * T :=
      mul_le_mul_of_nonneg_right h_step_hyp_3598 (by linarith only [val_fld_5822])
    rw [h_step_hyp_47006]; linarith only [a1, a2, h_le_hyp_10592]
  subst h_step_hyp_42056
  refine ⟨⟨(θ' : L') / N, (θ : L) / N, s₀ / N, G, A⟩,
    ⟨h_step_hyp_24898, h_step_hyp_32672, div_ne_zero hs₀ h_ne_zero_hyp_354, hG, hsum⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact fun φ => (h_step_hyp_29128 φ).trans (Real.exp_le_exp.mpr (by
      linarith only [h_step_hyp_34680, h_step_hyp_27844, h_step_hyp_39512, h_step_hyp_20348, h_le_hyp_10592, h_le_hyp_13628, hB0]))
  · exact fun φ ψ h => le_trans (Real.exp_le_exp.mpr (by
      linarith only [h_step_hyp_34680, h_step_hyp_27844, h_step_hyp_39512, h_step_hyp_20348, h_le_hyp_10592, h_le_hyp_13628, hB0])) (h_step_hyp_20904 φ ψ h)
  · exact fun φ => (core_arithmetic_eq_lem_20200 φ).trans (Real.exp_le_exp.mpr (by
      linarith only [h_step_hyp_34680, h_step_hyp_27844, h_step_hyp_39512, h_step_hyp_20348, h_le_hyp_10592, h_le_hyp_13628, hB0]))
  · exact fun φ ψ h => le_trans (Real.exp_le_exp.mpr (by
      linarith only [h_step_hyp_34680, h_step_hyp_27844, h_step_hyp_39512, h_step_hyp_20348, h_le_hyp_10592, h_le_hyp_13628, hB0])) (h_step_hyp_23946 φ ψ h)
  · intro φ
    obtain ⟨⟨a, ha⟩, core_arithmetic_eq_lem_15176⟩ := hxb φ
    refine ⟨⟨a, le_trans (Real.exp_le_exp.mpr (by
        linarith only [h_step_hyp_34680, h_step_hyp_27844, h_step_hyp_39512, h_step_hyp_20348, h_le_hyp_10592, h_le_hyp_13628, hB0])) ha⟩,
      fun v => (core_arithmetic_eq_lem_15176 v).trans (Real.exp_le_exp.mpr (by
          linarith only [h_step_hyp_34680, h_step_hyp_27844, h_step_hyp_39512, h_step_hyp_20348, h_le_hyp_10592, h_le_hyp_13628, hB0]))⟩
  · intro φ
    obtain ⟨⟨f, hf⟩, core_arithmetic_eq_lem_15176⟩ := hω φ
    refine ⟨⟨f, le_trans (Real.exp_le_exp.mpr (by
        linarith only [h_step_hyp_34680, h_step_hyp_27844, h_step_hyp_39512, h_step_hyp_20348, h_le_hyp_10592, h_le_hyp_13628, hB0])) hf⟩,
      fun f => (core_arithmetic_eq_lem_15176 f).trans (Real.exp_le_exp.mpr (by
          linarith only [h_step_hyp_34680, h_step_hyp_27844, h_step_hyp_39512, h_step_hyp_20348, h_le_hyp_10592, h_le_hyp_13628, hB0]))⟩
  · exact fun φ f => (hA φ f).trans (Real.exp_le_exp.mpr (by
      linarith only [h_step_hyp_34680, h_step_hyp_27844, h_step_hyp_39512, h_step_hyp_20348, h_le_hyp_10592, h_le_hyp_13628, hB0]))
  · exact h_step_hyp_37700 h_le_hyp_12826 h_finrank_lt_hyp h_step_hyp_9768
  · exact h_step_hyp_37700 h_le_hyp_12826 h_finrank_lt_hyp_6 h_step_hyp_22522
  · intro v
    rw [log_height_eq_lem_6]
    refine h_step_hyp_37700 ?_ h_finrank_lt_hyp (hxh v)
    have a1 : (CoreArithmeticNs2664 + CoreArithmeticNs1616) * 1 ≤ (CoreArithmeticNs2664 + CoreArithmeticNs1616) * T :=
      mul_le_mul_of_nonneg_left val_fld_5822 (by linarith only [h_le_hyp_13628, val_fld_3716])
    have a2 : (CoreArithmeticNs2664 + CoreArithmeticNs1616 + 2 * CoreArithmeticNs1616 * C₁) * T ≤ C * T :=
      mul_le_mul_of_nonneg_right h_step_hyp_34656 (by linarith only [val_fld_5822])
    rw [h_step_hyp_47006]; linarith only [a1, a2, h_step_hyp_25620]
  · refine h_step_hyp_37700 ?_ h_finrank_lt_hyp h_step_hyp_59874
    have a1 : (B' + 1 + 2 * k + CoreArithmeticNs1612) * 1 ≤ (B' + 1 + 2 * k + CoreArithmeticNs1612) * T :=
      mul_le_mul_of_nonneg_left val_fld_5822 (by linarith only [h_le_hyp_490, core_arithmetic_exists_lem_758, h_le_hyp_12774])
    have a2 : (2 * C₂ + B' + 1 + 2 * k * C₁ + 2 * k + CoreArithmeticNs1612) * T ≤ C * T :=
      mul_le_mul_of_nonneg_right h_step_hyp_55322 (by linarith only [val_fld_5822])
    rw [h_step_hyp_47006, h_step_hyp_9856]; linarith only [a1, a2]
  · intro f
    have hc0 : (0 : ℝ) ≤ Fintype.card 𝒞.Φ := Nat.cast_nonneg _
    have mvpoly_poly_eq_lem_1986 : (Fintype.card 𝒞.Φ : ℝ) * finrank ℚ L' * (B' + 1) ≤
        (Fintype.card 𝒞.Φ : ℝ) * finrank ℚ L' * ((B' + 1) * T) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith only [h_le_hyp_490]) val_fld_5822)
        (by positivity)
    have polynomial_rings_eq_lem_4406 : (finrank ℚ L' : ℝ) * (B' + 2) ≤ finrank ℚ L' * ((B' + 2) * T) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith only [h_le_hyp_490]) val_fld_5822)
        (by positivity)
    have polynomial_rings_eq_lem_3516 : Δ * T ≤ finrank ℚ L' * (Δ * T) := by
      have : 0 ≤ Δ * T := mul_nonneg h_le_hyp_10234 (by linarith only [val_fld_5822])
      exact le_mul_of_one_le_left this h_finrank_le_hyp_108
    have core_arithmetic_prop_lem_2620 : (Fintype.card 𝒞.Φ : ℝ) * (finrank ℚ L' * (2 * H' + B' + 1)) +
        Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 2) ≤
        finrank ℚ L' * ((Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) * T) := by
      rw [h_step_hyp_9856]; linarith only [mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, h_step_hyp_49894]
    refine h_step_hyp_37700 (X := Z * (Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) * T) ?_ h_finrank_lt_hyp ?_
    · exact mul_le_mul_of_nonneg_right hCA (by linarith only [val_fld_5822])
    · calc _ ≤ _ := h_step_hyp_20170 f
        _ ≤ Z * (finrank ℚ L' * ((Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) * T)) :=
          mul_le_mul_of_nonneg_left core_arithmetic_prop_lem_2620 h_diff_hyp
        _ = _ := by ring


theorem abelian_heights_eq_lem_2250 : IsWittSubspaceEqPred278 := by
  rintro ⟨FP, h_step_hyp_2718, h_step_hyp_12104⟩ ⟨IsFinrankExistsPred178, h_step_hyp_48518, h_step_hyp_48964⟩ ⟨IsMvpolyPolyIdealEqZeroPred12, h_step_hyp_19970, h_step_hyp_45158⟩ ⟨coreArithmeticDef_1042, h_step_hyp_50450, prop_fld_480⟩ ⟨MatrixLinearNs1232, h_step_hyp_52778, h_finite_hyp_38⟩
  refine ⟨bound FP IsFinrankExistsPred178 IsMvpolyPolyIdealEqZeroPred12 coreArithmeticDef_1042 MatrixLinearNs1232, computable_prop_lem_98 h_step_hyp_2718 h_step_hyp_48518 h_step_hyp_19970 h_step_hyp_50450 h_step_hyp_52778, ?_⟩
  intro 𝒞 N g d K a₀ α hs hg hd hK L L' _ _ _ _ _ t y h_step_hyp_58940
  obtain ⟨D, core_arithmetic_eq_lem_15176, hb, h₁, h₂, h₃, h₄, h₅⟩ :=
    abelian_heights_prop_lem_560 h_step_hyp_12104 h_step_hyp_48964 h_step_hyp_45158 prop_fld_480 h_finite_hyp_38 𝒞 N g d K a₀ α hs hg hd L L' t y h_step_hyp_58940
  have hC : logCardSuppDef 𝒞 (FP N) (IsFinrankExistsPred178 N) (IsMvpolyPolyIdealEqZeroPred12 N) (coreArithmeticDef_1042 N) (MatrixLinearNs1232 N) d K ≤
      bound FP IsFinrankExistsPred178 IsMvpolyPolyIdealEqZeroPred12 coreArithmeticDef_1042 MatrixLinearNs1232 N := witt_subspace_le_lem_606 hs hd hK
  have hT : 0 ≤ logHeightFinrankDef_4 t + 1 := by
    have : 0 ≤ logHeightFinrankDef_4 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
    linarith
  have hm : ∀ {x : ℝ}, x ≤ logCardSuppDef 𝒞 (FP N) (IsFinrankExistsPred178 N) (IsMvpolyPolyIdealEqZeroPred12 N) (coreArithmeticDef_1042 N) (MatrixLinearNs1232 N) d K * (logHeightFinrankDef_4 t + 1) →
      x ≤ (bound FP IsFinrankExistsPred178 IsMvpolyPolyIdealEqZeroPred12 coreArithmeticDef_1042 MatrixLinearNs1232 N : ℝ) * (logHeightFinrankDef_4 t + 1) :=
    fun h => h.trans (mul_le_mul_of_nonneg_right hC hT)
  exact ⟨D, core_arithmetic_eq_lem_15176, witt_subspace_prop_lem_186 hC hb, hm h₁, hm h₂, fun v => hm (h₃ v), hm h₄,
    fun f => hm (h₅ f)⟩

end Arithmetic2.AbelianHeights
