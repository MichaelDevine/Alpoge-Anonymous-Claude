module

public import Proofs.ArtinGalois.CoreArithmeticNs202ArtinGalois904

@[expose] public section

namespace ArtinDedekindLSeries.CoreArithmeticNs202

open AnalyticZeroFree AnalyticZeroFree.Field.Quantitative

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem artin_galois_prop_lem_2970 {ι β : Type} [Fintype ι] [Fintype β]
    (a IsNormNormLePred complexAnalyticDef_134 IsExpNormAbsExistsPred2 W n e c : ι → ℝ) (pf em ms : β → ℝ)
    {MatrixLinearNs1762 G T lq artinGaloisDef_1328 hx CC CoreArithmeticNs2008 β₀ MatrixLinearNs1980 h_step_hyp_19288 Mf E CombinatoricsGraphNs734 J : ℝ}
    (hFc : 0 < MatrixLinearNs1762) (hG : 1 ≤ G) (hhx : 0 < hx) (h_step_hyp_31332 : 0 ≤ CC) (hCB : 0 ≤ CoreArithmeticNs2008)
    (h_ne_zero_hyp_1696 : 0 ≤ β₀) (h_le_hyp_2972 : β₀ ≤ 1)
    (ha : ∀ k, 0 ≤ a k) (h_cont_hyp_248 : ∀ k, 0 ≤ IsNormNormLePred k) (hbc : ∀ k, 0 ≤ complexAnalyticDef_134 k) (hn : ∀ k, 0 ≤ n k)
    (he : ∀ k, 0 ≤ e k) (hc : ∀ k, 0 ≤ c k)
    (h_le_hyp_3358 : ∀ k, a k * IsNormNormLePred k ≤ MatrixLinearNs1762 ^ 2) (h_le_hyp_11082 : ∀ k, complexAnalyticDef_134 k ≤ CoreArithmeticNs2008 * IsNormNormLePred k)
    (hML : ∀ k, IsExpNormAbsExistsPred2 k ≤ hx * e k)
    (h_le_hyp_15198 : ∑ b, pf b = MatrixLinearNs1762 ^ 2 * MatrixLinearNs1980) (hS : ∑ k, a k * (IsExpNormAbsExistsPred2 k * W k) = hx * ∑ b, em b)
    (h_sum_hyp_264 : ∑ b, em b = MatrixLinearNs1762 ^ 2 * h_step_hyp_19288 + E) (hE : E ≤ ∑ k, a k * complexAnalyticDef_134 k * n k * β₀ * e k * G)
    (h_eq_hyp_3718 : ∑ b, em b * ms b ≤
      MatrixLinearNs1762 ^ 2 * (h_step_hyp_19288 * Mf) + ∑ k, a k * (IsNormNormLePred k + G ^ 2 * complexAnalyticDef_134 k) * n k ^ 2 * β₀ ^ 2 * e k)
    (h_le_hyp_12420 : CombinatoricsGraphNs734 = ∑ k, a k * (IsNormNormLePred k + complexAnalyticDef_134 k) * (n k ^ 2 * e k))
    (h_step_hyp_12836 : ∑ b, pf b ≤
      (∑ k, a k * (IsExpNormAbsExistsPred2 k * W k * lq + IsNormNormLePred k * IsExpNormAbsExistsPred2 k * n k ^ 2 * c k) + artinGaloisDef_1328) / hx -
        lq * ∑ b, em b + ∑ b, (em b * ms b / G + T ^ 2 * em b) + CC * CombinatoricsGraphNs734 + J) :
    MatrixLinearNs1980 ≤ h_step_hyp_19288 * Mf / G + T ^ 2 * h_step_hyp_19288 +
      ∑ k, (n k ^ 2 * e k * (c k + (1 + CoreArithmeticNs2008) * (CC + G ^ 2)) + G * CoreArithmeticNs2008 * T ^ 2 * n k * e k) +
      (artinGaloisDef_1328 / hx + J) / MatrixLinearNs1762 ^ 2 := by
  have h_ne_zero_hyp_1506 : 0 < G := by linarith
  have val_fld_2760 : 0 < MatrixLinearNs1762 ^ 2 := by positivity
  have h_ne_zero_hyp_1192 : hx ≠ 0 := hhx.ne'
  have hN : ∑ k, a k * (IsExpNormAbsExistsPred2 k * W k * lq + IsNormNormLePred k * IsExpNormAbsExistsPred2 k * n k ^ 2 * c k) =
      lq * ∑ k, a k * (IsExpNormAbsExistsPred2 k * W k) + ∑ k, a k * IsNormNormLePred k * IsExpNormAbsExistsPred2 k * n k ^ 2 * c k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h_step_hyp_41612 : (∑ k, a k * (IsExpNormAbsExistsPred2 k * W k * lq + IsNormNormLePred k * IsExpNormAbsExistsPred2 k * n k ^ 2 * c k) + artinGaloisDef_1328) / hx -
      lq * ∑ b, em b = (∑ k, a k * IsNormNormLePred k * IsExpNormAbsExistsPred2 k * n k ^ 2 * c k) / hx + artinGaloisDef_1328 / hx := by
    rw [hN, hS]
    field_simp
    ring
  have hsplit : ∑ b, (em b * ms b / G + T ^ 2 * em b) =
      (∑ b, em b * ms b) / G + T ^ 2 * ∑ b, em b := by
    rw [Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
  have habc : ∀ k, a k * complexAnalyticDef_134 k ≤ CoreArithmeticNs2008 * MatrixLinearNs1762 ^ 2 := fun k => by
    linarith [mul_le_mul_of_nonneg_left (h_le_hyp_11082 k) (ha k), mul_le_mul_of_nonneg_left (h_le_hyp_3358 k) hCB]
  have hP : ∀ k, 0 ≤ n k ^ 2 * e k := fun k => mul_nonneg (pow_nonneg (hn k) 2) (he k)
  have hR : (∑ k, a k * IsNormNormLePred k * IsExpNormAbsExistsPred2 k * n k ^ 2 * c k) / hx ≤ MatrixLinearNs1762 ^ 2 * ∑ k, n k ^ 2 * e k * c k := by
    rw [div_le_iff₀ hhx, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 : 0 ≤ a k * IsNormNormLePred k := mul_nonneg (ha k) (h_cont_hyp_248 k)
    have h2 : 0 ≤ n k ^ 2 * c k := mul_nonneg (pow_nonneg (hn k) 2) (hc k)
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hML k) h1) h2
    have h4 := mul_le_mul_of_nonneg_right (h_le_hyp_3358 k) (mul_nonneg (mul_nonneg hhx.le (he k)) h2)
    linarith [h3, h4]
  have val_fld_4290 : 1 + G ^ 2 * CoreArithmeticNs2008 ≤ (1 + CoreArithmeticNs2008) * G ^ 2 * G := by
    have g2 : 1 ≤ G ^ 2 := by nlinarith
    have coreArithmeticDef_2204 : G ^ 2 ≤ G ^ 2 * G := le_mul_of_one_le_right (by positivity) hG
    linarith [mul_le_mul_of_nonneg_left coreArithmeticDef_2204 hCB]
  have h_sum_le_hyp_12 : (∑ k, a k * (IsNormNormLePred k + G ^ 2 * complexAnalyticDef_134 k) * n k ^ 2 * β₀ ^ 2 * e k) / G ≤
      MatrixLinearNs1762 ^ 2 * ∑ k, (1 + CoreArithmeticNs2008) * G ^ 2 * (n k ^ 2 * e k) := by
    rw [div_le_iff₀ h_ne_zero_hyp_1506, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have hX : a k * (IsNormNormLePred k + G ^ 2 * complexAnalyticDef_134 k) ≤ MatrixLinearNs1762 ^ 2 * (1 + G ^ 2 * CoreArithmeticNs2008) := by
      linarith [h_le_hyp_3358 k, mul_le_mul_of_nonneg_left (habc k) (sq_nonneg G)]
    have h_step_hyp_61424 : 0 ≤ a k * (IsNormNormLePred k + G ^ 2 * complexAnalyticDef_134 k) :=
      mul_nonneg (ha k) (add_nonneg (h_cont_hyp_248 k) (mul_nonneg (sq_nonneg G) (hbc k)))
    have h_le_hyp_1730 : β₀ ^ 2 ≤ 1 := by nlinarith
    have s1 := mul_le_mul_of_nonneg_left h_le_hyp_1730 (mul_nonneg h_step_hyp_61424 (hP k))
    have s2 := mul_le_mul_of_nonneg_right hX (hP k)
    have witt_subspace_eq_lem_2272 := mul_le_mul_of_nonneg_left val_fld_4290 (mul_nonneg val_fld_2760.le (hP k))
    linarith [s1, s2, witt_subspace_eq_lem_2272]
  have h_exp_le_hyp_114 : T ^ 2 * E ≤ MatrixLinearNs1762 ^ 2 * ∑ k, G * CoreArithmeticNs2008 * T ^ 2 * n k * e k := by
    refine (mul_le_mul_of_nonneg_left hE (sq_nonneg T)).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hQ : 0 ≤ T ^ 2 * n k * e k * G :=
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg T) (hn k)) (he k)) h_ne_zero_hyp_1506.le
    have q := mul_le_mul_of_nonneg_right (habc k) hQ
    have r := mul_le_mul_of_nonneg_left h_le_hyp_2972 (mul_nonneg (mul_nonneg (ha k) (hbc k)) hQ)
    linarith [q, r]
  have h_sum_le_hyp_68 : CC * CombinatoricsGraphNs734 ≤ MatrixLinearNs1762 ^ 2 * ∑ k, CC * (1 + CoreArithmeticNs2008) * (n k ^ 2 * e k) := by
    rw [h_le_hyp_12420, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hY : a k * (IsNormNormLePred k + complexAnalyticDef_134 k) ≤ MatrixLinearNs1762 ^ 2 * (1 + CoreArithmeticNs2008) := by linarith [h_le_hyp_3358 k, habc k]
    have := mul_le_mul_of_nonneg_right hY (mul_nonneg h_step_hyp_31332 (hP k))
    linarith [this]
  have h_sum_le_hyp_8 : (∑ b, em b * ms b) / G ≤ MatrixLinearNs1762 ^ 2 * (h_step_hyp_19288 * Mf / G) +
      (∑ k, a k * (IsNormNormLePred k + G ^ 2 * complexAnalyticDef_134 k) * n k ^ 2 * β₀ ^ 2 * e k) / G := by
    calc (∑ b, em b * ms b) / G
        ≤ (MatrixLinearNs1762 ^ 2 * (h_step_hyp_19288 * Mf) + ∑ k, a k * (IsNormNormLePred k + G ^ 2 * complexAnalyticDef_134 k) * n k ^ 2 * β₀ ^ 2 * e k) / G :=
          (div_le_div_iff_of_pos_right h_ne_zero_hyp_1506).mpr h_eq_hyp_3718
      _ = _ := by ring
  have hsum : ∑ k, n k ^ 2 * e k * c k + ∑ k, (1 + CoreArithmeticNs2008) * G ^ 2 * (n k ^ 2 * e k) +
      ∑ k, G * CoreArithmeticNs2008 * T ^ 2 * n k * e k + ∑ k, CC * (1 + CoreArithmeticNs2008) * (n k ^ 2 * e k) =
      ∑ k, (n k ^ 2 * e k * (c k + (1 + CoreArithmeticNs2008) * (CC + G ^ 2)) + G * CoreArithmeticNs2008 * T ^ 2 * n k * e k) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h_eq_hyp_1790 := congrArg (fun s => MatrixLinearNs1762 ^ 2 * s) hsum
  have hl := h_step_hyp_12836
  rw [h_step_hyp_41612, hsplit, h_sum_hyp_264] at hl
  have h_eq_hyp_1326 : MatrixLinearNs1762 ^ 2 * MatrixLinearNs1980 ≤ MatrixLinearNs1762 ^ 2 * (h_step_hyp_19288 * Mf / G + T ^ 2 * h_step_hyp_19288 +
      ∑ k, (n k ^ 2 * e k * (c k + (1 + CoreArithmeticNs2008) * (CC + G ^ 2)) + G * CoreArithmeticNs2008 * T ^ 2 * n k * e k)) +
      (artinGaloisDef_1328 / hx + J) := by
    rw [← h_le_hyp_15198]
    linarith [hl, hR, h_sum_le_hyp_8, h_sum_le_hyp_12, h_exp_le_hyp_114, h_sum_le_hyp_68, h_eq_hyp_1790]
  rw [← sub_le_iff_le_add', le_div_iff₀ val_fld_2760]
  linarith [h_eq_hyp_1326]

theorem artin_galois_prop_of_log_inj_lem (D : ArtinGaloisNs2992 F) (e : ι → F) (he : Function.Injective e)
    (convexMeasureDef_462 : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) {h_step_hyp_10282 K0 K : ℕ} {η β₀ x h lq CoreArithmeticNs2082 CC CoreArithmeticNs2008 δ artinGaloisDef_1328 : ℝ}
    (h_step_hyp_7150 : InjLogStruct D h_step_hyp_10282 K0 η β₀) (hx : 1 < x) (hK : (K : ℝ) * η = Real.log x)
    (hs : ∀ k, start k + h_step_hyp_10282 ≤ K) (hh : 0 < h) (val_fld_4704 : 0 ≤ CoreArithmeticNs2082) (h_step_hyp_31332 : 0 ≤ CC) (hCB : 0 ≤ CoreArithmeticNs2008)
    (hδ : 0 ≤ δ) (hnum : ∀ k, 1 ≤ num k)
    (h_ne_zero_hyp_738 : ∀ k, D.Q (num k) * D.MatrixLinearNs650 (num k) ≤ Fintype.card F)
    (hB : ∀ k, (D.MatrixLinearNs2072 (num k) : ℝ) ≤ CoreArithmeticNs2008 * D.MatrixLinearNs650 (num k))
    (h_step_hyp_12836 : ∑ b, IsLogPrimeSumLtPred2 (idealDiscrPrimeDef L) K0 (Real.log x)
             (artinGaloisDef_1608 L η (absAbsDef_2 D e num) (fun n => start n.1) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282) b) ≤
        (∑ k, (Fintype.card F * D.Q (num k) : ℕ) *
            (IsExpNeZeroPred4 h η K (start k) h_step_hyp_10282 *
                (∑ ν : Fin (D.MatrixLinearNs650 (num k)) ⊕ Fin (D.MatrixLinearNs2072 (num k)), ∑ τ' : L ≃ₐ[ℚ] L,
                  AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsAbsPropPred20 L (D.g (num k)) (D.g' (num k)) (convexMeasureDef_462 k) ν τ'))
                    η (num k) 0 h_step_hyp_10282) * lq +
              D.MatrixLinearNs650 (num k) * IsExpNeZeroPred4 h η K (start k) h_step_hyp_10282 * (num k : ℝ) ^ 2 *
                (CoreArithmeticNs2082 * Real.log (num k) + δ * Real.log x)) + artinGaloisDef_1328) / (h * x) -
          lq * ∑ b, sumIntegralDef_10 (Real.log x)
            (artinGaloisDef_1608 L η (absAbsDef_2 D e num) (fun n => start n.1) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282) b) +
          ∑ b, (sumIntegralDef_10 (Real.log x)
              (artinGaloisDef_1608 L η (absAbsDef_2 D e num) (fun n => start n.1) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282) b) *
              mass_2 (Real.log x)
                (artinGaloisDef_1608 L η (absAbsDef_2 D e num) (fun n => start n.1) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282) b) /
                Fintype.card (L ≃ₐ[ℚ] L) +
            Real.log x ^ 2 * sumIntegralDef_10 (Real.log x)
              (artinGaloisDef_1608 L η (absAbsDef_2 D e num) (fun n => start n.1) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282) b)) +
          CC * ∑ n : ArtinGaloisStruct242 D num, (num n.1 : ℝ) ^ 2 * Real.exp (-((start n.1 : ℝ) * η)) +
          Fintype.card (AbsStruct66 D num) / Real.sqrt x) :
    IsLogPrimeSumLtPred2 (idealDiscrPrimeDef L) K0 (Real.log x) (artinGaloisDef_904 L D h_step_hyp_10282 η convexMeasureDef_462 num start) ≤
      sumIntegralDef_10 (Real.log x) (artinGaloisDef_904 L D h_step_hyp_10282 η convexMeasureDef_462 num start) *
          mass_2 (Real.log x) (artinGaloisDef_904 L D h_step_hyp_10282 η convexMeasureDef_462 num start) / Fintype.card (L ≃ₐ[ℚ] L) +
        Real.log x ^ 2 * sumIntegralDef_10 (Real.log x) (artinGaloisDef_904 L D h_step_hyp_10282 η convexMeasureDef_462 num start) +
        ∑ k, ((num k : ℝ) ^ 2 * Real.exp (-((start k : ℝ) * η)) *
            (CoreArithmeticNs2082 * Real.log (num k) + δ * Real.log x +
              (1 + CoreArithmeticNs2008) * (CC + Fintype.card (L ≃ₐ[ℚ] L) ^ 2)) +
          Fintype.card (L ≃ₐ[ℚ] L) * CoreArithmeticNs2008 * Real.log x ^ 2 * num k *
            Real.exp (-((start k : ℝ) * η))) +
        (artinGaloisDef_1328 / (h * x) + Fintype.card (AbsStruct66 D num) / Real.sqrt x) / (Fintype.card F : ℝ) ^ 2 := by
  have hxpos : 0 < x := by linarith
  have hT : 0 ≤ Real.log x := (Real.log_pos hx).le
  have h_ne_zero_hyp_1696 : 0 ≤ β₀ := le_trans (mul_nonneg (Nat.cast_nonneg _) h_step_hyp_7150.val_fld_6058.le) h_step_hyp_7150.contNormDef
  have hFc : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hG : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.one_le_cast.mpr Fintype.card_pos
  obtain ⟨E, -, h_le_hyp_8260, h_step_hyp_32464⟩ := exp_card_le_of_inj_lem L D e he convexMeasureDef_462 num start h_step_hyp_7150 hT
  refine artin_galois_prop_lem_2970
    (fun k => ((Fintype.card F * D.Q (num k) : ℕ) : ℝ)) (fun k => (D.MatrixLinearNs650 (num k) : ℝ))
    (fun k => (D.MatrixLinearNs2072 (num k) : ℝ)) (fun k => IsExpNeZeroPred4 h η K (start k) h_step_hyp_10282)
    (fun k => ∑ ν : Fin (D.MatrixLinearNs650 (num k)) ⊕ Fin (D.MatrixLinearNs2072 (num k)), ∑ τ' : L ≃ₐ[ℚ] L,
      AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsAbsPropPred20 L (D.g (num k)) (D.g' (num k)) (convexMeasureDef_462 k) ν τ')) η (num k) 0 h_step_hyp_10282)
    (fun k => (num k : ℝ)) (fun k => Real.exp (-((start k : ℝ) * η)))
    (fun k => CoreArithmeticNs2082 * Real.log (num k) + δ * Real.log x)
    (fun b => IsLogPrimeSumLtPred2 (idealDiscrPrimeDef L) K0 (Real.log x) (artinGaloisDef_1608 L η (absAbsDef_2 D e num) (fun n => start n.1) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282) b))
    (fun b => sumIntegralDef_10 (Real.log x) (artinGaloisDef_1608 L η (absAbsDef_2 D e num) (fun n => start n.1) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282) b)) (fun b => mass_2 (Real.log x) (artinGaloisDef_1608 L η (absAbsDef_2 D e num) (fun n => start n.1) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282) b))
    (E := E) hFc hG (mul_pos hh hxpos) h_step_hyp_31332 hCB h_ne_zero_hyp_1696 h_step_hyp_7150.prop_fld_562
    (fun k => Nat.cast_nonneg _) (fun k => Nat.cast_nonneg _) (fun k => Nat.cast_nonneg _)
    (fun k => Nat.cast_nonneg _) (fun k => (Real.exp_pos _).le) ?_ ?_ hB ?_
    (card_sum_eq_of_inj_lem_2 L D e he convexMeasureDef_462 num start h_step_hyp_7150 (idealDiscrPrimeDef L)) ?_ h_step_hyp_32464 ?_ ?_ ?_ h_step_hyp_12836
  · intro k
    exact add_nonneg (mul_nonneg val_fld_4704 (Real.log_nonneg (Nat.one_le_cast.mpr (hnum k))))
      (mul_nonneg hδ hT)
  · intro k
    have h1 : Fintype.card F * D.Q (num k) * D.MatrixLinearNs650 (num k) ≤ Fintype.card F ^ 2 := by
      rw [mul_assoc, sq]
      exact Nat.mul_le_mul_left _ (h_ne_zero_hyp_738 k)
    exact_mod_cast h1
  · intro k
    unfold IsExpNeZeroPred4
    have hxe : x = Real.exp ((K : ℝ) * η) := by rw [hK, Real.exp_log hxpos]
    rw [hxe, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hh.le
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) h_step_hyp_10282) h_step_hyp_7150.val_fld_6058.le]
  · rw [integral_eq_of_sum_lem L D e convexMeasureDef_462 num start h_step_hyp_7150 (T := Real.log x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hw := fun (a : F) (r : Fin (D.Q (num k))) =>
      artin_galois_prop_of_log_sum_lem L D convexMeasureDef_462 num start (h := h) h_step_hyp_7150 hxpos hK hs k a r
    conv_rhs => rw [Finset.mul_sum]; enter [2, a]; rw [Finset.mul_sum]
    simp only [← hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  · refine h_le_hyp_8260.trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    push_cast
    ring
  · refine (card_sum_le_of_inj_lem_2 L D e he convexMeasureDef_462 num start h_step_hyp_7150 hT).trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  · rw [exp_card_sum_eq_lem D num start η]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring

end ArtinDedekindLSeries.CoreArithmeticNs202
