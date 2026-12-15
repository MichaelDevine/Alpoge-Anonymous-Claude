module

public import Proofs.CoreArithmetic.CoreArithmeticNs716CoreArithmeticEq
public import Proofs.CoreArithmetic.CoreArithmeticNs716LogCardLe
public import Proofs.CoreArithmetic.CoreArithmeticNs716CoreArithmeticLe
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono
public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

open Classical

theorem log_card_le_lem_96 (hH : IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ cp : ℝ, 0 < cp → ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (n m r : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ]
      [Nonempty Λ] (f : Λ → ℤ → ℕ) (e₀ side N : ℕ) (E ρ o ε U δ : ℝ),
    ConvexMeasureNs1532.LogStruct46 ce c B x sc h → sc.n = n → LogStruct c Θ sc h η (Fintype.card (Λ × Fin (m + 1))) →
    c * Real.log (h * sc.T) ≤ n → cp * m ≤ 3 * r → r < m → m ≤ n → ConvexMeasureNs1968 η f → (∀ ℓ k, f ℓ k ≤ m) →
    Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → e₀ ≤ side → side * Real.log 2 ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ side → η ≤ (side * Real.log 2) ^ (-3 : ℝ) →
    0 ≤ E → N * logCardSumDef_2 h η m f (fun s => if s = 0 then e₀ else side) E ≤ h * sc.T / 4 → ρ ≤ Θ →
    0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    IsConvexMeasurePropPred38 w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ →
    Nonempty (CoreArithmeticStruct474 w sc h η (ArtinGaloisNs2458 m r Λ × Fin N) (fun α => coreArithmeticDef_914 f α.1) (2 ^ side)
      (h * (∑ α : ArtinGaloisNs2458 m r Λ × Fin N, AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (coreArithmeticDef_914 f α.1)) η m 0 (logDef_38 η)) *
          (side * Real.log 2) +
        C * h * Fintype.card (Λ × Fin (m + 1)) * N * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1))
      (Θ ^ C * N) (Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) (C * ε + ConvexMeasureNs1482.tendstoDef sc 9) (3 * sc.n * Real.log sc.Y)
      (U - side * Real.log 2 - c * Real.log sc.T) (C * δ + ConvexMeasureNs1482.tendstoDef sc 9)) := by
  obtain ⟨h_step_hyp_7820, hA⟩ := CoreArithmeticNs716.core_arithmetic_eq_zero_lem_270 hH
  obtain ⟨h_step_hyp_46326, hB⟩ := CoreArithmeticNs716.log_card_le_lem_188 hH
  refine ⟨max h_step_hyp_7820 h_step_hyp_46326, fun cp hcp => ?_⟩
  obtain ⟨CoreArithmeticNs2008, hCB, hB1⟩ := hB (3 / cp) (by positivity)
  refine ⟨CoreArithmeticNs2008 + 2, by linarith, fun ce hce => ?_⟩
  obtain ⟨coreArithmeticDef_2748, hA1⟩ := hA ce (le_trans (le_max_left _ _) hce)
  obtain ⟨artinGaloisDef_92, val_fld_2436⟩ := hB1 ce (le_trans (le_max_right _ _) hce)
  refine ⟨max (max coreArithmeticDef_2748 artinGaloisDef_92) 1, ?_⟩
  intro Θ B x w sc h η n m r Λ _ _ _ f e₀ side N E ρ o ε U δ h_step_hyp_62178 hn val_fld_6544 core_arithmetic_mem_lem_832 h_lt_hyp_680 hrm hmn h_step_hyp_43736 hfm hN1 hN2
    he0 h_step_hyp_57970 hY hη hE h_eq_hyp_3928 hρ hε0 prop_fld_734 h_le_hyp_1724 h_le_hyp_1830 hδ val_fld_4958 polynomial_rings_le_lem_644 h_step_hyp_41950
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith [val_fld_6544.ge]
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ h_le_hyp_10286) val_fld_6544.pow_le
  have hh : 0 ≤ h := le_trans (pow_nonneg (by linarith) _) h_step_hyp_62178.prop_fld_1688
  have h_eq_hyp_562 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ h_le_hyp_10286) hN1
  have h_ne_zero_hyp_1684 : (0 : ℝ) ≤ N := by linarith
  have val_fld_4070 : (N : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < N).ne'
  have hM1 : (1 : ℝ) ≤ Fintype.card (Λ × Fin (m + 1)) := by exact_mod_cast Fintype.card_pos
  haveI : Nonempty (ArtinGaloisNs2458 m r Λ) :=
    ⟨⟨(Classical.arbitrary Λ, Fin.last m), by simp only [Fin.val_last]; omega⟩⟩
  have h_step_hyp_31768 : LogStruct (max (max coreArithmeticDef_2748 artinGaloisDef_92) 1) Θ sc h η (Fintype.card (ArtinGaloisNs2458 m r Λ ⊕ CoreArithmeticNs716.CoreArithmeticStruct472 m r Λ)) :=
    { val_fld_6544 with names := le_trans (by exact_mod_cast CoreArithmeticNs716.card_le_lem_640 m r Λ) val_fld_6544.names }
  have h_step_hyp_37642 : ConvexMeasureNs1968 η (CoreArithmeticNs716.coreArithmeticDef_552 (m := m) (r := r) f) := by
    intro α k hk
    rcases α with a | i
    · refine h_step_hyp_43736 a.1.1 k (fun h0 => hk ?_)
      show f a.1.1 k + (a.1.2 : ℕ) - m = 0
      have := a.1.2.is_le
      omega
    · refine h_step_hyp_43736 i.1.1 k (fun h0 => hk ?_)
      show f i.1.1 k + (i.1.2 : ℕ) - m = 0
      have := i.1.2.is_le
      omega
  have h_lin_indep_not_hyp : ∀ α k, CoreArithmeticNs716.coreArithmeticDef_552 (m := m) (r := r) f α k ≤ m := by
    intro α k
    rcases α with a | i
    · show f a.1.1 k + (a.1.2 : ℕ) - m ≤ m
      have := hfm a.1.1 k
      have := a.1.2.is_le
      omega
    · show f i.1.1 k + (i.1.2 : ℕ) - m ≤ m
      have := hfm i.1.1 k
      have := i.1.2.is_le
      omega
  obtain ⟨s, hs⟩ := hA1 (max (max coreArithmeticDef_2748 artinGaloisDef_92) 1) (le_trans (le_max_left _ _) (le_max_left _ _)) Θ B x w sc h η n m r Λ f e₀ side N E ρ o ε U δ
    h_step_hyp_62178 hn val_fld_6544 core_arithmetic_mem_lem_832 hrm hmn h_step_hyp_43736 hfm hN1 hN2 he0 h_step_hyp_57970 hY hη hE h_eq_hyp_3928 hρ hε0 prop_fld_734 h_le_hyp_1724 h_le_hyp_1830 hδ val_fld_4958 polynomial_rings_le_lem_644 h_step_hyp_41950
  have h_eq_hyp_7904 : (N : ℝ) * (h / N) = h := by field_simp
  have hD0 : 0 ≤ logCardSumDef_2 h η m f (fun s => if s = 0 then e₀ else side) E + h / N :=
    add_nonneg (CoreArithmeticNs716.core_arithmetic_le_lem_3364 f _ hh val_fld_6544.coeff_eq_lem_930 hE) (div_nonneg hh h_ne_zero_hyp_1684)
  have h_eq_zero_hyp_20 : (N : ℝ) * (logCardSumDef_2 h η m f (fun s => if s = 0 then e₀ else side) E + h / N) ≤ h * sc.T / 2 := by
    have prop_fld_1586 : Θ ≤ sc.T := le_trans (le_self_pow₀ h_le_hyp_10286 (by omega)) val_fld_6544.pow_le
    have : h * 4 ≤ h * sc.T := mul_le_mul_of_nonneg_left (by linarith [val_fld_6544.ge]) hh
    rw [mul_add, h_eq_hyp_7904]
    linarith
  obtain ⟨K⟩ := val_fld_2436 (max (max coreArithmeticDef_2748 artinGaloisDef_92) 1) (le_trans (le_max_right _ _) (le_max_left _ _)) Θ B x w sc h η n m (ArtinGaloisNs2458 m r Λ) (CoreArithmeticNs716.CoreArithmeticStruct472 m r Λ)
    (CoreArithmeticNs716.coreArithmeticDef_552 (m := m) (r := r) f) side N (logCardSumDef_2 h η m f (fun s => if s = 0 then e₀ else side) E + h / N) o ε U δ
    h_step_hyp_62178 hn h_step_hyp_31768 core_arithmetic_mem_lem_832 hmn h_step_hyp_37642 h_lin_indep_not_hyp (CoreArithmeticNs716.card_le_lem_352 hcp Λ h_lt_hyp_680 hrm) hN1 hN2 h_step_hyp_57970 hY hη hD0 h_eq_zero_hyp_20
    hε0 prop_fld_734 h_le_hyp_1724 h_le_hyp_1830 hδ val_fld_4958 polynomial_rings_le_lem_644 s hs
  have h_step_hyp_25618 : (∑ α : ArtinGaloisNs2458 m r Λ × Fin N, AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (coreArithmeticDef_914 f α.1)) η m 0 (logDef_38 η)) =
      N * ∑ α : ArtinGaloisNs2458 m r Λ, AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (coreArithmeticDef_914 f α)) η m 0 (logDef_38 η) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum]
  have hsplit := CoreArithmeticNs716.core_arithmetic_prop_of_log_card_lem_16 (h := h) (η := η) (r := r) f e₀ side E hfm hrm
  have h_card_le_hyp_88 : (Fintype.card (ArtinGaloisNs2458 m r Λ ⊕ CoreArithmeticNs716.CoreArithmeticStruct472 m r Λ) : ℝ) ≤ Fintype.card (Λ × Fin (m + 1)) := by
    exact_mod_cast CoreArithmeticNs716.card_le_lem_640 m r Λ
  have h_step_hyp_61424 : 0 ≤ ε * n * ((side : ℝ) * Real.log 2) ^ 2 :=
    mul_nonneg (mul_nonneg hε0 (Nat.cast_nonneg n)) (sq_nonneg _)
  have hX1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1 := by
    nlinarith [sq_nonneg (n : ℝ)]
  have h_card_le_hyp_240 : (1 : ℝ) ≤ Fintype.card (Λ × Fin (m + 1)) * N *
      ((n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM1 h_eq_hyp_562) hX1
  have f1 : h ≤ h * (Fintype.card (Λ × Fin (m + 1)) * N *
      ((n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1)) := le_mul_of_one_le_right hh h_card_le_hyp_240
  have f2 : (CoreArithmeticNs2008 * h) * (Fintype.card (ArtinGaloisNs2458 m r Λ ⊕ CoreArithmeticNs716.CoreArithmeticStruct472 m r Λ) : ℝ) *
        (N * ((n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1)) ≤
      (CoreArithmeticNs2008 * h) * (Fintype.card (Λ × Fin (m + 1)) : ℝ) *
        (N * ((n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1)) := by
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg h_ne_zero_hyp_1684 (by linarith))
    exact mul_le_mul_of_nonneg_left h_card_le_hyp_88 (mul_nonneg (by linarith) hh)
  have linear_recurrence_eq_lem_228 : 0 ≤ h * Fintype.card (Λ × Fin (m + 1)) * N * E :=
    mul_nonneg (mul_nonneg (mul_nonneg hh (by linarith)) h_ne_zero_hyp_1684) hE
  have linear_recurrence_eq_lem_836 : 0 ≤ CoreArithmeticNs2008 * (h * Fintype.card (Λ × Fin (m + 1)) * N * E) := mul_nonneg (by linarith) linear_recurrence_eq_lem_228
  have linear_recurrence_eq_lem_360 : 0 ≤ h * (Fintype.card (Λ × Fin (m + 1)) * N *
      ((n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1)) := by linarith
  have hD : (N : ℝ) * (logCardSumDef_2 h η m f (fun s => if s = 0 then e₀ else side) E + h / N) -
        N * h * (∑ i : CoreArithmeticNs716.CoreArithmeticStruct472 m r Λ, AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (CoreArithmeticNs716.coreArithmeticDef_552 (m := m) (r := r) f (Sum.inr i))) η m 0 (logDef_38 η)) *
          (side * Real.log 2) +
        CoreArithmeticNs2008 * h * Fintype.card (ArtinGaloisNs2458 m r Λ ⊕ CoreArithmeticNs716.CoreArithmeticStruct472 m r Λ) * N *
          (n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) ≤
      h * (∑ α : ArtinGaloisNs2458 m r Λ × Fin N, AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (coreArithmeticDef_914 f α.1)) η m 0 (logDef_38 η)) *
          (side * Real.log 2) +
        (CoreArithmeticNs2008 + 2) * h * Fintype.card (Λ × Fin (m + 1)) * N * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) := by
    rw [h_step_hyp_25618, hsplit]
    linarith [f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360, h_eq_hyp_7904]
  have hR : Θ ^ CoreArithmeticNs2008 * N ≤ Θ ^ (CoreArithmeticNs2008 + 2) * N :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 (by linarith)) h_ne_zero_hyp_1684
  have h_log_height_hyp_12 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_eq_hyp_5226 : (artinGaloisDef_92 : ℝ) ≤ ((max (max coreArithmeticDef_2748 artinGaloisDef_92) 1 : ℕ) : ℝ) := by exact_mod_cast le_trans (le_max_right coreArithmeticDef_2748 artinGaloisDef_92) (le_max_left _ 1)
  have hU' : U - side * Real.log 2 - ((max (max coreArithmeticDef_2748 artinGaloisDef_92) 1 : ℕ) : ℝ) * Real.log sc.T ≤
      U - side * Real.log 2 - artinGaloisDef_92 * Real.log sc.T := by
    have := mul_le_mul_of_nonneg_right h_eq_hyp_5226 h_log_height_hyp_12
    linarith
  obtain ⟨st', hy⟩ := AbelianHeightsNs16.mono hD hR le_rfl (by linarith : CoreArithmeticNs2008 * ε + ConvexMeasureNs1482.tendstoDef sc 9 ≤ (CoreArithmeticNs2008 + 2) * ε + ConvexMeasureNs1482.tendstoDef sc 9) K.st
  refine ⟨⟨st', ?_⟩⟩
  rw [hy]
  exact ArtinDedekindLSeries.CoreArithmeticNs2200.convex_measure_prop_lem_32 hU' (by linarith : CoreArithmeticNs2008 * δ + ConvexMeasureNs1482.tendstoDef sc 9 ≤ (CoreArithmeticNs2008 + 2) * δ + ConvexMeasureNs1482.tendstoDef sc 9) K.abv

end ArtinDedekindLSeries.CoreArithmeticNs130
