module
public import Proofs.Finset.NnrealFinsetCardEq4
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureZmodExp8
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Metric.ZmodDistExpEqZero

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs5531.MeasureIntegrableNs22

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs5455

theorem integral_log_le_lem_8 {h c : ℝ} (hh : 0 < h) (hc : 1 ≤ c) {f : ℝ → ℝ} (aux_sym_706 : ∀ μ, 0 ≤ f μ)
    (hf1 : ∀ μ, f μ ≤ 1) (hs : ∀ μ, 0 < μ → f μ ≠ 0 → h < μ ∧ μ ≤ c * h) :
    ∫ μ in Set.Ioi (0 : ℝ), f μ / μ ≤ Real.log c := by
  have hch : h ≤ c * h := le_mul_of_one_le_left hh.le hc
  have hI : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc h (c * h)) := by
    exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc h (c * h)) =>
      (ne_of_gt (lt_of_lt_of_le hh hμ.1))).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hg : Integrable ((Set.Ioc h (c * h)).indicator fun μ : ℝ => μ⁻¹) (volume.restrict (Set.Ioi 0)) :=
    (hI.integrable_indicator measurableSet_Ioc).restrict
  calc ∫ μ in Set.Ioi (0 : ℝ), f μ / μ
      ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc h (c * h)).indicator (fun μ : ℝ => μ⁻¹) μ := by
        refine integral_mono_of_nonneg ?_ hg ?_
        · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
          exact div_nonneg (aux_sym_706 μ) (le_of_lt hμ)
        · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
          have hμ0 : (0 : ℝ) < μ := hμ
          show f μ / μ ≤ _
          by_cases h0 : f μ = 0
          · rw [h0, zero_div]
            exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_of_lt (hh.trans hx.1))) μ
          · rw [Set.indicator_of_mem (show μ ∈ Set.Ioc h (c * h) from hs μ hμ0 h0), div_eq_mul_inv]
            calc f μ * μ⁻¹ ≤ 1 * μ⁻¹ := by gcongr; exact hf1 μ
              _ = μ⁻¹ := one_mul _
    _ = ∫ μ in Set.Ioc h (c * h), μ⁻¹ := by
        have hsub : Set.Ioc h (c * h) ∩ Set.Ioi 0 = Set.Ioc h (c * h) :=
          Set.inter_eq_left.2 fun μ hμ => Set.mem_Ioi.2 (hh.trans hμ.1)
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, hsub]
    _ = Real.log c := by
        rw [← intervalIntegral.integral_of_le hch, integral_inv_of_pos hh (hh.trans_le hch),
          mul_div_assoc, div_self hh.ne', mul_one]

theorem aux_le_lem_448 {h η : ℝ} (hh : 0 < h) (hη : 0 < η) {r : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ} (hW : AuxNs6111 η f)
    (hf : ∀ ℓ k, f ℓ k ≤ r) (α : Λ × Fin (r + 1)) (j : ℕ) (μ : ℝ)
    (aux_sym_8036 : (auxDef_4878 r f α).aux_sym_3831 h η j μ ≠ 0) :
    (auxDef_4878 r f α).aux_sym_3831 h η j μ = 1 ∧ j < r ∧ h < μ ∧ μ ≤ 1.8 * h := by
  unfold aux_sym_2427.aux_sym_3831 at aux_sym_8036 ⊢
  split_ifs at aux_sym_8036 ⊢ with hμ
  · set k : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with hk
    unfold auxDef_4878 aux_sym_2427.aux_decl_583 at aux_sym_8036 ⊢
    split_ifs at aux_sym_8036 ⊢ with hj
    · have hs := α.2.isLt
      have hd : f α.1 k ≠ 0 := by
        intro h0
        unfold auxDef_13315 at hj
        rw [h0] at hj
        omega
      obtain ⟨aux_sym_6142, aux_sym_6640⟩ := hW α.1 k hd
      have hdl : auxDef_13315 r f α k ≤ r := by
        unfold auxDef_13315
        have := hf α.1 k
        omega
      have h_step_27654 : 0 < μ / h := div_pos hμ hh
      refine ⟨rfl, lt_of_lt_of_le hj hdl, ?_, ?_⟩
      · have h1 : (k : ℝ) < Real.log (μ / h) / η := by
          have := Int.ceil_lt_add_one (Real.log (μ / h) / η)
          rw [hk]
          push_cast
          linarith
        have h_step_2061 : (0 : ℝ) ≤ k := by exact_mod_cast aux_sym_6142
        have h2 : 0 < Real.log (μ / h) := by
          have := (lt_div_iff₀ hη).1 h1
          nlinarith
        have h3 : 1 < μ / h := by
          by_contra hc
          exact absurd (Real.log_nonpos h_step_27654.le (not_lt.1 hc)) (not_le.2 h2)
        rwa [one_lt_div hh] at h3
      · have h1 : Real.log (μ / h) / η ≤ (k : ℝ) + 1 := by
          rw [hk]
          push_cast
          simpa using Int.le_ceil (Real.log (μ / h) / η)
        have h2 : Real.log (μ / h) ≤ (k + 1) * η := by rwa [div_le_iff₀ hη] at h1
        have h3 : μ / h ≤ Real.exp ((k + 1) * η) := by
          rw [← Real.exp_log h_step_27654]
          exact Real.exp_le_exp.2 h2
        have h4 := h3.trans aux_sym_6640
        rwa [div_le_iff₀ hh] at h4
    · exact absurd rfl aux_sym_8036
  · exact absurd rfl aux_sym_8036

theorem log_le_lem_34 {h η : ℝ} (hh : 0 < h) (hη : 0 < η) {r : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ}
    (hW : AuxNs6111 η f) (hf : ∀ ℓ k, f ℓ k ≤ r) (α : Λ × Fin (r + 1)) (N : ℕ) :
    integralNnrealFinsetDef N ((auxDef_4878 r f α).aux_sym_3831 h η) ((auxDef_4878 r f α).aux_sym_3831 h η) ≤ r * Real.log 1.8 := by
  have hl : 0 ≤ Real.log 1.8 := Real.log_nonneg (by norm_num)
  have h_step_12338 : ∀ j, ∫ μ in Set.Ioi (0 : ℝ),
      ((auxDef_4878 r f α).aux_sym_3831 h η j μ : ℝ) * (auxDef_4878 r f α).aux_sym_3831 h η j μ / μ ≤
        if j < r then Real.log 1.8 else 0 := by
    intro j
    split_ifs with hj
    · refine integral_log_le_lem_8 hh (by norm_num)
        (fun μ => mul_nonneg ((auxDef_4878 r f α).aux_sym_3831 h η j μ).2 ((auxDef_4878 r f α).aux_sym_3831 h η j μ).2)
        (fun μ => ?_) (fun μ _ h0 => ?_)
      · by_cases h0 : (auxDef_4878 r f α).aux_sym_3831 h η j μ = 0
        · simp [h0]
        · rw [(aux_le_lem_448 hh hη hW hf α j μ h0).1]
          simp
      · have h_step_51736 : (auxDef_4878 r f α).aux_sym_3831 h η j μ ≠ 0 := by
          intro e
          apply h0
          simp [e]
        exact (aux_le_lem_448 hh hη hW hf α j μ h_step_51736).2.2
    · have h0 : ∀ μ, (auxDef_4878 r f α).aux_sym_3831 h η j μ = 0 := fun μ => by
        by_contra aux_sym_8036
        exact hj (aux_le_lem_448 hh hη hW hf α j μ aux_sym_8036).2.1
      simp [h0]
  unfold integralNnrealFinsetDef
  calc ∑ j ∈ Finset.range N, ∫ μ in Set.Ioi (0 : ℝ),
        ((auxDef_4878 r f α).aux_sym_3831 h η j μ : ℝ) * (auxDef_4878 r f α).aux_sym_3831 h η j μ / μ
      ≤ ∑ j ∈ Finset.range N, (if j < r then Real.log 1.8 else 0) :=
        Finset.sum_le_sum fun j _ => h_step_12338 j
    _ ≤ ∑ j ∈ Finset.range r, Real.log 1.8 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun _ _ _ => hl)
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
        exact hj.2
    _ = r * Real.log 1.8 := by simp

theorem sqrt_card_le_lem_7 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {n h₀ : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {qs : ℕ} [NeZero qs] {D R o ε : ℝ} (hT : aux_sym_7357.auxDef_12108 sc) (hh : 1 ≤ h) (hη : 0 < η)
    (aux_sym_600 : η ≤ 1 / 10 ^ 4) (hε : 0 ≤ ε)
    (s : aux_sym_10207.aux_sym_5838.AuxStruct23 w sc h η (aux_sym_10207.AuxNs5455.auxDef_4878 n (auxDef_9186 η (1 / 20) n h₀ (Φ := Φ))) (fun _ => qs) D R o ε) :
    AuxNs207.aux_sym_1607 s.y ≤ ε * Real.sqrt (Fintype.card (auxDef_13603 Φ (1 / 20) n h₀ × Fin (n + 1))) +
      Real.sqrt (Fintype.card (auxDef_13603 Φ (1 / 20) n h₀ × Fin (n + 1)) * (n + 1)) := by
  have aux_sym_9572 : 1 / sc.T ≤ 1 := by
    have h1 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
    exact (div_le_one (by linarith)).2 h1
  have hW := aux_lem_31004 (r := n) (h₀ := h₀) (Φ := Φ) hη (by norm_num : (0 : ℝ) < 1 / 20) le_rfl
  have hl : Real.log 1.8 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.8)
    linarith
  have hcell : ∀ α, aux_sym_7087 (s.ζ α).toAuxStruct302 (AuxNs207.aux_sym_256 : AuxStruct302 w (ZMod qs)) (Real.sqrt (n + 1)) := by
    intro α X hX
    have h1 := (abs_le.1 ((s.good α).aux_sym_9005 X hX)).2
    have h2 := log_le_lem_34 (lt_of_lt_of_le one_pos hh) hη hW (aux_le_lem_5636 η (1 / 20) n h₀) α sc.n
    have h3 : aux_sym_2804 ((s.ζ α).Y X) ^ 2 ≤ n + 1 := by
      have := mul_le_of_le_one_right (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hl
      linarith
    show aux_sym_2804 ((s.ζ α).Y X) ≤ _
    exact (le_abs_self _).trans (Real.abs_le_sqrt h3)
  have hpi := aux_sym_7087.aux_decl_151 hcell
  unfold aux_sym_1607
  split_ifs with hX
  · have hy := s.aux_sym_3679 _ hX.choose_spec
    have hp := hpi _ hX.choose_spec
    have hz : (AuxStruct302.aux_decl_151 fun _ : auxDef_13603 Φ (1 / 20) n h₀ × Fin (n + 1) => (AuxNs207.aux_sym_256 : AuxStruct302 w (ZMod qs))).Y
        hX.choose = 0 := eq_zero_of_finset_lem_48 _
    have hsum : ∑ _ : auxDef_13603 Φ (1 / 20) n h₀ × Fin (n + 1), Real.sqrt (n + 1) ^ 2 =
        Fintype.card (auxDef_13603 Φ (1 / 20) n h₀ × Fin (n + 1)) * ((n : ℝ) + 1) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sq_sqrt (by positivity)]
    rw [hz, hsum] at hp
    calc aux_sym_2804 (s.y.Y hX.choose) = dist (s.y.Y hX.choose) 0 := rfl
      _ ≤ dist (s.y.Y hX.choose) ((AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302).Y hX.choose) +
          dist ((AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302).Y hX.choose) 0 := dist_triangle _ _ _
      _ ≤ _ := add_le_add hy hp
  · positivity

end aux_sym_10207.AuxNs200.AuxNs5531.MeasureIntegrableNs22
