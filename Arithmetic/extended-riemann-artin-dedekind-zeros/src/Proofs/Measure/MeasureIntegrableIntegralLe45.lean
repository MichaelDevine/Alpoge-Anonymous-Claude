module

public import Proofs.Measure.MeasureGaloisNumberFieldEq115

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.AuxNs6105.AuxNs2470
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs205

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L} {sc : AuxStruct286} {c : ℕ} {B : ℝ}

theorem aux_le_lem_475 {m : ℕ} {a : aux_sym_4209 L} (ha : AuxNs5212 w sc c B m a) (hS : sc.ω.S.Nonempty) :
    sumDef_210 m a ≤ sc.T ^ 2 / 4 := by
  obtain ⟨-, hmn, g, hR, -, h_step_23016⟩ := ha
  obtain ⟨⟨-, ⟨-, aux_sym_4200, -⟩⟩, -, -, aux_sym_10160⟩ := hR
  have hβ := g.fld_2271
  have hη := g.fld_2681
  have hT := sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  set h_step_15254 : ℝ := (g.K : ℝ) * g.η with h_step_27655
  have h_step_45364 : 0 ≤ h_step_15254 := mul_nonneg (Nat.cast_nonneg _) hη.le
  have hle : g.β ≤ g.β * Real.exp h_step_15254 := le_mul_of_one_le_right hβ.le (Real.one_le_exp h_step_45364)
  have key : ∀ τ k, ∫ μ in Set.Ioi (0 : ℝ), (a τ k μ : ℝ) / μ ≤ h_step_15254 := by
    intro τ k
    have hg : Integrable ((Set.Ioc g.β (g.β * Real.exp h_step_15254)).indicator fun μ => μ⁻¹)
        (volume.restrict (Set.Ioi 0)) := by
      refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioc).restrict
      exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc g.β (g.β * Real.exp h_step_15254)) =>
        (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    calc ∫ μ in Set.Ioi (0 : ℝ), (a τ k μ : ℝ) / μ
        ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc g.β (g.β * Real.exp h_step_15254)).indicator (fun μ => μ⁻¹) μ := by
          refine integral_mono_of_nonneg ?_ hg ?_
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            exact div_nonneg (a τ k μ).2 (le_of_lt hμ)
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            by_cases h : a τ k μ = 0
            · simp only [h, NNReal.coe_zero, zero_div]
              exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (hβ.trans hx.1).le) μ
            · have hmem : ∃ i < g.K, μ ∈ g.aux_sym_2084 i := by
                by_contra hno
                simp only [not_exists, not_and] at hno
                exact h ((h_step_23016 τ).2.1.2 k μ hno)
              obtain ⟨i, h_step_47289, hi⟩ := hmem
              have aux_sym_7472 : μ ∈ Set.Ioc g.β (g.β * Real.exp h_step_15254) := by
                refine ⟨lt_of_le_of_lt ?_ hi.1, hi.2.trans ?_⟩
                · exact le_mul_of_one_le_right hβ.le
                    (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
                · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ.le
                  have : ((i : ℝ) + 1) ≤ g.K := by exact_mod_cast h_step_47289
                  exact mul_le_mul_of_nonneg_right this hη.le
              rw [Set.indicator_of_mem aux_sym_7472]
              have hμ0 : (0 : ℝ) < μ := hμ
              have aux_sym_4153 : (a τ k μ : ℝ) ≤ 1 := by exact_mod_cast (h_step_23016 τ).2.2 k μ
              dsimp only
              rw [div_eq_mul_inv]
              calc (a τ k μ : ℝ) * μ⁻¹ ≤ 1 * μ⁻¹ := by gcongr
                _ = μ⁻¹ := one_mul _
      _ = h_step_15254 := by
          rw [setIntegral_indicator measurableSet_Ioc,
            Set.inter_eq_right.2 (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hβ.le)),
            ← intervalIntegral.integral_of_le hle,
            integral_inv_of_pos hβ (mul_pos hβ (Real.exp_pos _)),
            mul_div_cancel_left₀ _ hβ.ne', Real.log_exp]
  have h_step_50894 : h_step_15254 ≤ Real.log sc.T := by
    calc h_step_15254 = Real.log (Real.exp h_step_15254) := (Real.log_exp _).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos _) aux_sym_4200
  have h_step_31917 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
  have h_step_25893 : (m : ℝ) ≤ sc.T := by
    obtain ⟨P, hP⟩ := hS
    have h7 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.aux_sym_9979 P hP
    have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
    have h_step_8188 : 1 ≤ Real.log sc.Y := by
      have he : Real.exp 1 ≤ sc.Y := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log sc.Y := Real.log_le_log (Real.exp_pos _) he
    have hmn' : (m : ℝ) ≤ sc.n := by exact_mod_cast hmn
    have aux_sym_1930 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    calc (m : ℝ) ≤ sc.n := hmn'
      _ ≤ sc.n * Real.log sc.Y := le_mul_of_one_le_right aux_sym_1930 h_step_8188
      _ ≤ sc.T := sc.log_fld_46
  have hcard : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [w.finrank_card_eq_lem, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have hdc : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.card_le_lem_138
  have h_step_504 : 64 * (Fintype.card w.D : ℝ) ^ 2 ≤ sc.T := by
    set d : ℝ := (Fintype.card w.D : ℝ) with hd
    have h_step_5507 : d ^ 10 ≤ sc.T := (pow_le_pow_left₀ (by linarith) hdc 10).trans aux_sym_10160
    rcases Nat.lt_or_ge (Fintype.card w.D) 2 with h2 | h2
    · have : Fintype.card w.D = 1 := by have := w.card_le_lem_2; omega
      rw [hd, this]
      norm_num
      linarith
    · have h2' : (2 : ℝ) ≤ d := by rw [hd]; exact_mod_cast h2
      have h_step_21241 : (256 : ℝ) ≤ d ^ 8 := by
        calc (256 : ℝ) = 2 ^ 8 := by norm_num
          _ ≤ d ^ 8 := pow_le_pow_left₀ (by norm_num) h2' 8
      have : 64 * d ^ 2 ≤ d ^ 10 := by
        have aux_sym_5488 : 0 ≤ d ^ 2 := sq_nonneg d
        calc 64 * d ^ 2 ≤ d ^ 8 * d ^ 2 := by nlinarith
          _ = d ^ 10 := by ring
      linarith
  have h_step_6280 : 4 * (Fintype.card w.D : ℝ) * Real.log sc.T ≤ sc.T := by
    set d : ℝ := (Fintype.card w.D : ℝ) with hd
    have hs0 : 0 < Real.sqrt sc.T := Real.sqrt_pos.2 aux_sym_4786
    have aux_sym_5417 : Real.log sc.T ≤ 2 * Real.sqrt sc.T := by
      have h1 := Real.log_le_sub_one_of_pos hs0
      rw [Real.log_sqrt aux_sym_4786.le] at h1
      linarith
    have h_step_21241 : 8 * d ≤ Real.sqrt sc.T := by
      have := Real.sqrt_le_sqrt h_step_504
      rwa [show 64 * d ^ 2 = (8 * d) ^ 2 by ring, Real.sqrt_sq (by linarith)] at this
    have hss : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt aux_sym_4786.le
    calc 4 * d * Real.log sc.T ≤ 4 * d * (2 * Real.sqrt sc.T) :=
          mul_le_mul_of_nonneg_left aux_sym_5417 (by linarith)
      _ = (8 * d) * Real.sqrt sc.T := by ring
      _ ≤ Real.sqrt sc.T * Real.sqrt sc.T := mul_le_mul_of_nonneg_right h_step_21241 hs0.le
      _ = sc.T := hss
  have h_step_30031 : ∀ τ, integralNnrealFinsetDef_3 m (a τ) ≤ sc.T * Real.log sc.T := by
    intro τ
    unfold integralNnrealFinsetDef_3
    calc ∑ k ∈ Finset.range m, ∫ μ in Set.Ioi (0 : ℝ), (a τ k μ : ℝ) / μ
        ≤ ∑ _k ∈ Finset.range m, Real.log sc.T :=
          Finset.sum_le_sum fun k _ => (key τ k).trans h_step_50894
      _ = m * Real.log sc.T := by simp
      _ ≤ sc.T * Real.log sc.T := mul_le_mul_of_nonneg_right h_step_25893 h_step_31917
  unfold sumDef_210
  calc ∑ τ, integralNnrealFinsetDef_3 m (a τ) ≤ ∑ h_step_19962 : L ≃ₐ[ℚ] L, sc.T * Real.log sc.T :=
        Finset.sum_le_sum fun τ _ => h_step_30031 τ
    _ = (Fintype.card w.D : ℝ) * (sc.T * Real.log sc.T) := by
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    _ ≤ sc.T ^ 2 / 4 := by nlinarith

end aux_sym_10207.AuxNs205.AuxNs6105.AuxNs2470
