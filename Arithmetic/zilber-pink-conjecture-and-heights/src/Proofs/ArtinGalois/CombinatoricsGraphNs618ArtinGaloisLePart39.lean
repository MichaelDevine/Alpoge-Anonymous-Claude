module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1158
public import Proofs.ArtinGalois.CombinatoricsGraphNs618FinrankCardLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.WittSubspaceNs138.ArtinGaloisNs2222
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_2740 {d T β Y τ q : ℝ} {n c : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hd : d ≤ T) (core_arithmetic_exists_lem_828 : 0 ≤ d)
    (hc : 1 ≤ c) (hn1 : 1 ≤ n) (hY : 1 ≤ Y ^ n) (hq : Y ^ n * (β * T) ^ (c * (n + 1)) ≤ q) (hτ : β⁻¹ ≤ τ) :
    10 * d * Y ^ n ≤ τ * q := by
  have hB1 : 1 ≤ β * T := by nlinarith
  have matrix_linear_eq_lem_5150 : 2 ≤ c * (n + 1) := by
    have := Nat.mul_le_mul hc (show 2 ≤ n + 1 by omega)
    omega
  have deriv_coeff_nat_deg_le_lem_6 : (β * T) ^ 2 ≤ (β * T) ^ (c * (n + 1)) := pow_le_pow_right₀ hB1 matrix_linear_eq_lem_5150
  have h1 : 10 * d ≤ T * T := by nlinarith
  have h2 : T * T * β ≤ (β * T) ^ 2 := by
    have : β ≤ β * β := by nlinarith
    have h_step_hyp_26376 : 0 ≤ T * T := by positivity
    nlinarith
  have h_step_hyp_48100 : 10 * d * β ≤ (β * T) ^ (c * (n + 1)) := by nlinarith
  have h_ne_zero_hyp_1696 : 0 < β := by linarith
  have h_mem_hyp_2608 : 0 ≤ Y ^ n := by linarith
  have polynomial_rings_eq_lem_1442 : 0 ≤ q := le_trans (mul_nonneg h_mem_hyp_2608 (pow_nonneg (by linarith) _)) hq
  calc 10 * d * Y ^ n = β⁻¹ * (Y ^ n * (10 * d * β)) := by field_simp
    _ ≤ β⁻¹ * (Y ^ n * (β * T) ^ (c * (n + 1))) := by gcongr
    _ ≤ β⁻¹ * q := by gcongr
    _ ≤ τ * q := by gcongr

theorem artin_galois_le_lem_3420 {B Y Γ q sd A : ℝ} {n j c cH : ℕ} (hB : 100 ≤ B) (hY : 1 ≤ Y ^ n) (h_norm_hyp_6 : 1 ≤ Γ)
    (h_le_hyp_15406 : Γ ≤ B ^ 4) (hj : j ≤ 2 * n + 1) (hc : 30 * cH + 40 ≤ c) (hA : A ≤ Y ^ n * B ^ (30 * cH))
    (hq : Y ^ n * B ^ (c * (n + 1)) ≤ q) (hs : q - Γ ^ (n + 3) * Γ ^ j ≤ sd * Γ ^ j) : A ≤ sd := by
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 ≤ B := by linarith
  have h_lt_hyp_166 : 0 < Γ ^ j := pow_pos (by linarith) _
  have h_sum_le_hyp_66 : Γ ^ j ≤ B ^ (8 * n + 4) := by
    calc Γ ^ j ≤ (B ^ 4) ^ j := pow_le_pow_left₀ (by linarith) h_le_hyp_15406 _
      _ = B ^ (4 * j) := by rw [← pow_mul]
      _ ≤ B ^ (8 * n + 4) := pow_le_pow_right₀ hB1 (by omega)
  have h_le_hyp_6126 : Γ ^ (n + 3) ≤ B ^ (4 * n + 12) := by
    calc Γ ^ (n + 3) ≤ (B ^ 4) ^ (n + 3) := pow_le_pow_left₀ (by linarith) h_le_hyp_15406 _
      _ = B ^ (4 * n + 12) := by rw [← pow_mul]; ring_nf
  have val_fld_2826 : B ^ (30 * cH) * B ^ (8 * n + 4) ≤ B ^ (30 * cH + 12 * n + 16) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hB1 (by omega)
  have val_fld_1674 : B ^ (4 * n + 12) * B ^ (8 * n + 4) ≤ B ^ (30 * cH + 12 * n + 16) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hB1 (by omega)
  have h_step_hyp_4904 : 0 ≤ B ^ (30 * cH + 12 * n + 16) := pow_nonneg hB0 _
  have val_fld_2138 : 2 * B ^ (30 * cH + 12 * n + 16) ≤ B ^ (c * (n + 1)) := by
    have h1 : B ^ (30 * cH + 12 * n + 16 + 1) ≤ B ^ (c * (n + 1)) := by
      apply pow_le_pow_right₀ hB1
      have : 12 * n ≤ c * n := Nat.mul_le_mul_right _ (by omega)
      have : c * (n + 1) = c * n + c := by ring
      omega
    have h2 : 2 * B ^ (30 * cH + 12 * n + 16) ≤ B ^ (30 * cH + 12 * n + 16 + 1) := by
      rw [pow_succ B (30 * cH + 12 * n + 16), mul_comm (B ^ (30 * cH + 12 * n + 16)) B]
      exact mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ B by linarith) h_step_hyp_4904
    exact h2.trans h1
  have h_mem_hyp_2608 : 0 ≤ Y ^ n := by linarith
  have linear_recurrence_eq_lem_486 : A * Γ ^ j ≤ Y ^ n * B ^ (30 * cH + 12 * n + 16) := by
    calc A * Γ ^ j ≤ Y ^ n * B ^ (30 * cH) * B ^ (8 * n + 4) := by
          apply mul_le_mul hA h_sum_le_hyp_66 h_lt_hyp_166.le (mul_nonneg h_mem_hyp_2608 (pow_nonneg hB0 _))
      _ = Y ^ n * (B ^ (30 * cH) * B ^ (8 * n + 4)) := by ring
      _ ≤ Y ^ n * B ^ (30 * cH + 12 * n + 16) := by gcongr
  have linear_recurrence_eq_lem_500 : Γ ^ (n + 3) * Γ ^ j ≤ Y ^ n * B ^ (30 * cH + 12 * n + 16) := by
    calc Γ ^ (n + 3) * Γ ^ j ≤ B ^ (4 * n + 12) * B ^ (8 * n + 4) :=
          mul_le_mul h_le_hyp_6126 h_sum_le_hyp_66 h_lt_hyp_166.le (pow_nonneg hB0 _)
      _ ≤ B ^ (30 * cH + 12 * n + 16) := val_fld_1674
      _ ≤ Y ^ n * B ^ (30 * cH + 12 * n + 16) := le_mul_of_one_le_left h_step_hyp_4904 hY
  have linear_recurrence_eq_lem_320 : 2 * (Y ^ n * B ^ (30 * cH + 12 * n + 16)) ≤ q := by
    calc 2 * (Y ^ n * B ^ (30 * cH + 12 * n + 16)) = Y ^ n * (2 * B ^ (30 * cH + 12 * n + 16)) := by ring
      _ ≤ Y ^ n * B ^ (c * (n + 1)) := by gcongr
      _ ≤ q := hq
  have key : A * Γ ^ j ≤ sd * Γ ^ j := by linarith
  exact le_of_mul_le_mul_right key h_lt_hyp_166

theorem log_le_lem_190 {d T : ℝ} {sd q : ℕ} (core_arithmetic_exists_lem_828 : 0 ≤ d) (hle : sd ≤ q) (hq : d * Real.log q ≤ T) (hT : 1 ≤ T) :
    d * Real.log sd ≤ T ^ 30 := by
  have h_le_hyp_14986 : T ≤ T ^ 30 := le_self_pow₀ hT (by norm_num)
  rcases Nat.eq_zero_or_pos sd with h0 | h0
  · rw [h0]; simp only [Nat.cast_zero, Real.log_zero, mul_zero]; linarith
  · have diff_on_diff_exists_lem_8 : Real.log (sd : ℝ) ≤ Real.log q := Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hle)
    nlinarith [mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 core_arithmetic_exists_lem_828]

theorem artin_galois_le_lem_3710 (cH c₂ cF : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA artinGaloisDef_970 : κ → ℕ) (S : κ → WittSubspaceNs8 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)]
      (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (V : ∀ α, towerBound → Θ α) (Ps : Finset (CoreArithmeticNs226 L)) (s : κ → CoreArithmeticNs226 L → ℝ),
      ArtinGaloisNs1908 w c sc g σ iA artinGaloisDef_970 S q X V Ps s →
      (∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) →
    ∀ sc₂ : CoreArithmeticNs3364, IsArtinGaloisLePred184 w sc sc₂ g c₂ cF →
      (∀ α, 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc₂.τ * q α) ∧
      (∀ x : Ps × κ × Fin (2 * sc.n + 1),
        sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ absDef_88 (Ps := Ps) g sc.T sc.n q (Sum.inr x) ∧
        (Fintype.card w.D : ℝ) * Real.log (absDef_88 (Ps := Ps) g sc.T sc.n q (Sum.inr x)) ≤ sc₂.T) ∧
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Fintype.card (ArtinGaloisStruct538 κ Ps sc.n) ≤ sc.T ^ 5 ∧
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ sc.T := by
  refine ⟨30 * cH + 40, ?_⟩
  intro c hc w sc g σ κ _ _ iA artinGaloisDef_970 S q _ Θ _ _ X V Ps s h h_log_hyp_70 sc₂ hI
  obtain ⟨⟨⟨_, _⟩, _, _, h_step_hyp_38610, h_le_hyp_10894, _, _, _, _⟩, _, _, prop_fld_2202⟩ := h.exp_eventually_lem_18
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := (one_le_pow₀ val_fld_5822).trans h_step_hyp_38610
  have hB : (100 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hB1 : (1 : ℝ) ≤ g.β * sc.T := by linarith
  have h_le_hyp_11400 : sc.lo ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra coeff_ne_zero_of_val_lem
      rw [Finset.not_nonempty_iff_eq_empty] at coeff_ne_zero_of_val_lem
      have h1 := sc.ω.artin_galois_eq_of_sum_lem_26
      rw [coeff_ne_zero_of_val_lem, Finset.sum_empty] at h1
      norm_num at h1
    exact (sc.computable_exists_lem_38 P hP).1.trans (sc.computable_exists_lem_38 P hP).2
  have hY : (100 : ℝ) ≤ sc.Y := by
    have h1 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ hB1 (by omega)
    linarith
  have h_step_hyp_32994 : (1 : ℝ) ≤ sc.Y ^ sc.n := one_le_pow₀ (by linarith)
  have h_le_hyp_6058 : (100 : ℝ) ≤ w.artinGaloisDef_1328 := w.val_fld_6436.hundred
  have hdc : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.val_fld_6436.convex_measure_le_lem_1108
  have h_lt_hyp_1864 : w.artinGaloisDef_1328 ≤ sc.T := (le_self_pow₀ (by linarith) (by norm_num)).trans prop_fld_2202
  have h_step_hyp_60940 : (Fintype.card w.D : ℝ) ≤ sc.T := hdc.trans h_lt_hyp_1864
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hcf : Fintype.card w.D = Module.finrank ℚ L := (Module.finrank_eq_card_basis w.b).symm
  have h_card_eq_hyp_70 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, hcf]
  have hn : (sc.n : ℝ) ≤ sc.T := by
    have he : Real.exp 1 ≤ sc.Y := by linarith [Real.exp_one_lt_d9]
    have hl : (1 : ℝ) ≤ Real.log sc.Y := by
      have := Real.log_le_log (Real.exp_pos 1) he
      rwa [Real.log_exp] at this
    have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    have := sc.log_le_fld_60
    nlinarith
  have hT₂ : sc₂.T = sc.T ^ 30 := hI.1.2.2.2.2
  have hτ₂ : g.β⁻¹ ≤ sc₂.τ := hI.2.2.1.2.1
  refine ⟨fun α => artin_galois_le_lem_2740 h_le_hyp_13692 h_le_hyp_2972 h_step_hyp_60940 core_arithmetic_exists_lem_828 (by omega) sc.core_arithmetic_le_lem_838 h_step_hyp_32994 (h.side α) hτ₂, ?_, ?_, ?_⟩
  · rintro ⟨p, α, j⟩
    have hP2 : 2 ≤ artinGaloisDef_310 p.1 := (p.1.1.P).2.two_le
    have h_step_hyp_50318 : ((artinGaloisDef_310 p.1 : ℕ) : ℝ) ≤ sc.T := h.artin_galois_le_lem_2970 p.1 p.2
    have hX1 : 1 < artinGaloisDef_1158 g sc.T := by
      unfold artinGaloisDef_1158
      have : g.β * sc.T ≤ (g.β * sc.T) ^ 3 := le_self_pow₀ hB1 (by norm_num)
      linarith
    obtain ⟨h_step_hyp_4842, h_le_hyp_8146, -⟩ := core_arithmetic_le_lem_6390 hP2 hX1
    have h_norm_hyp_6 : (1 : ℝ) ≤ coreArithmeticDef_870 (artinGaloisDef_310 p.1) (artinGaloisDef_1158 g sc.T) := le_trans hX1.le h_step_hyp_4842
    have h_le_hyp_15406 : (coreArithmeticDef_870 (artinGaloisDef_310 p.1) (artinGaloisDef_1158 g sc.T) : ℝ) ≤ (g.β * sc.T) ^ 4 := by
      have h_step_hyp_44922 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) h_le_hyp_2972
      have h1 : ((artinGaloisDef_310 p.1 : ℕ) : ℝ) * artinGaloisDef_1158 g sc.T ≤ (g.β * sc.T) * (g.β * sc.T) ^ 3 := by
        unfold artinGaloisDef_1158
        exact mul_le_mul_of_nonneg_right (h_step_hyp_50318.trans h_step_hyp_44922) (pow_nonneg (by linarith) _)
      have h2 : (g.β * sc.T) * (g.β * sc.T) ^ 3 = (g.β * sc.T) ^ 4 := by ring
      linarith
    have hq : absDef_88 (Ps := Ps) g sc.T sc.n q (Sum.inr (p, α, j)) =
        coreArithmeticDef_1414 (artinGaloisDef_310 p.1) (artinGaloisDef_1158 g sc.T) sc.n (q α) (j.1 + 1) := rfl
    rw [hq]
    obtain ⟨hb1, hb2⟩ := core_arithmetic_le_lem_444 (artinGaloisDef_310 p.1) (artinGaloisDef_1158 g sc.T) sc.n (q α) (j.1 + 1)
    have hS : (coreArithmeticDef_696 (artinGaloisDef_310 p.1) (artinGaloisDef_1158 g sc.T) sc.n : ℝ) =
        (coreArithmeticDef_870 (artinGaloisDef_310 p.1) (artinGaloisDef_1158 g sc.T) : ℝ) ^ (sc.n + 3) := by
      simp [coreArithmeticDef_696]
    rw [hS] at hb2
    have hj : j.1 + 1 ≤ 2 * sc.n + 1 := j.2
    refine ⟨?_, ?_⟩
    · have h_le_hyp_3288 : (g.β * sc₂.T) ^ cH ≤ (g.β * sc.T) ^ (30 * cH) := by
        rw [hT₂, pow_mul]
        apply pow_le_pow_left₀ (mul_nonneg (by linarith) (pow_nonneg (by linarith) _))
        have : g.β ≤ g.β ^ 30 := le_self_pow₀ h_le_hyp_2972 (by norm_num)
        calc g.β * sc.T ^ 30 ≤ g.β ^ 30 * sc.T ^ 30 :=
              mul_le_mul_of_nonneg_right this (pow_nonneg (by linarith) _)
          _ = (g.β * sc.T) ^ 30 := (mul_pow g.β sc.T 30).symm
      have hA : sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (30 * cH) :=
        mul_le_mul_of_nonneg_left h_le_hyp_3288 (by linarith)
      push_cast at hb2
      exact artin_galois_le_lem_3420 hB h_step_hyp_32994 h_norm_hyp_6 h_le_hyp_15406 hj hc hA (h.side α) hb2
    · rw [hT₂]
      have hle : coreArithmeticDef_1414 (artinGaloisDef_310 p.1) (artinGaloisDef_1158 g sc.T) sc.n (q α) (j.1 + 1) ≤ q α := by
        have hpos : 0 < coreArithmeticDef_870 (artinGaloisDef_310 p.1) (artinGaloisDef_1158 g sc.T) := by exact_mod_cast (lt_of_lt_of_le one_pos h_norm_hyp_6)
        have : 1 ≤ coreArithmeticDef_870 (artinGaloisDef_310 p.1) (artinGaloisDef_1158 g sc.T) ^ (j.1 + 1) := Nat.one_le_pow _ _ hpos
        exact (Nat.le_mul_of_pos_right _ this).trans hb1
      exact log_le_lem_190 core_arithmetic_exists_lem_828 hle (h_log_hyp_70 α) val_fld_5822
  · have h_le_hyp_12366 : (10 : ℝ) ^ 20 ≤ sc.T := by
      have : (100 : ℝ) ^ 10 ≤ w.artinGaloisDef_1328 ^ 10 := pow_le_pow_left₀ (by norm_num) h_le_hyp_6058 10
      norm_num at this ⊢
      linarith
    have hdr : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10) := by
      have hc0 : (0 : ℝ) ≤ w.artinGaloisDef_1328 := by linarith
      have h1 : w.artinGaloisDef_1328 = (w.artinGaloisDef_1328 ^ 10) ^ ((1 : ℝ) / 10) := by
        have := Real.pow_rpow_inv_natCast hc0 (n := 10) (by norm_num)
        rw [Nat.cast_ofNat] at this
        rw [one_div]; exact this.symm
      rw [← hcf]
      calc (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := hdc
        _ = (w.artinGaloisDef_1328 ^ 10) ^ ((1 : ℝ) / 10) := h1
        _ ≤ sc.T ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow (pow_nonneg hc0 _) prop_fld_2202 (by norm_num)
    rw [h_card_eq_hyp_70, hcf]
    exact h.finrank_card_le_lem_24 h_le_hyp_12366 hdr hn
  · rw [h_card_eq_hyp_70]; exact h_step_hyp_60940

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.WittSubspaceNs138.ArtinGaloisNs2222
