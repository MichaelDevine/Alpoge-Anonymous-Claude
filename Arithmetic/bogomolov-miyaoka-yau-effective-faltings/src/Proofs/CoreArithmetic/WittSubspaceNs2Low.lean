import Proofs.MatrixLinear.WittSubspaceNs2MatrixLinearPred22
import Proofs.WittSubspace.WittSubspaceNs2Iff

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module CoreArithmeticNs3662 NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

namespace CoreArithmeticNs1280

theorem low {K : Type} [Field K] {μ : Valuation K ℝ≥0} {θ φ : K} {ρ : ℝ} {w : ℕ} (h_ne_zero_hyp_2022 : θ ≠ 0) (hρ : 0 < ρ)
    (h1 : (μ θ : ℝ) * ρ ≤ 1) (h2 : μ (φ / θ ^ w) ≤ 1) : (μ φ : ℝ) * ρ ^ w ≤ 1 := by
  have e : μ φ = μ (φ / θ ^ w) * μ θ ^ w := by
    rw [← map_pow, ← map_mul, div_mul_cancel₀ _ (pow_ne_zero w h_ne_zero_hyp_2022)]
  rw [e, NNReal.coe_mul, NNReal.coe_pow, mul_assoc, ← mul_pow]
  exact mul_le_one₀ (by exact_mod_cast h2) (pow_nonneg (mul_nonneg (NNReal.coe_nonneg _) hρ.le) _)
    (pow_le_one₀ (mul_nonneg (NNReal.coe_nonneg _) hρ.le) h1)

end CoreArithmeticNs1280

theorem core_arithmetic_eq_lem_11980 : CoreArithmeticNs1280 := by
  intro hPL prop_fld_480 h_finrank_le_hyp_28 h_step_hyp_31214 hW hO F K _ _ _ _ _ _ n C X s N g ν b l W hP hgen hg val_fld_2744 h_log_ne_zero_hyp hC
  obtain ⟨G, T, h1, h2⟩ := hC
  obtain ⟨P⟩ := hPL.IsDisjointAbsPrimeEventuallyPred F
  have IsPolyCoeffNatDegLePred6 : deg_ne_lem X ≤ N := by have := hP.le; omega
  refine ⟨G, fun w hw j => (h1 w (val_fld_2744 w hw)).2 j, fun v β hA core_arithmetic_eq_lem_15176 => ?_⟩
  have h_ne_zero_hyp_1262 : ∀ x, v x = (β x : ℝ) := fun x => congrFun core_arithmetic_eq_lem_15176 x
  have h_card_hyp_180 : v (N.factorial : ArtinGaloisStruct462) = 1 := hA.witt_subspace_eq_lem_4 h_log_ne_zero_hyp
  have h_le_hyp_9822 : β (N.factorial : ArtinGaloisStruct462) = 1 := by
    have := h_card_hyp_180; rw [h_ne_zero_hyp_1262] at this; exact_mod_cast this
  have hvp : v (P.p l : ArtinGaloisStruct462) < 1 := hA.witt_subspace_lt_lem_6 (P.lt l)
  have h_step_hyp_47598 : β (P.p l : ArtinGaloisStruct462) < 1 := by
    have := hvp; rw [h_ne_zero_hyp_1262] at this; exact_mod_cast this
  have hp0 : P.p l ≠ 0 := (P.prime l).ne_zero
  obtain ⟨hCA, hCB⟩ := h2 v (fun a => hA.matrix_linear_le_lem_42 a)
  have matrix_linear_eq_lem_10600 : ∀ c, ∀ ρ > 0, ∀ μ, ArtinGaloisNs88 β X.x c ρ μ → ∃ θ : K, θ ≠ 0 ∧ (μ θ : ℝ) * ρ ≤ 1 ∧
      (∀ w ≥ 2, ∀ j, μ (G w j / θ ^ w) ≤ 1) ∧ ({φ ∈ μ.valuationSubring | C.WittSubspaceNs42 F φ} ∉ T →
        (∀ w ≥ 2, ∀ j, ∃ a, μ (G w j / θ ^ w - algebraMap ArtinGaloisStruct462 K a) < 1) ∧
        ∀ j : Fin (dim g 2), ν ≤ j → (μ (G 2 j) : ℝ) * ρ ^ 2 < 1) := by
    intro c ρ hρ μ hD
    obtain ⟨hL, -, hS⟩ := h_finrank_le_hyp_28 K X s b hP.branch v β N core_arithmetic_eq_lem_15176 IsPolyCoeffNatDegLePred6 c ρ hρ μ hD
    obtain ⟨θ, h_ne_zero_hyp_2022, h_mem_hyp_1158, h_le_hyp_9408, h_step_hyp_27948⟩ := hCB _ hL
    have hE := μ.isEquiv_valuation_valuationSubring
    refine ⟨θ, h_ne_zero_hyp_2022, ?_, fun w hw j => h_le_hyp_9408 w hw j, fun hT => ?_⟩
    · have := (hS 1 θ).1 h_mem_hyp_1158
      rwa [h_card_hyp_180, one_pow, one_mul, pow_one] at this
    · obtain ⟨h3, h4⟩ := h_step_hyp_27948 hT
      refine ⟨fun w hw j => ?_, fun j hj => ?_⟩
      · obtain ⟨a, ha⟩ := h3 w hw j
        exact ⟨a, hE.lt_one_iff_lt_one.2 ((ValuationSubring.mem_nonunits_iff _).1 ha)⟩
      · have := (hS 2 (G 2 j)).2 (h4 j hj)
        rwa [h_card_hyp_180, one_pow, one_mul] at this
  refine ⟨fun w hw => ?_, fun w hw j c ρ hρ μ hD => ?_, fun i => ?_⟩
  · have core_arithmetic_exists_lem_718 := val_fld_2744 w hw
    rw [← core_arithmetic_eq_lem_15176]
    refine hO K X s b hP.branch v β N w _ (P.p l) (G w) core_arithmetic_eq_lem_15176 IsPolyCoeffNatDegLePred6 h_card_hyp_180 hp0 hvp (by omega)
      (((prop_fld_480 K X).1 g w hgen hg core_arithmetic_exists_lem_718).2 _ (h1 w core_arithmetic_exists_lem_718).1) (h1 w core_arithmetic_exists_lem_718).1 (fun j c ρ hρ μ hD => ?_) (hCA w core_arithmetic_exists_lem_718)
    obtain ⟨θ, h_ne_zero_hyp_2022, h_le_hyp_10488, h_le_hyp_9408, -⟩ := matrix_linear_eq_lem_10600 c ρ hρ μ hD
    exact CoreArithmeticNs1280.low h_ne_zero_hyp_2022 hρ h_le_hyp_10488 (h_le_hyp_9408 w core_arithmetic_exists_lem_718 j)
  · obtain ⟨θ, h_ne_zero_hyp_2022, h_le_hyp_10488, h_le_hyp_9408, -⟩ := matrix_linear_eq_lem_10600 c ρ hρ μ hD
    exact CoreArithmeticNs1280.low h_ne_zero_hyp_2022 hρ h_le_hyp_10488 (h_le_hyp_9408 w (val_fld_2744 w hw) j)
  · have hR := h_step_hyp_31214 F K n C X s N b β (P.p l) T i hP hp0 h_step_hyp_47598
    refine ⟨hR.toFinset, fun ρ hρ h_step_hyp_4080 μ hD => ?_⟩
    have hT : {φ ∈ μ.valuationSubring | C.WittSubspaceNs42 F φ} ∉ T := fun h => h_step_hyp_4080 (hR.mem_toFinset.2 ⟨hρ, μ, hD, h⟩)
    obtain ⟨θ, h_ne_zero_hyp_2022, h_le_hyp_10488, h_le_hyp_9408, h_step_hyp_27948⟩ := matrix_linear_eq_lem_10600 (b i) ρ hρ μ hD
    obtain ⟨h3, h4⟩ := h_step_hyp_27948 hT
    refine ⟨fun w hw j j' => ?_, h4⟩
    have core_arithmetic_exists_lem_718 := val_fld_2744 w hw
    obtain ⟨a, ha⟩ := h3 w core_arithmetic_exists_lem_718 j
    obtain ⟨a', ha'⟩ := h3 w core_arithmetic_exists_lem_718 j'
    exact hW K X s b hP.branch β N w IsPolyCoeffNatDegLePred6 h_le_hyp_9822 (b i) ρ hρ μ hD θ (G w j) (G w j') a a' h_ne_zero_hyp_2022 h_le_hyp_10488
      (h_le_hyp_9408 w core_arithmetic_exists_lem_718 j) (h_le_hyp_9408 w core_arithmetic_exists_lem_718 j') ha ha'

end Arithmetic2.Parshin.WittSubspaceNs2
