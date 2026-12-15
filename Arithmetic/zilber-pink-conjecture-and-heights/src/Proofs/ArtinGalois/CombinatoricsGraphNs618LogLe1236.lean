module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart28
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart37
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois2424
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart66
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1124
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem log_le_lem_1236 {β T : ℝ} (hT : 100 ≤ T) (hβ : T ^ 39 ≤ β) :
    16 * 5 * Real.log (β * T ^ 61) ≤ 200 * Real.log (β * T) := by
  have val_fld_2864 : 0 < T := by linarith
  have h_ne_zero_hyp_1696 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have h_norm_hyp_30 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have h_eq_hyp_7130 : 39 * Real.log T ≤ Real.log β := by
    have := Real.log_le_log (by positivity) hβ
    rwa [Real.log_pow] at this
  rw [Real.log_mul h_ne_zero_hyp_1696.ne' (by positivity), Real.log_mul h_ne_zero_hyp_1696.ne' val_fld_2864.ne', Real.log_pow]
  push_cast
  linarith

theorem artin_galois_le_lem_3776 {β T k n : ℝ} (hT : 100 ≤ T) (hβ : 0 ≤ β) (core_arithmetic_exists_lem_758 : 0 ≤ k) (hk : k ≤ T) (core_arithmetic_le_lem_1142 : 0 ≤ n)
    (hn : n ≤ T) : k * (n * (β * (T ^ 50)⁻¹)) ≤ β / (2 * T) := by
  have val_fld_2864 : 0 < T := by linarith
  have matrix_linear_eq_lem_14132 : k * n ≤ T * T := mul_le_mul hk hn core_arithmetic_le_lem_1142 val_fld_2864.le
  have h1 : k * (n * (β * (T ^ 50)⁻¹)) ≤ T * T * (β * (T ^ 50)⁻¹) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right matrix_linear_eq_lem_14132 (by positivity)
  refine h1.trans ?_
  have h_step_hyp_13460 : 2 ≤ T ^ 47 := by
    have : (100 : ℝ) ≤ T ^ 47 := le_trans hT (le_self_pow₀ (by linarith) (by norm_num))
    linarith
  rw [div_eq_mul_inv, show T * T * (β * (T ^ 50)⁻¹) = β * (T * T * (T ^ 50)⁻¹) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hβ
  rw [show T ^ 50 = T * T * (T * T ^ 47) by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  exact inv_anti₀ (by positivity) (by nlinarith)

open Classical in
theorem artin_galois_le_lem_386 (hH : IsExpGaloisExistsPred L) : ∃ h_le_hyp_2566 : ℕ, 10 ≤ h_le_hyp_2566 ∧ ∀ c₂ : ℕ, h_le_hyp_2566 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA artinGaloisDef_970 : κ → ℕ) (S : κ → WittSubspaceNs8 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.PolynomialRingsNs1196 sc (q α) (fun τ' => (artinGaloisDef_316 σ (g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)) (S α) τ').convex_measure_eq_lem_2594))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (V : ∀ α, towerBound → Θ α) (Ps : Finset (CoreArithmeticNs226 L)) (s : κ → CoreArithmeticNs226 L → ℝ),
      ArtinGaloisNs1908 w c sc g σ iA artinGaloisDef_970 S q X V Ps s →
    ∀ U : ArtinGaloisStruct158 w c c₂ cF sc g σ iA artinGaloisDef_970 S q J X V Ps, letI := U.lv.prop_fld_1292; ∀ p (hp : p ∈ Ps),
      artinGaloisDef_1226 w J X V U.lv.MatrixLinearNs1282 s p ≤ artinGaloisDef_124 sc g iA Θ s p := by
  obtain ⟨a₁, ha₁, h₁⟩ := artin_galois_le_lem_1002 hH
  obtain ⟨a₂, -, h₂⟩ := artin_galois_le_lem_778 hH
  obtain ⟨a₃, -, h₃⟩ := artin_galois_le_lem_1006 hH
  refine ⟨max a₁ (max a₂ a₃), ha₁.trans (le_max_left _ _), ?_⟩
  intro c₂ hc₂ cF hcF
  obtain ⟨b₁, hb₁⟩ := h₁ c₂ ((le_max_left _ _).trans hc₂) cF hcF
  obtain ⟨b₂, hb₂⟩ := h₂ c₂ (((le_max_left _ _).trans (le_max_right _ _)).trans hc₂) cF hcF
  obtain ⟨b₃, h_ideal_exists_hyp⟩ := h₃ c₂ (((le_max_right _ _).trans (le_max_right _ _)).trans hc₂) cF hcF
  refine ⟨max 39 (max b₁ (max b₂ b₃)), ?_⟩
  intro c hc w sc g σ κ _ _ iA artinGaloisDef_970 S q _ J Θ _ _ _ X V Ps s hyp U
  have h_le_hyp_4626 : 39 ≤ c := (le_max_left _ _).trans hc
  have h_le_hyp_3616 : b₁ ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have h_le_hyp_1964 : b₂ ≤ c := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hc
  have h_le_hyp_8292 : b₃ ≤ c := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hc
  by_cases hσ : σ = 1
  · exact hb₁ c h_le_hyp_3616 w sc g σ κ iA artinGaloisDef_970 S q J Θ X V Ps s hyp hσ U
  intro p hp
  have e1 := ArtinGaloisNs910.artin_galois_prop_lem_2478 hyp U p hp
  have e2 := hb₂ c h_le_hyp_1964 w sc g σ κ iA artinGaloisDef_970 S q J Θ X V Ps s hyp hσ U p hp
  have matrix_linear_eq_lem_9940 := h_ideal_exists_hyp c h_le_hyp_8292 w sc g σ κ iA artinGaloisDef_970 S q J Θ X V Ps s hyp hσ U p hp
  have hT := sc.artin_galois_le_lem_1846
  have h_step_hyp_61750 : sc.T ^ c ≤ g.β := hyp.exp_eventually_lem_18.1.2.2.2.1
  have h_le_hyp_5216 : sc.T ^ 39 ≤ g.β := le_trans (pow_le_pow_right₀ (by linarith) h_le_hyp_4626) h_step_hyp_61750
  have h_ne_zero_hyp_1696 : 0 ≤ g.β := g.val_fld_5168.le
  have hP0 : (0 : ℝ) < ((p.1.P : ℕ) : ℝ) := by exact_mod_cast (p.1.P).2.pos
  have diff_on_diff_exists_lem_8 := log_le_lem_1236 hT h_le_hyp_5216
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ sc.n := by positivity
  have h_sum_hyp_8 := artin_galois_le_lem_3776 hT h_ne_zero_hyp_1696 (by positivity) hyp.card core_arithmetic_le_lem_1142 sc.combinatorics_graph_le_lem_3096
  have hD : ∑ α, (sc.n : ℝ) * (16 * Real.log (g.β * sc.T ^ 61) * (5 * expDef_36 g (iA α) / (artinGaloisDef_310 p : ℝ)) +
      g.β * (sc.T ^ 50)⁻¹) ≤
      ∑ α, 200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ) +
        g.β / (2 * sc.T) := by
    have hsplit : ∑ α, (sc.n : ℝ) * (16 * Real.log (g.β * sc.T ^ 61) * (5 * expDef_36 g (iA α) / (artinGaloisDef_310 p : ℝ)) +
        g.β * (sc.T ^ 50)⁻¹) = ∑ α, (16 * 5 * Real.log (g.β * sc.T ^ 61)) *
          (sc.n * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) +
        (Fintype.card κ : ℝ) * (sc.n * (g.β * (sc.T ^ 50)⁻¹)) := by
      rw [← smul_eq_mul (Fintype.card κ : ℝ), ← Finset.card_univ, Nat.cast_smul_eq_nsmul, ← Finset.sum_const,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [expDef_36, artinGaloisDef_310]
      ring
    rw [hsplit]
    refine add_le_add (Finset.sum_le_sum fun α _ => ?_) h_sum_hyp_8
    rw [show 200 * (sc.n : ℝ) * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ) =
      (200 * Real.log (g.β * sc.T)) * (sc.n * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) by ring]
    exact mul_le_mul_of_nonneg_right diff_on_diff_exists_lem_8 (by positivity)
  have hR : artinGaloisDef_124 sc g iA Θ s p = ∑ α, s α p * (Real.log (artinGaloisDef_310 p : ℝ) + 3 * g.η) +
      ∑ α, s α p * Real.log (Fintype.card (Θ α)) +
      ∑ α, 200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ) + g.β / sc.T := by
    simp only [artinGaloisDef_124, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [artinGaloisDef_310]
    ring
  have val_fld_2864 : 0 < sc.T := by linarith
  have hq : g.β / (4 * sc.T) + g.β / (2 * sc.T) ≤ g.β / sc.T := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) val_fld_2864]
    nlinarith [mul_pos val_fld_2864 val_fld_2864]
  rw [hR]
  linarith

theorem artin_galois_eq_lem_4450 (hH : IsExpGaloisExistsPred L) : IsCardGaloisExistsPred L := by
  obtain ⟨c₂, hc₂, hcap⟩ := artin_galois_le_lem_386 hH
  obtain ⟨cF, hcF, h_closed_hyp_32⟩ := artin_galois_le_lem_496 hH c₂ hc₂
  obtain ⟨c₁, hc₁⟩ := hcap c₂ le_rfl cF hcF
  obtain ⟨c₃, hc₃⟩ := h_closed_hyp_32 cF le_rfl
  refine ⟨max c₁ c₃, ?_⟩
  intro w sc g h_card_lt_hyp h_le_hyp_15252 σ κ _ _ hcard iA artinGaloisDef_970 h_eq_hyp_9116 S h_step_hyp_25648 h_eq_hyp_5212 hbelow q _ h_step_hyp_57970 J Θ _ _ _ h_sum_eq_hyp_52 X V hunif Ps
    hprimes s h_step_hyp_49260
  have hyp : ArtinGaloisNs1908 w (max c₁ c₃) sc g σ iA artinGaloisDef_970 S q X V Ps s :=
    ⟨h_card_lt_hyp, h_le_hyp_15252, hcard, h_eq_hyp_9116, h_step_hyp_25648, h_eq_hyp_5212, hbelow, h_step_hyp_57970, h_sum_eq_hyp_52, hunif, hprimes, h_step_hyp_49260⟩
  obtain ⟨U⟩ := hc₃ (max c₁ c₃) (le_max_right _ _) w sc g σ κ iA artinGaloisDef_970 S q J Θ X V Ps s hyp
  have htop := hc₁ (max c₁ c₃) (le_max_left _ _) w sc g σ κ iA artinGaloisDef_970 S q J Θ X V Ps s hyp U
  exact ⟨U.lv.witt_fld, U.lv.val_fld_5144, U.lv.val_fld_3410, U.lv.Z, U.lv.MatrixLinearNs1282, U.lv.deriv_norm_eventually_lem, U.lv.coreArithmeticDef_824, U.lv.fix, U.lv.abs_le_lem_2132, U.lv.approx,
    fun p hp => htop p hp⟩

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
