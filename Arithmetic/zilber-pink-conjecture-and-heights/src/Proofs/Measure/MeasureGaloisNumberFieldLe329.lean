module
public import Proofs.Measure.MeasureGaloisNumberFieldLe341
public import Proofs.Measure.MeasureGaloisNumberFieldLe359
public import Proofs.Measure.MeasureGaloisNumberField326
public import Proofs.Measure.MeasureGaloisNumberFieldInjective3
public import Proofs.Measure.MeasureGaloisNumberField297
public import Proofs.Finset.LogFinsetCardNonempty2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem log_le_lem_665 {β T : ℝ} (hT : 100 ≤ T) (hβ : T ^ 39 ≤ β) :
    16 * 5 * Real.log (β * T ^ 61) ≤ 200 * Real.log (β * T) := by
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_45916 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have h_step_10141 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have h_step_41027 : 39 * Real.log T ≤ Real.log β := by
    have := Real.log_le_log (by positivity) hβ
    rwa [Real.log_pow] at this
  rw [Real.log_mul h_step_45916.ne' (by positivity), Real.log_mul h_step_45916.ne' aux_sym_4786.ne', Real.log_pow]
  push_cast
  linarith

theorem aux_le_lem_10640 {β T k n : ℝ} (hT : 100 ≤ T) (hβ : 0 ≤ β) (aux_sym_6142 : 0 ≤ k) (hk : k ≤ T) (aux_sym_1930 : 0 ≤ n)
    (hn : n ≤ T) : k * (n * (β * (T ^ 50)⁻¹)) ≤ β / (2 * T) := by
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_11025 : k * n ≤ T * T := mul_le_mul hk hn aux_sym_1930 aux_sym_4786.le
  have h1 : k * (n * (β * (T ^ 50)⁻¹)) ≤ T * T * (β * (T ^ 50)⁻¹) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right aux_sym_11025 (by positivity)
  refine h1.trans ?_
  have h_step_11858 : 2 ≤ T ^ 47 := by
    have : (100 : ℝ) ≤ T ^ 47 := le_trans hT (le_self_pow₀ (by linarith) (by norm_num))
    linarith
  rw [div_eq_mul_inv, show T * T * (β * (T ^ 50)⁻¹) = β * (T * T * (T ^ 50)⁻¹) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hβ
  rw [show T ^ 50 = T * T * (T * T ^ 47) by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  exact inv_anti₀ (by positivity) (by nlinarith)

open Classical in
theorem alg_hom_finset_le_lem_2 (hH : expNnrealDef_4 L) : ∃ h_step_9426 : ℕ, 10 ≤ h_step_9426 ∧ ∀ c₂ : ℕ, h_step_9426 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA aux_sym_6470 : κ → ℕ) (S : κ → AuxNs38 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.AuxNs3532 sc (q α) (fun τ' => (algHomDef_44 σ (g.aux_sym_4361 (iA α) (aux_sym_6470 α)) (S α) τ').aux_sym_3831))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (V : ∀ α, aux_sym_1797 → Θ α) (Ps : Finset (aux_sym_360 L)) (s : κ → aux_sym_360 L → ℝ),
      AuxNs4173 w c sc g σ iA aux_sym_6470 S q X V Ps s →
    ∀ U : AlgHomFinsetStruct w c c₂ cF sc g σ iA aux_sym_6470 S q J X V Ps, letI := U.lv.h_step_30265; ∀ p (hp : p ∈ Ps),
      algHomNnrealDef_11 w J X V U.lv.aux_sym_4990 s p ≤ expLogCardDef sc g iA Θ s p := by
  obtain ⟨a₁, ha₁, h₁⟩ := alg_hom_finset_le_lem_6 hH
  obtain ⟨a₂, -, h₂⟩ := alg_hom_finset_le_lem_5 hH
  obtain ⟨a₃, -, h₃⟩ := alg_hom_finset_le_lem_7 hH
  refine ⟨max a₁ (max a₂ a₃), ha₁.trans (le_max_left _ _), ?_⟩
  intro c₂ hc₂ cF hcF
  obtain ⟨b₁, hb₁⟩ := h₁ c₂ ((le_max_left _ _).trans hc₂) cF hcF
  obtain ⟨b₂, hb₂⟩ := h₂ c₂ (((le_max_left _ _).trans (le_max_right _ _)).trans hc₂) cF hcF
  obtain ⟨b₃, h_step_49465⟩ := h₃ c₂ (((le_max_right _ _).trans (le_max_right _ _)).trans hc₂) cF hcF
  refine ⟨max 39 (max b₁ (max b₂ b₃)), ?_⟩
  intro c hc w sc g σ κ _ _ iA aux_sym_6470 S q _ J Θ _ _ _ X V Ps s hyp U
  have h_step_16768 : 39 ≤ c := (le_max_left _ _).trans hc
  have h_step_13134 : b₁ ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have h_step_7245 : b₂ ≤ c := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hc
  have h_step_29730 : b₃ ≤ c := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hc
  by_cases hσ : σ = 1
  · exact hb₁ c h_step_13134 w sc g σ κ iA aux_sym_6470 S q J Θ X V Ps s hyp hσ U
  intro p hp
  have e1 := MeasureGaloisNs63.of_alg_hom_finset_lem_12 hyp U p hp
  have e2 := hb₂ c h_step_7245 w sc g σ κ iA aux_sym_6470 S q J Θ X V Ps s hyp hσ U p hp
  have aux_sym_7858 := h_step_49465 c h_step_29730 w sc g σ κ iA aux_sym_6470 S q J Θ X V Ps s hyp hσ U p hp
  have hT := sc.aux_sym_5686
  have h_step_54648 : sc.T ^ c ≤ g.β := hyp.aux_sym_7415.1.2.2.2.1
  have h_step_18690 : sc.T ^ 39 ≤ g.β := le_trans (pow_le_pow_right₀ (by linarith) h_step_16768) h_step_54648
  have h_step_45916 : 0 ≤ g.β := g.fld_2271.le
  have hP0 : (0 : ℝ) < ((p.1.P : ℕ) : ℝ) := by exact_mod_cast (p.1.P).2.pos
  have aux_sym_5417 := log_le_lem_665 hT h_step_18690
  have aux_sym_1930 : (0 : ℝ) ≤ sc.n := by positivity
  have h_step_1806 := aux_le_lem_10640 hT h_step_45916 (by positivity) hyp.card aux_sym_1930 sc.aux_le_lem_10431
  have hD : ∑ α, (sc.n : ℝ) * (16 * Real.log (g.β * sc.T ^ 61) * (5 * expDef_47 g (iA α) / (aux_sym_1974 p : ℝ)) +
      g.β * (sc.T ^ 50)⁻¹) ≤
      ∑ α, 200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ) +
        g.β / (2 * sc.T) := by
    have hsplit : ∑ α, (sc.n : ℝ) * (16 * Real.log (g.β * sc.T ^ 61) * (5 * expDef_47 g (iA α) / (aux_sym_1974 p : ℝ)) +
        g.β * (sc.T ^ 50)⁻¹) = ∑ α, (16 * 5 * Real.log (g.β * sc.T ^ 61)) *
          (sc.n * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) +
        (Fintype.card κ : ℝ) * (sc.n * (g.β * (sc.T ^ 50)⁻¹)) := by
      rw [← smul_eq_mul (Fintype.card κ : ℝ), ← Finset.card_univ, Nat.cast_smul_eq_nsmul, ← Finset.sum_const,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [expDef_47, aux_sym_1974]
      ring
    rw [hsplit]
    refine add_le_add (Finset.sum_le_sum fun α _ => ?_) h_step_1806
    rw [show 200 * (sc.n : ℝ) * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ) =
      (200 * Real.log (g.β * sc.T)) * (sc.n * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) by ring]
    exact mul_le_mul_of_nonneg_right aux_sym_5417 (by positivity)
  have hR : expLogCardDef sc g iA Θ s p = ∑ α, s α p * (Real.log (aux_sym_1974 p : ℝ) + 3 * g.η) +
      ∑ α, s α p * Real.log (Fintype.card (Θ α)) +
      ∑ α, 200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ) + g.β / sc.T := by
    simp only [expLogCardDef, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [aux_sym_1974]
    ring
  have aux_sym_4786 : 0 < sc.T := by linarith
  have hq : g.β / (4 * sc.T) + g.β / (2 * sc.T) ≤ g.β / sc.T := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) aux_sym_4786]
    nlinarith [mul_pos aux_sym_4786 aux_sym_4786]
  rw [hR]
  linarith

theorem aux_lem_14404 (hH : expNnrealDef_4 L) : galoisNumberFieldAlgHomDef_7 L := by
  obtain ⟨c₂, hc₂, hcap⟩ := alg_hom_finset_le_lem_2 hH
  obtain ⟨cF, hcF, h_step_10179⟩ := alg_hom_finset_le_lem_4 hH c₂ hc₂
  obtain ⟨c₁, hc₁⟩ := hcap c₂ le_rfl cF hcF
  obtain ⟨c₃, hc₃⟩ := h_step_10179 cF le_rfl
  refine ⟨max c₁ c₃, ?_⟩
  intro w sc g h_step_4520 h_step_55422 σ κ _ _ hcard iA aux_sym_6470 h_step_52232 S h_step_22666 h_step_30186 hbelow q _ h_step_51285 J Θ _ _ _ h_step_54147 X V hunif Ps
    hprimes s h_step_43589
  have hyp : AuxNs4173 w (max c₁ c₃) sc g σ iA aux_sym_6470 S q X V Ps s :=
    ⟨h_step_4520, h_step_55422, hcard, h_step_52232, h_step_22666, h_step_30186, hbelow, h_step_51285, h_step_54147, hunif, hprimes, h_step_43589⟩
  obtain ⟨U⟩ := hc₃ (max c₁ c₃) (le_max_right _ _) w sc g σ κ iA aux_sym_6470 S q J Θ X V Ps s hyp
  have htop := hc₁ (max c₁ c₃) (le_max_left _ _) w sc g σ κ iA aux_sym_6470 S q J Θ X V Ps s hyp U
  exact ⟨U.lv.aux_sym_2771, U.lv.h_step_42207, U.lv.h_step_27796, U.lv.Z, U.lv.aux_sym_4990, U.lv.aux_sym_4795, U.lv.aux_sym_3123, U.lv.fix, U.lv.aux_sym_9458, U.lv.approx,
    fun p hp => htop p hp⟩

end aux_sym_9833.Field.AuxNs305.AuxNs6869
