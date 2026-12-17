module
public import Proofs.Measure.MeasureGaloisNumberFieldEq164
public import Proofs.Measure.MeasureGaloisNumberFieldLe360
public import Proofs.Measure.MeasureFilterDistEqZero4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs157
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : AuxNs1686 L} {c c₂ cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA aux_sym_6470 : κ → ℕ} {S : κ → AuxNs38 g} {q : κ → ℕ} [∀ α, NeZero (q α)]
  {J : ∀ α, w.AuxNs3532 sc (q α) (fun τ' => (algHomDef_44 σ (g.aux_sym_4361 (iA α) (aux_sym_6470 α)) (S α) τ').aux_sym_3831)}
  {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] {X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)}
  {V : ∀ α, aux_sym_1797 → Θ α} {Ps : Finset (aux_sym_360 L)}

open Classical in
theorem aux_le_lem_8834 : ∀ c₂ cF : ℕ, 10 ≤ c₂ → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA aux_sym_6470 : κ → ℕ) (S : κ → AuxNs38 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.AuxNs3532 sc (q α) (fun τ' => (algHomDef_44 σ (g.aux_sym_4361 (iA α) (aux_sym_6470 α)) (S α) τ').aux_sym_3831))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (V : ∀ α, aux_sym_1797 → Θ α) (Ps : Finset (aux_sym_360 L)) (s : κ → aux_sym_360 L → ℝ),
      AuxNs4173 w c sc g σ iA aux_sym_6470 S q X V Ps s →
    ∀ U : AlgHomFinsetStruct w c c₂ cF sc g σ iA aux_sym_6470 S q J X V Ps, letI := U.lv.h_step_30265; ∀ m : ℝ, 0 ≤ m → m ≤ g.β * sc.T →
      m * sc.T ^ (-10 : ℤ) + 2 * aux_sym_2804 (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614).aux_sym_2728 ≤ g.β / (4 * sc.T) := by
  intro c₂ cF hc₂
  obtain ⟨c₆, h₆⟩ := alg_hom_finset_le_lem (L := L) c₂ cF hc₂
  refine ⟨max 10 c₆, ?_⟩
  intro c hc w sc g σ κ _ _ iA aux_sym_6470 S q _ J Θ _ _ _ X V Ps s hyp U
  letI := U.lv.h_step_30265
  intro m hm0 hm
  have h_step_25428 : 10 ≤ c := (le_max_left _ _).trans hc
  have h_step_46974 : c₆ ≤ c := (le_max_right _ _).trans hc
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_54648 : sc.T ^ c ≤ g.β := hyp.aux_sym_7415.1.2.2.2.1
  have h_step_29204 : sc.T ^ 10 ≤ g.β := le_trans (pow_le_pow_right₀ aux_sym_9572 h_step_25428) h_step_54648
  have h_step_14260 : aux_sym_2804 (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614) ≤ sc.T ^ 3 := by
    have h2 := h₆ c h_step_46974 w sc g σ κ iA aux_sym_6470 S q J Θ X V Ps s hyp U
    have h0 : 0 ≤ aux_sym_2804 (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614) := aux_sym_6881 _
    by_contra hcon
    push_neg at hcon
    have h3 : 0 ≤ sc.T ^ 3 := by positivity
    have : (sc.T ^ 3) ^ 2 < aux_sym_2804 (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614) ^ 2 := by nlinarith
    have aux_sym_10106 : (sc.T ^ 3) ^ 2 = sc.T ^ 6 := by ring
    linarith
  have h_step_46732 : aux_sym_2804 (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614).aux_sym_2728 ≤ sc.T ^ 3 := le_trans (aux_sym_6440.aux_le_lem_2853 (aux_sym_3844.aux_sym_10508.trans w.W.mass) _) h_step_14260
  have aux_sym_2708 : 16 * sc.T ^ 4 ≤ sc.T ^ 10 := by
    have aux_sym_10106 : (16 : ℝ) ≤ sc.T ^ 6 := le_trans (by norm_num) (le_trans hT (le_self_pow₀ aux_sym_9572 (by norm_num)))
    have : sc.T ^ 10 = sc.T ^ 6 * sc.T ^ 4 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right aux_sym_10106 (by positivity)
  have aux_sym_10464 : 8 * sc.T ^ 2 ≤ sc.T ^ 10 := by
    have h_step_21241 : (8 : ℝ) ≤ sc.T ^ 8 := le_trans (by norm_num) (le_trans hT (le_self_pow₀ aux_sym_9572 (by norm_num)))
    have : sc.T ^ 10 = sc.T ^ 8 * sc.T ^ 2 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h_step_21241 (by positivity)
  have h_step_45916 : 0 ≤ g.β := le_trans (by positivity) h_step_29204
  have hA : m * sc.T ^ (-10 : ℤ) ≤ g.β / (8 * sc.T) := by
    rw [zpow_neg, zpow_ofNat]
    have h1 : m * (sc.T ^ 10)⁻¹ ≤ g.β * sc.T * (sc.T ^ 10)⁻¹ :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    refine h1.trans ?_
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    have : g.β * sc.T * (8 * sc.T) = g.β * (8 * sc.T ^ 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left aux_sym_10464 h_step_45916
  have hB : 2 * aux_sym_2804 (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614).aux_sym_2728 ≤ g.β / (8 * sc.T) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : 2 * aux_sym_2804 (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614).aux_sym_2728 * (8 * sc.T) ≤ 2 * sc.T ^ 3 * (8 * sc.T) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : 2 * sc.T ^ 3 * (8 * sc.T) = 16 * sc.T ^ 4 := by ring
    linarith
  have hsum : g.β / (8 * sc.T) + g.β / (8 * sc.T) = g.β / (4 * sc.T) := by
    field_simp; ring
  linarith

end aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs157
