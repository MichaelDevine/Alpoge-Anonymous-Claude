module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs14
public import Proofs.Measure.MeasurableMeasureGalois14
public import Proofs.Measure.MeasureGaloisNumberFieldLe398
public import Proofs.Measure.MeasureGaloisNumberFieldEq131
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Finset.LogFinsetCardNonempty2
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureLinIndepZmodEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs185
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem alg_hom_finset_le_lem_9 (hH : expNnrealDef_4 L) : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA aux_sym_6470 : κ → ℕ) (S : κ → AuxNs38 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.AuxNs3532 sc (q α) (fun τ' => (algHomDef_44 σ (g.aux_sym_4361 (iA α) (aux_sym_6470 α)) (S α) τ').aux_sym_3831))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (V : ∀ α, aux_sym_1797 → Θ α) (Ps : Finset (aux_sym_360 L)) (s : κ → aux_sym_360 L → ℝ),
      AuxNs4173 w c sc g σ iA aux_sym_6470 S q X V Ps s →
    ∀ U : AlgHomFinsetStruct w c c₂ cF sc g σ iA aux_sym_6470 S q J X V Ps, letI := U.lv.h_step_30265;
      (Fintype.card (finsetDef_376 κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 ∧ aux_sym_2804 (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614) ^ 2 ≤ sc.T ^ 6 := by
  intro c₂ cF
  refine ⟨0, ?_⟩
  intro c _ w sc g σ κ _ _ iA aux_sym_6470 S q _ J Θ _ _ _ X V Ps s hyp U
  letI := U.lv.h_step_30265
  have aux_sym_10160 : (100 : ℝ) ≤ w.aux_sym_9065 := w.fld_2853.hundred
  have h_step_49661 : w.aux_sym_9065 ^ 10 ≤ sc.T := hyp.aux_sym_7415.2.2.2
  have h_step_35407 : (0 : ℝ) ≤ w.aux_sym_9065 := by linarith
  have h_step_53568 : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := AuxNs1686.card_le_lem_138 (w := w)
  have aux_sym_8921 : (Module.finrank ℚ L : ℝ) = Fintype.card w.D := by
    exact_mod_cast (AuxNs1686.finrank_card_eq_lem (w := w)).symm
  have h_step_44386 : (10 : ℝ) ^ 20 ≤ sc.T := by
    have h1 : (100 : ℝ) ^ 10 ≤ w.aux_sym_9065 ^ 10 := pow_le_pow_left₀ (by norm_num) aux_sym_10160 10
    have h2 : (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
    linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_step_44386
  have h_step_45000 : w.aux_sym_9065 ≤ sc.T ^ ((1 : ℝ) / 10) := by
    have h := Real.rpow_le_rpow (pow_nonneg h_step_35407 10) h_step_49661 (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul h_step_35407,
      show ((10 : ℕ) : ℝ) * (1 / 10) = 1 by norm_num, Real.rpow_one] at h
  have hd : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10) := by
    rw [aux_sym_8921]; exact h_step_53568.trans h_step_45000
  have hcard : (Fintype.card (finsetDef_376 κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 / 2 :=
    hyp.card_le_of_finrank_lem h_step_44386 hd sc.aux_le_lem_10431
  refine ⟨hcard.trans (by nlinarith [pow_nonneg (zero_le_one.trans aux_sym_9572) 4]), ?_⟩
  have hX : AuxNs2909 (fun t γ => U.lv.aux_sym_1614 γ t) :=
    AuxNs2909.aux_decl_90 (E := fun o γ => U.lv.aux_sym_1614 γ o) (E' := fun o α => V α o) U.lv.fld_2415
  have h_step_55221 : ∀ γ, AuxNs2909 (U.lv.aux_sym_1614 γ) := ((aux_iff_lem_1763 (E := fun γ o => U.lv.aux_sym_1614 γ o)).1 hX).1
  have hn₂ : U.sc₂.n = sc.n := U.inner.1.2.1
  have h_step_2773 : U.sc₂.Y = sc.Y := U.inner.1.2.2.2.1
  have h_step_8188 : (0 : ℝ) ≤ sc.n * Real.log sc.Y :=
    mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans sc.log_le_lem_561)
  have aux_sym_5488 : 2 * (Fintype.card w.D : ℝ) ^ 2 ≤ sc.T := by
    have h_step_21241 : (2 : ℝ) ≤ w.aux_sym_9065 ^ 8 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) aux_sym_10160 8)
    have hsq : (Fintype.card w.D : ℝ) ^ 2 ≤ w.aux_sym_9065 ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_53568 2
    have h_step_42554 : w.aux_sym_9065 ^ 10 = w.aux_sym_9065 ^ 2 * w.aux_sym_9065 ^ 8 := by ring
    nlinarith [pow_nonneg h_step_35407 2]
  have aux_sym_11019 : ∀ γ, aux_sym_2804 (U.lv.Λ.part γ (U.lv.aux_sym_1614 γ)) ^ 2 ≤ 2 * sc.T ^ 2 := by
    intro γ
    have h := U.lv.Λ.aux_sym_9005 γ (U.lv.aux_sym_1614 γ) (h_step_55221 γ)
    rw [hn₂, h_step_2773] at h
    have h2 : 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y ≤ sc.T * sc.T := by
      have := mul_le_mul aux_sym_5488 sc.log_fld_46 h_step_8188 (zero_le_one.trans aux_sym_9572)
      linarith
    nlinarith
  have hsplit := (AuxNs896.AuxStruct302.finset_sum_eq_of_alg_hom_lem_5 U.lv.Λ U.lv.aux_sym_1614 hX).2.2.2
  rw [hsplit]
  calc ∑ γ, aux_sym_2804 (U.lv.Λ.part γ (U.lv.aux_sym_1614 γ)) ^ 2 ≤ ∑ h_step_26639 : finsetDef_376 κ Ps sc.n, 2 * sc.T ^ 2 :=
        Finset.sum_le_sum fun γ _ => aux_sym_11019 γ
    _ = (Fintype.card (finsetDef_376 κ Ps sc.n) : ℝ) * (2 * sc.T ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ sc.T ^ 4 / 2 * (2 * sc.T ^ 2) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = sc.T ^ 6 := by ring

end aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs185
