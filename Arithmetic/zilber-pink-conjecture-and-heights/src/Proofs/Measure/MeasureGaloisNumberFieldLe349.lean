module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs14
public import Proofs.Measure.MeasureGaloisNumberFieldLe398
public import Proofs.Galois.GaloisNumberFieldAlgHomEqZero9
public import Proofs.Finset.LogFinsetCardNonempty2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs3867
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_5903 {T x N : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ T) (aux_sym_6804 : 0 ≤ N)
    (hN : N ≤ T ^ 4 / 2) : N * (2 * x * T + 1) ≤ T ^ 6 := by
  have h_step_14262 : x ≤ T / 10 := by nlinarith
  have h1 : 0 ≤ 2 * x * T + 1 := by positivity
  have aux_sym_2708 : 0 ≤ T ^ 4 := by positivity
  calc N * (2 * x * T + 1) ≤ T ^ 4 / 2 * (2 * x * T + 1) := mul_le_mul_of_nonneg_right hN h1
    _ ≤ T ^ 4 / 2 * (2 * (T / 10) * T + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
    _ ≤ T ^ 6 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 2]

open Classical in
theorem alg_hom_finset_le_lem_16 : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA aux_sym_6470 : κ → ℕ) (S : κ → AuxNs38 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.AuxNs3532 sc (q α) (fun τ' => (algHomDef_44 σ (g.aux_sym_4361 (iA α) (aux_sym_6470 α)) (S α) τ').aux_sym_3831))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (V : ∀ α, aux_sym_1797 → Θ α) (Ps : Finset (aux_sym_360 L)) (s : κ → aux_sym_360 L → ℝ),
      AuxNs4173 w c sc g σ iA aux_sym_6470 S q X V Ps s → σ = 1 →
    ∀ U : AlgHomFinsetStruct w c c₂ cF sc g σ iA aux_sym_6470 S q J X V Ps, letI := U.lv.h_step_30265;
      aux_sym_2804 (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614) ^ 2 ≤ sc.T ^ 6 := by
  intro c₂ cF
  refine ⟨0, fun c _ w sc g σ κ _ _ iA aux_sym_6470 S q _ J Θ _ _ _ X V Ps s hyp _ U => ?_⟩
  letI := U.lv.h_step_30265
  have hU : AuxNs2909 (fun o γ => U.lv.aux_sym_1614 γ o) :=
    AuxNs2909.aux_decl_90 (E := fun o γ => U.lv.aux_sym_1614 γ o) (E' := fun o α => V α o) U.lv.fld_2415
  obtain ⟨h_step_21345, hI⟩ := aux_iff_lem_1763.mp hU
  have h_step_21121 : ∀ γ, AuxNs3846 (U.lv.Λ.part γ (U.lv.aux_sym_1614 γ)) ∧ aux_sym_34 (U.lv.aux_sym_1614 γ) (U.lv.Λ.part γ (U.lv.aux_sym_1614 γ)) :=
    fun γ => ⟨U.lv.Λ.aux_sym_3123 γ _ (h_step_21345 γ), U.lv.Λ.fix γ _ (h_step_21345 γ)⟩
  have hsum : aux_sym_2804 (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614) ^ 2 = ∑ γ, aux_sym_2804 (U.lv.Λ.part γ (U.lv.aux_sym_1614 γ)) ^ 2 :=
    (aux_sym_9833.Field.AuxNs305.aux_sym_2044 (h := w.toAuxStruct6) hI h_step_21121 h_step_21121).2.1
  have h_step_17854 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_10160 : w.aux_sym_9065 ^ 10 ≤ sc.T := hyp.aux_sym_7415.2.2.2
  have h_step_49417 : (100 : ℝ) ≤ w.aux_sym_9065 := w.fld_2853.hundred
  have h_step_53568 : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.fld_2853.aux_sym_2988
  have aux_sym_6653 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have h_step_18879 : (1 : ℝ) ≤ w.aux_sym_9065 := by linarith
  have h_step_44035 : ((Fintype.card w.D : ℝ) ^ 2) ^ 2 ≤ sc.T := by
    calc ((Fintype.card w.D : ℝ) ^ 2) ^ 2 = (Fintype.card w.D : ℝ) ^ 4 := by ring
      _ ≤ w.aux_sym_9065 ^ 4 := pow_le_pow_left₀ aux_sym_6653 h_step_53568 4
      _ ≤ w.aux_sym_9065 ^ 10 := pow_le_pow_right₀ h_step_18879 (by norm_num)
      _ ≤ sc.T := aux_sym_10160
  have h_step_44386 : (10 : ℝ) ^ 20 ≤ sc.T := by
    calc (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
      _ ≤ w.aux_sym_9065 ^ 10 := pow_le_pow_left₀ (by norm_num) h_step_49417 10
      _ ≤ sc.T := aux_sym_10160
  have h_step_53920 : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10) := by
    have h_step_35407 : (0 : ℝ) ≤ w.aux_sym_9065 := by linarith
    have h1 : w.aux_sym_9065 = (w.aux_sym_9065 ^ 10) ^ ((1 : ℝ) / 10) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_step_35407]; norm_num
    have hD : (Fintype.card w.D : ℝ) = Module.finrank ℚ L := by exact_mod_cast w.finrank_card_eq_lem
    rw [← hD]
    calc (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := h_step_53568
      _ = (w.aux_sym_9065 ^ 10) ^ ((1 : ℝ) / 10) := h1
      _ ≤ sc.T ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow (by positivity) aux_sym_10160 (by norm_num)
  have hcard := hyp.card_le_of_finrank_lem h_step_44386 h_step_53920 (AuxStruct286.aux_le_lem_10431 sc)
  have hn : U.sc₂.n = sc.n := U.inner.1.2.1
  have hY : U.sc₂.Y = sc.Y := U.inner.1.2.2.2.1
  have aux_sym_11019 : ∀ γ, aux_sym_2804 (U.lv.Λ.part γ (U.lv.aux_sym_1614 γ)) ^ 2 ≤
      2 * (Fintype.card w.D : ℝ) ^ 2 * sc.T + 1 := by
    intro γ
    have h := U.lv.Λ.aux_sym_9005 γ _ (h_step_21345 γ)
    rw [hn, hY] at h
    have hnl : (sc.n : ℝ) * Real.log sc.Y ≤ sc.T := sc.log_fld_46
    have aux_sym_5488 : (0 : ℝ) ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 := by positivity
    calc _ ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 := h
      _ = 2 * (Fintype.card w.D : ℝ) ^ 2 * ((sc.n : ℝ) * Real.log sc.Y) + 1 := by ring
      _ ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.T + 1 := by
        gcongr
  rw [hsum]
  calc ∑ γ, aux_sym_2804 (U.lv.Λ.part γ (U.lv.aux_sym_1614 γ)) ^ 2
      ≤ ∑ h_step_26639 : finsetDef_376 κ Ps sc.n, (2 * (Fintype.card w.D : ℝ) ^ 2 * sc.T + 1) :=
        Finset.sum_le_sum fun γ _ => aux_sym_11019 γ
    _ = (Fintype.card (finsetDef_376 κ Ps sc.n) : ℝ) * (2 * (Fintype.card w.D : ℝ) ^ 2 * sc.T + 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ sc.T ^ 6 := aux_le_lem_5903 h_step_17854 (by positivity) h_step_44035 (Nat.cast_nonneg _) hcard

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs3867
