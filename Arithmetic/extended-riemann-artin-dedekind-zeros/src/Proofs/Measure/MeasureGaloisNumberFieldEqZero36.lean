module

public import Proofs.Measure.MeasureGaloisNumberField101
public import Proofs.Measure.MeasureGaloisNumberFieldLe130

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs1486
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_33412 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642,
    (F.M : ℝ) ≤ E.Z ^ κ → ∀ (w : Fin F.M → ℝ≥0) (j : Fin F.M), w ≤ 1 → w j = 0 →
      -(E.Z ^ k)⁻¹ ≤ aux_sym_6129 (F.aux_sym_3549 j) (F.aux_sym_4159 w) := by
  intro κ k
  obtain ⟨c₁, h_step_20527⟩ := aux_le_lem_6974 (L := L)
  refine ⟨max c₁ (k + 2 * κ + 2), ?_⟩
  intro E hE F hM w j hw1 _
  have aux_sym_4735 : E.AuxNs149 c₁ := AuxNs149.mono (le_max_left _ _) hE
  have aux_sym_2947 : E.AuxNs149 (k + 2 * κ + 2) := AuxNs149.mono (le_max_right _ _) hE
  have hc1 : 1 ≤ E.aux_sym_2847 := le_trans (by omega) aux_sym_2947.1
  have h_step_34073 : E.AuxNs2627 F.m F.c F.q := (h_step_20527 E aux_sym_4735 F).1 F.c (by simp) F.q (by simp)
  have aux_sym_7163 : aux_sym_10207.AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m F.c :=
    ⟨h_step_34073.1, h_step_34073.2.1, E.g, E.aux_sym_7415, E.fld_2971, h_step_34073.2.2.2.1⟩
  have hU := (aux_lem_6457 F).2.2.1
  have hε0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := by have := E.sc.aux_sym_1729; positivity
  have hg : ∀ i, -(E.sc.e * E.sc.T ^ 2) ≤ aux_sym_6129 (w i • F.aux_sym_3549 i) (F.aux_sym_3549 j) := by
    intro i
    have h0 := aux_sym_10207.AuxNs205.aux_le_lem_4226 E.ℛ hc1 aux_sym_7163 aux_sym_7163 h_step_34073.2.2.2.2 h_step_34073.2.2.2.2 (hU i) (hU j)
    have hwi : (w i : ℝ) ≤ 1 := by exact_mod_cast hw1 i
    have hw0 : (0 : ℝ) ≤ w i := (w i).2
    rw [aux_sym_1725]
    have h1 : (w i : ℝ) * -(E.sc.e * E.sc.T ^ 2) ≤ w i * aux_sym_6129 (F.aux_sym_3549 i) (F.aux_sym_3549 j) :=
      mul_le_mul_of_nonneg_left h0 hw0
    nlinarith
  have hsum : -((F.M : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ aux_sym_6129 (F.aux_sym_3549 j) (F.aux_sym_4159 w) := by
    have h := AuxNs3013.sum_le_of_finset_lem_114 Finset.univ (fun i => w i • F.aux_sym_3549 i) (F.aux_sym_3549 j)
    have hs : ∑ _i : Fin F.M, -(E.sc.e * E.sc.T ^ 2) ≤ ∑ i : Fin F.M, aux_sym_6129 (w i • F.aux_sym_3549 i) (F.aux_sym_3549 j) :=
      Finset.sum_le_sum fun i _ => hg i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    rw [aux_sym_876]
    show _ ≤ aux_sym_6129 (aux_sym_4518 Finset.univ fun i => w i • F.aux_sym_3549 i) _
    linarith
  have h_step_41736 := AuxNs3013.aux_le_lem_8112 E k κ aux_sym_2947
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_45489 : 0 < E.Z ^ k := by positivity
  have h_step_10123 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
  have h_step_2030 : (F.M : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ (E.Z ^ k)⁻¹ := by
    have h1 : (F.M : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ E.Z ^ κ * E.Z ^ κ * (E.sc.e * E.sc.T ^ 2) := by
      refine mul_le_mul_of_nonneg_right ?_ hε0
      calc (F.M : ℝ) ≤ E.Z ^ κ := hM
        _ = E.Z ^ κ * 1 := (mul_one _).symm
        _ ≤ E.Z ^ κ * E.Z ^ κ := mul_le_mul_of_nonneg_left h_step_10123 (by positivity)
    have h2 : E.Z ^ κ * E.Z ^ κ * (E.sc.e * E.sc.T ^ 2) =
        (E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 2 * κ)) / E.Z ^ k := by
      field_simp; ring
    rw [h2] at h1
    calc _ ≤ _ := h1
      _ ≤ 1 / E.Z ^ k := div_le_div_of_nonneg_right h_step_41736 h_step_45489.le
      _ = (E.Z ^ k)⁻¹ := one_div _
  linarith

end aux_sym_10207.AuxNs3964.AuxNs1486

end
