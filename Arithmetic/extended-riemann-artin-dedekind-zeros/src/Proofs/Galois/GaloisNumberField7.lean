module

public import Proofs.Measure.MeasureGaloisNumberField77
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Measure.MeasureGaloisNumberFieldLe177

@[expose] public section

noncomputable section

namespace aux_sym_10207

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_6103 (hq : logSumDef_28) (hh : aux_sym_9833.Field.AuxNs305.expNnrealDef_4 L) : algHomLogSumDef L := by
  intro w₀ β₀ hβ₀ h_step_10314
  obtain ⟨ϖ, hgen, hconj, aux_sym_10268⟩ := AuxNs214.aux_lem_7490 (L := L)
  obtain ⟨c₁, C, hc₁, hQ⟩ := hq β₀ hβ₀ h_step_10314
  obtain ⟨c₁', C', h_step_24320, hB⟩ := AuxNs214.sqrt_le_lem_79 w₀ ϖ hβ₀ h_step_10314 hc₁ C
  refine ⟨c₁', C', h_step_24320, fun ϑ δ aux_sym_4395 hδ A => ?_⟩
  set aux_sym_1633 : ℝ := max A 0 with h_step_35244
  have h_step_37854 : 0 ≤ aux_sym_1633 := le_max_right _ _
  obtain ⟨h_step_27949, h_step_35677, hB1⟩ := hB ϑ aux_sym_4395 δ hδ
  obtain ⟨h₀', h_step_32582, h_step_8187⟩ := hQ ϑ h_step_27949 aux_sym_4395 h_step_35677 (3 * aux_sym_1633 + 12)
  refine ⟨max h₀' (2 * aux_sym_1633 + 8), lt_max_of_lt_left h_step_32582, fun a => ?_⟩
  obtain ⟨aQ, aux_sym_5078, h_step_21208⟩ := h_step_8187 a
  obtain ⟨h_step_24672, aux_sym_4104⟩ := hB1 aux_sym_1633 a aQ h_step_37854
  obtain ⟨c₀, h_step_5717, hc₀, hR1⟩ := AuxNs214.alg_hom_zmod_le_of_intermediate_field_lem w₀ hgen hconj aux_sym_10268 hβ₀ h_step_10314 aux_sym_1633 a aQ h_step_24672 h_step_37854
  obtain ⟨a', x₂, aux_sym_8842⟩ := aux_sym_4104 c₀ h_step_5717
  obtain ⟨c, h_step_36346, h_step_2433⟩ := hR1 aux_sym_5078
  refine ⟨a', c, fun B => ?_⟩
  obtain ⟨xQ, h_step_48140⟩ := h_step_21208 B
  obtain ⟨x₁, h_step_49090⟩ := h_step_2433 B
  refine ⟨max (max xQ x₁) (max x₂ 1), fun x hx η hη aux_sym_600 n hn hn' => ?_⟩
  have hxQ : xQ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx₁ : x₁ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx₂ : x₂ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have h_step_41966 : η ≤ x ^ (-h₀') :=
    le_trans aux_sym_600 (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left _ _)))
  have h_step_19991 : η ≤ x ^ (-(2 * aux_sym_1633 + 8)) :=
    le_trans aux_sym_600 (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_right _ _)))
  have h_step_46529 : (n : ℝ) ≤ x ^ (0.95 : ℝ) :=
    le_trans hn' (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
  have hn1 : 1 ≤ n := by
    have h1 : (1 : ℝ) ≤ n := le_trans (Real.one_le_rpow hx1 aux_sym_4395.le) hn
    exact_mod_cast h1
  obtain ⟨N, M, f, hN, hM, hsize, h_step_3053, h_step_42243, h_step_48060⟩ := h_step_48140 x hxQ η hη h_step_41966 n hn h_step_46529
  obtain ⟨⟨hK1, h_step_12468, h_step_41356, h_step_34555, h_step_4011, h_step_52383⟩, hfin⟩ :=
    aux_sym_8842 x hx₂ η hη h_step_19991 n hn1 hn hn' N M f hN hM hsize h_step_3053 h_step_42243
  refine ⟨AuxNs214.cardDef_143 N n M (AuxNs214.aux_sym_3966 aux_sym_1633 x), AuxNs214.cardDef_31 N n M (AuxNs214.aux_sym_3966 aux_sym_1633 x),
    AuxNs214.auxDef_8807 (n := n) (M := M) f (AuxNs214.aux_sym_3966 aux_sym_1633 x),
    AuxNs214.auxDef_10756 (n := n) (M := M) f (AuxNs214.aux_sym_3966 aux_sym_1633 x) η x, hK1, h_step_12468, h_step_41356, h_step_34555, h_step_4011, h_step_52383, ?_⟩
  intro w hw sc h h_step_17143 τ q _ aux_sym_1386 aux_sym_5010 J
  obtain ⟨G, m, ν, sc', hnz, h_step_14730, h_step_52989, h_step_36411, h_step_22505, hn'', hT', aux_sym_7719, hτ', h_step_33285, h_step_31776, h_step_39384, h_step_12558, ⟨h_step_42608⟩,
    aux_sym_6679, h_step_12390, h_step_1947, hnx, h_step_37846⟩ :=
    h_step_49090 x hx₁ η hη h_step_19991 n hn1 hn' N M f hN hM hsize h_step_3053 w hw sc h h_step_17143 q aux_sym_1386 aux_sym_5010
  haveI := hnz
  have h_step_23650 : 1 ≤ h := h_step_14730.aux_sym_3054.2.2.2.2.2.2.1
  obtain ⟨⟨aux_sym_3785, h_step_52406, h_step_36950, he, h_step_27561, h_step_7473⟩, aux_sym_4641, aux_sym_9959, aux_sym_6735⟩ :=
    hfin h h_step_23650 h_step_36411 q (AuxNs214.auxDef_9846 q (AuxNs214.aux_sym_3966 aux_sym_1633 x) (x ^ c₀) m) aux_sym_1386 aux_sym_5010 h_step_31776 h_step_12558 ν h_step_12390 h_step_1947 τ
  have hP := h_step_48060 (AuxNs214.auxDef_9846 q (AuxNs214.aux_sym_3966 aux_sym_1633 x) (x ^ c₀) m) h_step_31776 h_step_39384 w.aux_sym_345 sc' h h_step_33285
  have aux_sym_1213 : (0 : ℝ) ≤ x ^ (-(3 * aux_sym_1633 + 12)) := Real.rpow_nonneg (by linarith) _
  have hW := AuxNs214.aux_sym_4681 w sc h f q (AuxNs214.aux_sym_3966 aux_sym_1633 x) w₀ ϖ h_step_14730 τ hN hM hn1 aux_sym_6679 aux_sym_1213 aux_sym_3785 h_step_52406
    (h_step_36950.trans h_step_52989) h_step_12390 he (h_step_27561.trans h_step_52989) (h_step_7473.trans h_step_52989) h_step_37846 sc' h_step_22505 hn'' hT' aux_sym_7719 hτ' hP ⟨h_step_42608⟩ x hnx J
  exact AuxNs214.AuxNs1108.mono hW aux_sym_4641 aux_sym_9959
    (aux_sym_6735.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left A 0))))

end aux_sym_10207
