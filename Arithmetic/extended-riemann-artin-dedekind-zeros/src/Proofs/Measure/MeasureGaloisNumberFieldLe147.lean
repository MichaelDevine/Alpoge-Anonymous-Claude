module
public import Proofs.Measure.MeasureGaloisNumberField221
public import Proofs.Measure.MeasurableMeasureGalois3
public import Proofs.Measure.MeasurableMeasureIntegrableEq32

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2230
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs3964.AuxNs3204

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section h_step_14313

private theorem aux_le_lem_2779 (sc : AuxStruct286) : 1 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.aux_sym_7409
    rw [h, Finset.sum_empty] at this
    norm_num at this
  have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.aux_sym_9979 P hP
  linarith [(sc.aux_sym_7862 P hP).2]

private theorem ne_of_alg_hom_lem_5 {E : AuxNs3964 L} {τ : L ≃ₐ[ℚ] L} {i : ℕ} (hi : i + E.m₁ < E.aux_sym_7328) :
    (E.auxDef_12773 (τ, i)).2 ≠ i := by
  have h1 := E.fld_423
  have hk : 1 ≤ (E.aux_sym_7328 - 1 - i) / E.m₁ := by
    rw [Nat.one_le_div_iff (by omega)]
    omega
  have h2 : 1 * E.m₁ ≤ (E.aux_sym_7328 - 1 - i) / E.m₁ * E.m₁ := Nat.mul_le_mul_right _ hk
  simp only [AuxNs3964.auxDef_12773]
  omega

private theorem le_of_alg_hom_lem_66 {E : AuxNs3964 L} (F : E.AuxNs6642) (τ' : L ≃ₐ[ℚ] L) (j : ℕ) :
    (aux_sym_7240 F.τ F.i F.f + aux_sym_7240 F.V.1 F.V.2 F.r) τ' j ≤ F.m := by
  have aux_sym_8036 : F.V.2 ≠ F.i := ne_of_alg_hom_lem_5 (E := E) (τ := F.τ) F.aux_sym_5094
  have hf := F.aux_sym_1246
  have hr := F.r_le
  simp only [Pi.add_apply, aux_sym_7240]
  by_cases h1 : τ' = F.τ ∧ j = F.i
  · have h2 : ¬ (τ' = F.V.1 ∧ j = F.V.2) := fun h2 => aux_sym_8036 (h2.2.symm.trans h1.2)
    rw [if_pos h1, if_neg h2]
    omega
  · rw [if_neg h1]
    split_ifs <;> omega

private theorem aux_sym_2173 {E : AuxNs3964 L} (F : E.AuxNs6642) : aux_sym_4209.aux_sym_7508 E.g F.m F.y := by
  have hf := F.aux_sym_1246
  have hr := F.r_le
  refine AuxNs3630.aux_sym_7704 E fun τ' j => ?_
  simp only [aux_sym_7240]
  split_ifs <;> omega

private theorem aux_lem_33306 {E : AuxNs3964 L} (F : E.AuxNs6642) : aux_sym_4209.aux_sym_7508 E.g F.m F.s :=
  AuxNs3630.aux_sym_7704 E fun τ' j => le_of_alg_hom_lem_66 F τ' j

private theorem le_of_alg_hom_lem_17 {E : AuxNs3964 L} (F : E.AuxNs6642) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) :
    E.algHomDef_224 F.σ F.r F.V τ j k ≤ 1 := by
  unfold AuxNs3964.algHomDef_224
  split_ifs
  · have h1 : F.σ k / (E.A : ℝ) ≤ 1 := div_le_one_of_le₀ (F.fld_1136 k) E.A.coe_nonneg
    exact (Real.toNNReal_le_toNNReal h1).trans_eq Real.toNNReal_one
  · exact zero_le_one

private theorem aux_lem_6557 {E : AuxNs3964 L} (F : E.AuxNs6642) : aux_sym_4209.aux_sym_7508 E.g F.m F.aux_sym_5344 := by
  unfold AuxNs6642.aux_sym_5344
  apply AuxNs5495.MeasurableMeasureNs74.aux_lem_32151 E
  · exact le_of_alg_hom_lem_17 F
  · intro τ j k
    unfold AuxNs3964.algHomDef_224
    by_cases hc : (τ, j) = F.V ∧ k + 1 < F.r
    · rw [if_pos hc, if_pos ⟨hc.1, Nat.lt_of_succ_lt hc.2⟩]
      exact Real.toNNReal_le_toNNReal
        (div_le_div_of_nonneg_right (F.fld_670 (Nat.le_succ k)) E.A.coe_nonneg)
    · rw [if_neg hc]
      exact zero_le
  · intro τ j k hk
    have hr := F.r_le
    unfold AuxNs3964.algHomDef_224
    rw [if_neg]
    rintro ⟨-, h⟩
    omega

private theorem aux_lem_12328 {E : AuxNs3964 L} (F : E.AuxNs6642) : aux_sym_4209.aux_sym_7508 E.g F.m F.c := by
  unfold AuxNs6642.c
  apply AuxNs5495.MeasurableMeasureNs74.aux_lem_32151 E
  · intro τ j k
    split_ifs
    · exact zero_le_one
    · exact AuxNs5495.MeasurableMeasureNs74.le_of_alg_hom_lem_36 E F.r (fun _ _ k => F.fld_1136 k) τ j k
  · intro τ j k
    split_ifs
    · exact le_rfl
    · exact AuxNs5495.MeasurableMeasureNs74.le_of_alg_hom_lem_27 E F.r (fun _ _ => F.fld_670) τ j k
  · intro τ j k hk
    split_ifs
    · rfl
    · exact AuxNs5495.MeasurableMeasureNs74.eq_zero_of_alg_hom_lem_14 E _ (le_trans F.r_le hk) τ j

private theorem aux_lem_3488 {E : AuxNs3964 L} (F : E.AuxNs6642) : aux_sym_7570 E.w E.sc F.m F.q₁ := by
  obtain ⟨h1, h2⟩ := F.adm
  obtain ⟨hs, -, -⟩ := F.side
  have hY : (1 : ℝ) ≤ E.sc.Y ^ F.m := one_le_pow₀ (aux_le_lem_2779 E.sc)
  have h_step_38559 : 0 < F.q₁ := Nat.pos_of_ne_zero (NeZero.ne _)
  have h_step_9033 : F.q₁ ≤ F.q := by rw [F.q₁_eq]; exact Nat.div_le_self _ _
  have h_step_15745 : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne _)
  have hlo : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.fld_1571
    unfold AuxNs3964.Υ
    push_cast
    exact this
  refine ⟨?_, ?_⟩
  · rcases Nat.lt_or_ge E.Υ 2 with h_step_2954 | h_step_2954
    · have h_step_42166 : E.Υ = 1 := by omega
      have hq : F.q₁ = F.q := by    rw [F.q₁_eq, h_step_42166, Nat.div_one]
      rw [hq]
      exact h1
    · have hu : (2 : ℝ) ≤ E.Υ := by exact_mod_cast h_step_2954
      have hlt : F.q < (F.q₁ + 1) * E.Υ := by
        rw [F.q₁_eq]
        exact Nat.lt_div_mul_add h_step_15745 |>.trans_eq (by ring)
      have hlt' : (F.q : ℝ) < ((F.q₁ : ℝ) + 1) * E.Υ := by exact_mod_cast hlt
      have h_step_28239 : E.sc.lo ≤ (E.Υ : ℝ) := by
        rcases le_or_gt E.sc.lo 1 with h | h
        · linarith
        · nlinarith
      have e1 : E.sc.Y ^ F.m * (E.Υ : ℝ) ^ 3 < (F.q₁ : ℝ) + 1 := by
        have h4 : (E.sc.Y ^ F.m * (E.Υ : ℝ) ^ 3) * (E.Υ : ℝ) < ((F.q₁ : ℝ) + 1) * (E.Υ : ℝ) := by
          calc (E.sc.Y ^ F.m * (E.Υ : ℝ) ^ 3) * (E.Υ : ℝ) = E.sc.Y ^ F.m * (E.Υ : ℝ) ^ 4 := by ring
            _ ≤ (F.q : ℝ) := hs
            _ < _ := hlt'
        exact lt_of_mul_lt_mul_right h4 (by positivity)
      have e2 : (E.Υ : ℝ) + 1 ≤ (E.Υ : ℝ) ^ 3 := by
        have hu0 : (0 : ℝ) ≤ E.Υ := by positivity
        have hsq : (4 : ℝ) ≤ (E.Υ : ℝ) ^ 2 := by nlinarith
        have h3 : (E.Υ : ℝ) * 4 ≤ (E.Υ : ℝ) * (E.Υ : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq hu0
        nlinarith
      have aux_sym_7858 : E.sc.Y ^ F.m * E.sc.lo ≤ E.sc.Y ^ F.m * (E.Υ : ℝ) :=
        mul_le_mul_of_nonneg_left h_step_28239 (by positivity)
      have aux_sym_755 : E.sc.Y ^ F.m * ((E.Υ : ℝ) + 1) ≤ E.sc.Y ^ F.m * (E.Υ : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left e2 (by positivity)
      nlinarith
  · have aux_sym_5417 : Real.log F.q₁ ≤ Real.log F.q :=
      Real.log_le_log (by exact_mod_cast h_step_38559) (by exact_mod_cast h_step_9033)
    calc (Fintype.card E.w.D : ℝ) * Real.log F.q₁ ≤ (Fintype.card E.w.D : ℝ) * Real.log F.q :=
          mul_le_mul_of_nonneg_left aux_sym_5417 (by positivity)
      _ ≤ E.sc.T := h2

end h_step_14313

theorem aux_exists_lem_138 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642,
    E.AuxNs2627 F.m F.y F.q ∧ E.AuxNs2627 F.m F.y F.q₁ ∧ E.AuxNs2627 F.m F.aux_sym_5344 F.q ∧ E.AuxNs2627 F.m F.s F.q₁ ∧ E.AuxNs2627 F.m F.c F.q := by
  refine ⟨0, fun E _ F => ?_⟩
  have base : 1 ≤ F.m ∧ F.m ≤ E.sc.n ∧ (F.m : ℝ) ≤ E.Z := ⟨F.fld_1701, F.m_le_n, F.fld_90⟩
  exact ⟨⟨base.1, base.2.1, base.2.2, aux_sym_2173 F, F.adm⟩, ⟨base.1, base.2.1, base.2.2, aux_sym_2173 F, aux_lem_3488 F⟩,
    ⟨base.1, base.2.1, base.2.2, aux_lem_6557 F, F.adm⟩, ⟨base.1, base.2.1, base.2.2, aux_lem_33306 F, aux_lem_3488 F⟩,
    ⟨base.1, base.2.1, base.2.2, aux_lem_12328 F, F.adm⟩⟩

theorem aux_le_lem_8178 {E : AuxNs3964 L} (F : E.AuxNs6642) : ∀ τ k μ, F.aux_sym_5344 τ k μ ≤ F.s τ k μ := by
  intro τ k μ
  simp only [AuxNs6642.aux_sym_5344, AuxNs6642.s, AuxNs3964.aux_sym_8338, AuxNs3964.aux_sym_205]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hc : (τ, j) = F.V ∧ k < F.r
  · have h_step_20869 := hc.2
    have hV : aux_sym_7240 F.V.1 F.V.2 F.r τ j = F.r := by
      unfold aux_sym_7240
      rw [if_pos ⟨congrArg Prod.fst hc.1, congrArg Prod.snd hc.1⟩]
    have h1 := le_of_alg_hom_lem_17 F τ j k
    split_ifs with hk
    · calc E.algHomDef_224 F.σ F.r F.V τ j k * (E.aux_sym_3794 j).indicator 1 μ
          ≤ 1 * (E.aux_sym_3794 j).indicator 1 μ := mul_le_mul_of_nonneg_right h1 (zero_le)
        _ = _ := one_mul _
    · exfalso
      apply hk
      simp only [Pi.add_apply, hV]
      omega
  · have h0 : E.algHomDef_224 F.σ F.r F.V τ j k = 0 := by
      unfold AuxNs3964.algHomDef_224
      rw [if_neg hc]
    rw [h0, zero_mul]
    exact zero_le

end aux_sym_10207.AuxNs3964.AuxNs2230

end
