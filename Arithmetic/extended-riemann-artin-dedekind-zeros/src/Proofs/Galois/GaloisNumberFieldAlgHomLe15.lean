module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Galois.GaloisNumberFieldAlgHomLe21
public import Proofs.Galois.GaloisNumberFieldAlgHomEqZero2
public import Proofs.Galois.GaloisNumberFieldAlgHomLe2
public import Proofs.Galois.GaloisNumberFieldDistLe24
public import Proofs.Measure.MeasurableMeasureGalois3

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs1123

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_sym_287 (hH : aux_sym_9833.Field.AuxNs305.expNnrealDef_4 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    ∀ p ∈ R.finsetDef_14, ∀ (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'), R.auxDef_12946 X aux_sym_7894 → ∀ bi : Fin AuxStruct101.I × Fin R.aux_decl_444,
      haveI := AuxStruct101.fld_337;
      -(AuxStruct101.I * AuxStruct101.a₀ * AuxStruct101.x ^ (-8 : ℝ) / (2 * (Fintype.card R.AuxStruct203 : ℝ))) ≤
        (R.fld_382 p.1).b (R.ℛ.aux_sym_3555 ((R.L' p).aux_sym_205 ((R.L' p).flat AuxStruct101.a₀ (R.S (.inr bi)))) AuxStruct101.q (X (.inr bi)))
          ((R.fld_382 p.1).aux_sym_344 (R.aux_sym_4493 X aux_sym_7894)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := AuxNs3715.aux_lem_53 (L := L) β₀ A a K₀ Q cH
  obtain ⟨h_step_34311, h_step_34781⟩ := AuxNs4097.aux_sym_288 (L := L) β₀ A a K₀ Q cH
  obtain ⟨aux_sym_9065, hL⟩ := AuxNs3964.aux_le_lem_7714 hH 3 3
  refine ⟨max (max cF h_step_34311) aux_sym_9065, fun h_step_22687 hc aux_sym_10075 aux_sym_1105 c B => ?_⟩
  obtain ⟨aux_sym_10451, aux_sym_10862⟩ := hF h_step_22687 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc) aux_sym_10075 aux_sym_1105 c B
  obtain ⟨h_step_25024, h_step_16136⟩ := h_step_34781 h_step_22687 (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc) aux_sym_10075 aux_sym_1105 c B
  refine ⟨max (max aux_sym_10451 h_step_25024) 1, fun AuxStruct101 R hx p hp X aux_sym_7894 h_step_4137 bi => ?_⟩
  haveI := AuxStruct101.fld_337
  have hx1 : (1 : ℝ) ≤ AuxStruct101.x := le_trans (le_max_right _ _) hx
  have hx0 : max aux_sym_10451 h_step_25024 ≤ AuxStruct101.x := le_trans (le_max_left _ _) hx
  obtain ⟨h_step_18674, h_step_27016, -, -, -, -, -, h_step_4778, -, -, -, -⟩ := aux_sym_10862 AuxStruct101 R (le_trans (le_max_left _ _) hx0)
  obtain ⟨h_step_42902, -, -, -, -, -, h_step_5765, -⟩ := h_step_16136 AuxStruct101 R (le_trans (le_max_right _ _) hx0) p
  have h_step_34781 := h_step_42902 X aux_sym_7894 h_step_4137
  set E : AuxNs3964 L := R.L' p with hE
  have h_step_1921 : E.AuxNs149 h_step_22687 := R.fld_1504 p.1 p.2
  have hP : E.P = Q := (Finset.mem_filter.mp hp).2
  have h_step_8187 : (1 : ℝ) ≤ Q := by exact_mod_cast R.prime_fld.one_lt.le
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) R.aux_sym_5516
  have hh : 0 ≤ AuxStruct101.h := le_trans (pow_nonneg (by linarith [R.aux_sym_5516]) _) R.fld_2191
  have ha₀ : 0 ≤ AuxStruct101.a₀ := by unfold aux_sym_2318.a₀; exact mul_nonneg hh (by linarith)
  have h_step_7389 : ∀ (b : Fin AuxStruct101.I) τ u, ∑ i ∈ Finset.range (E.aux_sym_7328 + 1), ∑ k : {k : R.AuxStruct203 // R.auxDef_8728 k = b},
      R.S k.1 (E.aux_sym_2504 ^ i * τ) (u + i * Real.log E.P) ≤ (AuxStruct101.aux_sym_3042 : ℝ) / 2 := by
    intro b τ u
    have := h_step_27016 p b τ u
    simpa only [GaloisNumberFieldNs48.finset_sum_eq_lem_28 R.auxDef_8728 b] using this
  have h_step_33743 : (0 : ℝ) ≤ AuxStruct101.aux_sym_3042 / 2 := by positivity
  have h_step_48416 : ∀ τ j, E.flat AuxStruct101.a₀ (R.S (.inr bi)) τ j ≤ AuxStruct101.aux_sym_3042 := fun τ j => by
    have h1 : (E.flat AuxStruct101.a₀ (R.S (.inr bi)) τ j : ℝ) ≤ AuxStruct101.aux_sym_3042 / 2 :=
      GaloisNumberFieldNs48.le_of_alg_hom_log_lem (h_step_18674 p (R.auxDef_8728 (.inr bi))) h_step_33743 (h_step_7389 (R.auxDef_8728 (.inr bi))) ⟨.inr bi, rfl⟩ τ j
    have h2 : (E.flat AuxStruct101.a₀ (R.S (.inr bi)) τ j : ℝ) ≤ AuxStruct101.aux_sym_3042 := by
      linarith [show (0 : ℝ) ≤ AuxStruct101.aux_sym_3042 from Nat.cast_nonneg _]
    exact_mod_cast h2
  obtain ⟨hm1, h_step_38147, -, -, -, -, -, h_step_12497, -⟩ := id h_step_34781
  have h_step_20527 : E.AuxNs2627 AuxStruct101.aux_sym_3042 (E.aux_sym_205 (E.flat AuxStruct101.a₀ (R.S (.inr bi)))) AuxStruct101.q :=
    ⟨hm1, by exact_mod_cast le_trans h_step_38147 R.aux_sym_10437, h_step_38147, AuxNs3964.AuxNs3630.aux_sym_7704 E h_step_48416, h_step_12497⟩
  have h_step_33325 : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_3.two_le
  have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have h_step_31714 : 2 * (R.q₀ : ℝ) ^ 3 * AuxStruct101.x ^ 2 ≤ E.Z := by
    have h1 : 2 * (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := by
      calc 2 * (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) * (R.q₀ : ℝ) ^ 3 := by gcongr
        _ = (R.q₀ : ℝ) ^ (3 + 1) := by ring
        _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
          pow_le_pow_right₀ (by linarith) (by omega)
    have h2 : AuxStruct101.x ^ 2 ≤ AuxStruct101.x ^ (4 * (a + 30)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith [R.fld_404])
    have h3 := R.alg_hom_card_fld
    calc 2 * (R.q₀ : ℝ) ^ 3 * AuxStruct101.x ^ 2
        ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * AuxStruct101.x ^ (4 * (a + 30)) := by
          gcongr
      _ ≤ E.Z := h3
  have hβ : E.g.β = AuxStruct101.h * AuxStruct101.x / (R.q₀ : ℝ) ^ 3 := by rw [← R.β_eq]; exact R.fld_551 p.1 p.2
  have h_step_28461 : 0 ≤ AuxStruct101.aux_sym_2363 := by unfold aux_sym_2318.aux_sym_2363; positivity
  have h_step_14698 : AuxStruct101.aux_sym_2363 ≤ (E.A : ℝ) := by
    unfold AuxNs3964.A
    rw [Real.coe_toNNReal _ (by rw [hβ]; positivity)]
    unfold aux_sym_2318.aux_sym_2363 aux_sym_2318.a₀
    rw [hβ]
    have hq3 : (0 : ℝ) < (R.q₀ : ℝ) ^ 3 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hq3]
    have := mul_le_mul_of_nonneg_left h_step_31714 (mul_nonneg hh (by linarith : (0 : ℝ) ≤ AuxStruct101.x))
    nlinarith [this]
  have hdvd : E.P ^ R.r' ∣ R.q' := by
    rw [hP]; unfold AuxNs3715.q'; exact Dvd.intro _ rfl
  have h_step_25315 : (R.r' : ℝ) ≤ E.Z ^ 3 := by
    have hS := (h_step_4778 p hp).2.1
    rw [hP] at hS
    have h_step_2954 : 1 ≤ E.Υ ^ 4 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (NeZero.ne _))
    have hQq : (Q : ℝ) ^ R.r' ≤ AuxStruct101.q := by
      have : Q ^ R.r' ≤ AuxStruct101.q := le_trans (Nat.le_mul_of_pos_right _ h_step_2954) hS
      exact_mod_cast this
    have h_step_6634 : 1 ≤ Real.log Q := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      have : (5 : ℝ) ≤ Q := by exact_mod_cast R.fld_645
      linarith
    have hr : (R.r' : ℝ) ≤ 2 * AuxStruct101.x ^ 2 := by
      have h1 : (R.r' : ℝ) * Real.log Q ≤ Real.log AuxStruct101.q := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hQq
      have h2 := AuxStruct101.aux_sym_1894
      nlinarith [Nat.cast_nonneg (α := ℝ) R.r']
    have h4 : 2 * AuxStruct101.x ^ 2 ≤ E.Z := by
      have h := one_le_pow₀ (n := 3) (by linarith : (1 : ℝ) ≤ R.q₀)
      nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg AuxStruct101.x)]
    calc (R.r' : ℝ) ≤ E.Z := le_trans hr h4
      _ ≤ E.Z ^ 3 := le_self_pow₀ aux_sym_1266 (by norm_num)
  have h_step_30974 := (hL E (h_step_1921.mono (le_trans (le_max_right _ _) hc)) R.auxDef_8728 AuxStruct101.aux_sym_3042 AuxStruct101.q R.q' X aux_sym_7894 (h_step_42902 X aux_sym_7894 h_step_4137)
    R.r' AuxStruct101.aux_sym_2363 h_step_28461 h_step_14698 hdvd h_step_25315 (E.aux_sym_205 (E.flat AuxStruct101.a₀ (R.S (.inr bi)))) (.inr bi) h_step_20527).2
  have aux_sym_4641 : E.auxDef_5154 R.auxDef_8728 (E.P ^ R.r') X aux_sym_7894 = R.aux_sym_4354 X aux_sym_7894 := by rw [hP]; rfl
  rw [aux_sym_4641] at h_step_30974
  have aux_sym_8036 : (0 : ℝ) < (Fintype.card R.AuxStruct203 : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨.inr bi⟩)
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith
  have h_step_22288 : (AuxStruct101.aux_sym_3042 : ℝ) ≤ E.Z := (id h_step_34781).2.1
  have h_step_27993 : AuxStruct101.aux_sym_2818 p.1 ≤ E.Z * AuxStruct101.a₀ := by
    unfold aux_sym_2318.aux_sym_2818
    have hPQ : ((p.1.1.P : ℕ) : ℝ) = Q := by exact_mod_cast hP
    rw [hPQ, div_le_iff₀ (by linarith)]
    calc (AuxStruct101.aux_sym_3042 : ℝ) * AuxStruct101.a₀ ≤ E.Z * AuxStruct101.a₀ := mul_le_mul_of_nonneg_right h_step_22288 ha₀
      _ ≤ E.Z * AuxStruct101.a₀ * Q := le_mul_of_one_le_right (mul_nonneg h_step_1054.le ha₀) h_step_8187
  have h_step_23563 : 0 ≤ AuxStruct101.x ^ (-8 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hI : (1 : ℝ) ≤ AuxStruct101.I := by exact_mod_cast R.I_pos
  have h_step_1806 : E.g.β * (E.Z ^ 3)⁻¹ ≤ AuxStruct101.I * AuxStruct101.a₀ * AuxStruct101.x ^ (-8 : ℝ) / (2 * (Fintype.card R.AuxStruct203 : ℝ)) := by
    have aux_sym_5336 : E.g.β * (E.Z ^ 2)⁻¹ ≤ AuxStruct101.aux_sym_2818 p.1 * AuxStruct101.x ^ (-8 : ℝ) / 2 / (Fintype.card R.AuxStruct203 : ℝ) := by
      rw [le_div_iff₀ aux_sym_8036]; linarith [h_step_5765]
    have aux_sym_5555 : E.g.β * (E.Z ^ 3)⁻¹ = E.g.β * (E.Z ^ 2)⁻¹ / E.Z := by ring
    have aux_sym_9236 : AuxStruct101.aux_sym_2818 p.1 / E.Z ≤ AuxStruct101.I * AuxStruct101.a₀ := by
      rw [div_le_iff₀ h_step_1054]
      nlinarith [le_mul_of_one_le_left ha₀ hI, mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ha₀ hI) h_step_1054.le]
    have aux_sym_4183 : 0 ≤ AuxStruct101.x ^ (-8 : ℝ) / (2 * (Fintype.card R.AuxStruct203 : ℝ)) := by positivity
    calc E.g.β * (E.Z ^ 3)⁻¹ = E.g.β * (E.Z ^ 2)⁻¹ / E.Z := aux_sym_5555
      _ ≤ AuxStruct101.aux_sym_2818 p.1 * AuxStruct101.x ^ (-8 : ℝ) / 2 / (Fintype.card R.AuxStruct203 : ℝ) / E.Z := div_le_div_of_nonneg_right aux_sym_5336 h_step_1054.le
      _ = AuxStruct101.aux_sym_2818 p.1 / E.Z * (AuxStruct101.x ^ (-8 : ℝ) / (2 * (Fintype.card R.AuxStruct203 : ℝ))) := by ring
      _ ≤ AuxStruct101.I * AuxStruct101.a₀ * (AuxStruct101.x ^ (-8 : ℝ) / (2 * (Fintype.card R.AuxStruct203 : ℝ))) := mul_le_mul_of_nonneg_right aux_sym_9236 aux_sym_4183
      _ = AuxStruct101.I * AuxStruct101.a₀ * AuxStruct101.x ^ (-8 : ℝ) / (2 * (Fintype.card R.AuxStruct203 : ℝ)) := by ring
  have hR : E.S = R.fld_382 p.1 := rfl
  have hℛ : E.ℛ = R.ℛ := rfl
  rw [hR, hℛ] at h_step_30974
  exact le_trans (neg_le_neg h_step_1806) h_step_30974

end aux_sym_10207.AuxNs1123

end
