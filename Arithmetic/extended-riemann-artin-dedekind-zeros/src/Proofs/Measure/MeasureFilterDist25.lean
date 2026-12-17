module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureZmodPrimeLe58

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs3637

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

private def auxDef_7168 (sc : AuxStruct286) (h_step_41943 : sc.T ^ 3 ≤ sc.G) (he : sc.e ≤ (sc.T ^ 5)⁻¹) : AuxStruct286 where
  ω := sc.ω
  n := sc.n
  T := sc.T ^ 3
  e := sc.e * sc.T ^ 2
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  aux_sym_7862 := sc.aux_sym_7862
  aux_sym_1418 := sc.aux_sym_1418
  log_fld_46 := by
    have h1 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
    have h3 : sc.T ≤ sc.T ^ 3 := le_self_pow₀ h1 (by norm_num)
    linarith [sc.log_fld_46]
  aux_sym_5686 := by
    have h1 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
    exact h1.trans (le_self_pow₀ (by linarith) (by norm_num))
  aux_sym_10381 := h_step_41943
  aux_sym_1729 := mul_pos sc.aux_sym_1729 (by have := sc.aux_sym_5686; positivity)
  aux_sym_2272 := by
    have aux_sym_4786 : 0 < sc.T := by linarith [sc.aux_sym_5686]
    rw [show sc.T ^ 5 = sc.T ^ 3 * sc.T ^ 2 by ring, mul_inv] at he
    have h2 : 0 < sc.T ^ 2 := by positivity
    calc sc.e * sc.T ^ 2 ≤ (sc.T ^ 3)⁻¹ * (sc.T ^ 2)⁻¹ * sc.T ^ 2 := mul_le_mul_of_nonneg_right he h2.le
      _ = 1 / sc.T ^ 3 := by field_simp
  aux_sym_3445 := sc.aux_sym_3445
  fld_2523 := by
    have aux_sym_4786 : 0 < sc.T := by linarith [sc.aux_sym_5686]
    have e1 : sc.e * sc.T ^ 2 / sc.T ^ 3 = sc.e / sc.T := by field_simp
    rw [e1]
    exact sc.fld_2523
  fld_1990 := by
    have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
    have h_step_41509 : 0 ≤ sc.G := by linarith [sc.aux_sym_10381, sc.aux_sym_5686]
    have h2 : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ aux_sym_9572
    have hd : sc.G / (sc.e * sc.T ^ 2) ≤ sc.G / sc.e := by
      apply div_le_div_of_nonneg_left h_step_41509 sc.aux_sym_1729
      nlinarith [sc.aux_sym_1729]
    exact le_trans (pow_le_pow_left₀ (div_nonneg h_step_41509 (mul_pos sc.aux_sym_1729 (by positivity)).le) hd 20) sc.fld_1990

private theorem eq_of_nnreal_lem_436 {w : aux_sym_9833.AuxNs1686} {sc sc' : AuxStruct286} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.AuxNs3805 sc q a) (J' : w.AuxNs3805 sc' q a) (h : J'.Y = J.Y) :
    J'.toAuxStruct96.toAuxStruct302 = J.toAuxStruct96.toAuxStruct302 := by
  unfold aux_sym_9833.AuxNs1686.AuxStruct96.toAuxStruct302
  congr 1

private theorem aux_eq_lem_14801 (sc sc' : AuxStruct286) (h : sc'.T = sc.T ^ 3) : aux_sym_7357.aux_decl_302 sc' 5 = aux_sym_7357.aux_decl_302 sc 4 := by
  have aux_sym_4786 : 0 ≤ sc.T := by linarith [sc.aux_sym_5686]
  unfold aux_sym_7357.aux_decl_302
  rw [h, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786]
  norm_num

theorem dist_log_le_lem_35 (hH : expNnrealDef_4) : ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), Function.Injective (finsetDef_400 𝓔 N) →
    ∀ aux_sym_2776 : ℝ, (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) → Real.log aux_sym_2776 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, aux_sym_2776 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc (Q α.2) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α),
    ∀ (B : aux_sym_1797 → aux_sym_2880 (κ := κ) Q) (X : aux_sym_1797 → aux_sym_8954 𝓔 N), AuxNs2909 (aux_sym_352 B X) →
      dist ((AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y (fun o => zmodFinsetDef_12 1 (B o) (X o)) ⊞₂
          aux_sym_9505 w.A.toAuxStruct53 B)
        ((aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302).Y X ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B) ≤ aux_sym_7357.aux_decl_302 sc 4 := by
  obtain ⟨C₁, c₁, hS⟩ := dist_log_le_lem_49 hH
  refine ⟨C₁, 3 * c₁ + 62, ?_⟩
  intro C c hC hc w sc g hE ε Θ r κ m N _ ϖ i₀ kl aux_sym_2565 h_step_40194 𝓔 hinj aux_sym_2776 h_step_15686 h_step_33487 Q _ hQ h_step_49029 J B X hBX
  obtain ⟨⟨he, h_step_37521⟩, hK, h_step_27655, h_step_49283, h_step_38957, h_step_34540, hlo, h_step_12496, hY⟩ := hE.aux_sym_7415
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_10953 : (1 : ℝ) ≤ g.β := (one_le_pow₀ aux_sym_9572).trans h_step_49283
  have h_step_17974 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have h_step_17555 : ∀ k, k ≤ c → sc.T ^ k ≤ sc.T ^ c := fun k hk => pow_le_pow_right₀ aux_sym_9572 hk
  have h_step_10424 : ∀ k, k ≤ c → sc.e ≤ (sc.T ^ k)⁻¹ := fun k hk =>
    he.trans (inv_anti₀ (by positivity) (h_step_17555 k hk))
  have h_step_32201 : ∀ x : ℝ, 1 ≤ x → ∀ k, 3 * k ≤ c → (x ^ 3) ^ k ≤ x ^ c := by
    intro x hx k hk
    rw [← pow_mul]
    exact pow_le_pow_right₀ hx (by omega)
  have h_step_54324 : (g.β * sc.T ^ 3) ^ c₁ ≤ (g.β * sc.T) ^ c := by
    have h1 : g.β * sc.T ^ 3 ≤ (g.β * sc.T) ^ 3 := by
      rw [mul_pow]
      have : g.β ≤ g.β ^ 3 := le_self_pow₀ h_step_10953 (by norm_num)
      exact mul_le_mul_of_nonneg_right this (by positivity)
    exact (pow_le_pow_left₀ (by positivity) h1 c₁).trans (h_step_32201 _ h_step_17974 c₁ (by omega))
  have h_step_41943 : sc.T ^ 3 ≤ sc.G := by
    have h1 : sc.T ^ 3 ≤ (g.β * sc.T) ^ 3 :=
      pow_le_pow_left₀ aux_sym_4786.le (by nlinarith) 3
    exact h1.trans ((pow_le_pow_right₀ h_step_17974 (by omega : 3 ≤ c)).trans hE.aux_sym_7269)
  have h_step_18935 : sc.e ≤ (sc.T ^ 5)⁻¹ := h_step_10424 5 (by omega)
  set sc' := auxDef_7168 sc h_step_41943 h_step_18935 with h_step_31198
  have hT' : sc'.T = sc.T ^ 3 := rfl
  have aux_sym_7719 : sc'.e = sc.e * sc.T ^ 2 := rfl
  have h_step_14050 : ∀ k, 3 * k + 2 ≤ c → sc.e * sc.T ^ 2 ≤ ((sc.T ^ 3) ^ k)⁻¹ := by
    intro k hk
    have h1 := h_step_10424 (3 * k + 2) (by omega)
    have h2 : (0 : ℝ) < sc.T ^ 2 := by positivity
    calc sc.e * sc.T ^ 2 ≤ (sc.T ^ (3 * k + 2))⁻¹ * sc.T ^ 2 := mul_le_mul_of_nonneg_right h1 h2.le
      _ = ((sc.T ^ 3) ^ k)⁻¹ := by
        rw [pow_add, ← pow_mul, mul_inv]
        field_simp
  have h_step_25574 : aux_sym_6649 c₁ sc' g := by
    refine ⟨⟨⟨?_, h_step_37521⟩, ?_, ?_, ?_, ?_, ?_, hlo, ?_, hY⟩, ?_, ?_, ?_⟩
    · exact h_step_14050 c₁ (by omega)
    · show (g.K : ℝ) ≤ sc.T ^ 3
      exact hK.trans (le_self_pow₀ aux_sym_9572 (by norm_num))
    · show Real.exp (g.K * g.η) ≤ sc.T ^ 3
      exact h_step_27655.trans (le_self_pow₀ aux_sym_9572 (by norm_num))
    · show (sc.T ^ 3) ^ c₁ ≤ g.β
      exact (h_step_32201 _ aux_sym_9572 c₁ (by omega)).trans h_step_49283
    · exact h_step_54324.trans h_step_38957
    · exact h_step_54324.trans h_step_34540
    · show sc.ω.AuxNs397 ⌊sc.lo⌋₊ ((sc.T ^ 3) ^ c₁)⁻¹
      intro P hP
      obtain ⟨h1, h2⟩ := h_step_12496 P hP
      refine ⟨h1, h2.trans ?_⟩
      have hl : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
      have hi : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ 3) ^ c₁)⁻¹ :=
        inv_anti₀ (by positivity) (h_step_32201 _ aux_sym_9572 c₁ (by omega))
      nlinarith
    · exact h_step_54324.trans hE.aux_sym_7269
    · show sc.G ^ c₁ ≤ sc.ω.Λ
      have aux_sym_4939 : (1 : ℝ) ≤ sc.G := by linarith [sc.aux_sym_10381]
      exact (pow_le_pow_right₀ aux_sym_4939 (by omega : c₁ ≤ c)).trans hE.fld_1990
    · obtain ⟨h1, h2, h3⟩ := hE.aux_sym_4140
      refine ⟨?_, ?_, ?_⟩
      · show (10 : ℝ) ^ 5000 ≤ sc.T ^ 3
        exact h1.trans (le_self_pow₀ aux_sym_9572 (by norm_num))
      · show (sc.n : ℝ) * Real.log sc.Y ≤ (sc.T ^ 3) ^ (1 / 1000 : ℝ)
        exact h2.trans (Real.rpow_le_rpow aux_sym_4786.le (le_self_pow₀ aux_sym_9572 (by norm_num)) (by norm_num))
      · show sc.e * sc.T ^ 2 ≤ (sc.T ^ 3) ^ (-20 : ℝ)
        rw [Real.rpow_neg (by positivity), show ((20 : ℝ)) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact h_step_14050 20 (by omega)
  have h_step_6674 : AuxNs6858 C₁ c₁ sc' g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 := by
    refine { h_step_40194 with aux_sym_7420 := ?_, fld_748 := ?_, aux_sym_3267 := ?_ }
    · exact le_trans (by exact_mod_cast hC) h_step_40194.aux_sym_7420
    · show Θ ^ c₁ ≤ sc.T ^ 3
      have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith [h_step_40194.aux_sym_1209]
      exact ((pow_le_pow_right₀ h_step_36657 (by omega : c₁ ≤ c)).trans h_step_40194.fld_748).trans (le_self_pow₀ aux_sym_9572 (by norm_num))
    · show ((C₁ : ℝ) / ε) ^ r * (sc.T ^ 3) ^ c₁ ≤ N
      have hε := h_step_40194.ε_pos
      have h1 : ((C₁ : ℝ) / ε) ^ r ≤ ((C : ℝ) / ε) ^ r :=
        pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast hC) hε.le) r
      have h2 := h_step_32201 _ aux_sym_9572 c₁ (by omega)
      exact le_trans (mul_le_mul h1 h2 (by positivity) (by positivity)) h_step_40194.aux_sym_3267
  have hQ' : ∀ i, aux_sym_2776 * sc'.T ^ c₁ ≤ Q i := by
    intro i
    show aux_sym_2776 * (sc.T ^ 3) ^ c₁ ≤ Q i
    rcases le_or_gt 0 aux_sym_2776 with h0 | h0
    · exact (mul_le_mul_of_nonneg_left (h_step_32201 _ aux_sym_9572 c₁ (by omega)) h0).trans (hQ i)
    · have : aux_sym_2776 * (sc.T ^ 3) ^ c₁ < 0 := mul_neg_of_neg_of_pos h0 (by positivity)
      exact this.le.trans (Nat.cast_nonneg _)
  have h_step_50461 : ∀ i, Real.log (Q i) ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := by
    intro i
    show Real.log (Q i) ≤ (sc.T ^ 3) ^ (1 / 1000 : ℝ) / 2
    have h := Real.rpow_le_rpow aux_sym_4786.le (le_self_pow₀ aux_sym_9572 (by norm_num) : sc.T ≤ sc.T ^ 3)
      (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    linarith [h_step_49029 i]
  have aux_sym_5952 : ∀ α : AuxStruct196 κ m, ∃ J' : w.AuxNs3805 sc' (Q α.2) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α), J'.Y = (J α).Y := by
    intro α
    refine aux_sym_9833.AuxNs1686.AuxNs3805.aux_decl_337 w (J α) rfl rfl rfl rfl ?_ ?_ le_rfl le_rfl (J α).hat
    · show sc.T ≤ sc.T ^ 3
      exact le_self_pow₀ aux_sym_9572 (by norm_num)
    · show sc.e ≤ sc.e * sc.T ^ 2
      exact le_mul_of_one_le_right sc.aux_sym_1729.le (one_le_pow₀ aux_sym_9572)
  choose J' hJ' using aux_sym_5952
  have aux_sym_9871 : (fun α => (J' α).toAuxStruct96.toAuxStruct302) = (fun α => (J α).toAuxStruct96.toAuxStruct302) :=
    funext fun α => eq_of_nnreal_lem_436 (J α) (J' α) (hJ' α)
  have key := hS w sc' g h_step_25574 ε Θ r κ m N ϖ i₀ kl aux_sym_2565 h_step_6674 𝓔 hinj aux_sym_2776 h_step_15686 h_step_33487 Q hQ' h_step_50461 J' B X hBX
  rw [aux_sym_9871, aux_eq_lem_14801 sc sc' hT'] at key
  rw [dist_comm]
  exact key

end aux_sym_10207.Filter.AuxNs3637
