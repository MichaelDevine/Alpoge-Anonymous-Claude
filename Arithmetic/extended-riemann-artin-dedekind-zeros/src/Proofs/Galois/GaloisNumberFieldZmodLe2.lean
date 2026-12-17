module
public import Proofs.Galois.GaloisNumberFieldLog6
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Measure.MeasureGaloisNumberFieldLe109
public import Proofs.Galois.GaloisNumberFieldNnrealLe2
public import Proofs.Galois.GaloisNumberFieldDistLe21
public import Proofs.Measure.MeasureGaloisNumberFieldLe26
public import Proofs.Measure.MeasureGaloisNumberFieldMem2
public import Proofs.Galois.GaloisNumberFieldZmodEqZero2
public import Proofs.Galois.GaloisNumberFieldDistEqZero

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs4356

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs3964

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_5841 {ι κ : Type} [Fintype κ] [DecidableEq ι] (aux_sym_7739 : κ → ι) (f : κ → AuxNs2220 L) (m : ℕ)
    (hf : ∀ k τ j, f k τ j ≤ m)
    (hd : ∀ k k', k ≠ k' → aux_sym_7739 k = aux_sym_7739 k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) (b : ι) (τ) (j) :
    AuxNs3964.finsetSumDef_124 aux_sym_7739 f b τ j ≤ m := by
  unfold AuxNs3964.finsetSumDef_124
  by_cases h : ∃ k₀ ∈ Finset.univ.filter (fun k => aux_sym_7739 k = b), f k₀ τ j ≠ 0
  · obtain ⟨k₀, hk₀, aux_sym_8036⟩ := h
    rw [Finset.sum_eq_single_of_mem k₀ hk₀ (fun k hk h_step_3248 => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hk₀
      exact hd k₀ k (Ne.symm h_step_3248) (hk₀.trans hk.symm) τ j aux_sym_8036)]
    exact hf k₀ τ j
  · push_neg at h
    rw [Finset.sum_eq_zero h]
    exact Nat.zero_le _

theorem aux_decl_293 (hH : AuxNs305.expNnrealDef_4 L) : ∀ aux_sym_6518 k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (aux_sym_7739 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → aux_sym_1797 → aux_sym_8728 E.w.D q) (aux_sym_7894 : ι → aux_sym_1797 → aux_sym_8728 E.w.D q'),
      E.cardDef_121 aux_sym_6518 aux_sym_7739 m q q' X aux_sym_7894 →
    ∀ (r : ℕ) (Θ : ι → aux_sym_4209 L) (s : ℝ), (∀ b, aux_sym_4209.aux_sym_7508 E.g m (Θ b)) → (∀ b, E.AuxNs2658 m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.AuxNs421 m r q → E.AuxNs421 m r q' → (r : ℝ) ≤ E.Z ^ 3 → (∀ b τ j μ, (E.A : ℝ) * (Θ b τ j μ : ℝ) ≤ s) →
      s ≤ E.A → E.g.β ≤ s →
    ∀ f : κ → AuxNs2220 L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → aux_sym_7739 k = aux_sym_7739 k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
      E.S.b (aux_sym_4518 Finset.univ (fun k₁ => E.ℛ.aux_sym_3555 (E.aux_sym_205 (f k₁)) q (X k₁)) ⊞₂ E.auxDef_12045 aux_sym_7739 X aux_sym_7894)
            (E.S.aux_sym_344 (E.finsetDef_364 aux_sym_7739 Θ s X aux_sym_7894)) ≤
          ∑ b, (E.A : ℝ) * sumDef_210 m (Θ b) + s * E.logCardDef_10 κ q + E.g.β * (E.Z ^ k)⁻¹ := by
  intro aux_sym_6518 k
  obtain ⟨c₁, h₁⟩ := aux_sym_10207.AuxNs724.aux_decl_418 hH aux_sym_6518 (k + aux_sym_6518 + 5)
  obtain ⟨aux_sym_1945, hu⟩ := aux_eq_zero_lem_1296 (L := L) (aux_sym_6518 + 2) (k + 2)
  obtain ⟨km, cm, hm⟩ := log_nnreal_le_lem_39 (L := L) aux_sym_6518 (k + 3)
  obtain ⟨cs, h_step_45126⟩ := aux_sym_10207.AuxNs4356.GaloisNumberFieldNs62.aux_sym_16 (L := L) aux_sym_6518
  refine ⟨km, max (max c₁ aux_sym_1945) (max cm cs), ?_⟩
  intro E hE ι κ _ _ _ _ aux_sym_7739 m q q' _ _ X aux_sym_7894 hF r Θ s h_step_23016 h_step_29834 hS hS' hr hΘ hsA hβ f hf hd
  have h_step_20940 := hE.mono (le_trans (le_max_left c₁ aux_sym_1945) (le_max_left _ _))
  have h_step_50981 := hE.mono (le_trans (le_max_right c₁ aux_sym_1945) (le_max_left _ _))
  have h_step_7437 := hE.mono (le_trans (le_max_left cm cs) (le_max_right _ _))
  have h_step_47734 := hE.mono (le_trans (le_max_right cm cs) (le_max_right _ _))
  have h_step_46721 := (aux_sym_10207.AuxNs4135.aux_decl_459 E aux_sym_7739 m q q' X aux_sym_7894 aux_sym_6518 hF).1
  obtain ⟨hm1, h_step_38147, -, h_step_44439, -, h_step_7401, -, -, h_step_47823, -, -, h_step_29836⟩ := id hF
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos aux_sym_1266
  have h_step_45916 : 0 < E.g.β := E.g.fld_2271
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [AuxNs3964.A, Real.coe_toNNReal _ (mul_nonneg h_step_45916.le h_step_1054.le)]
  have h_step_37854 : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hs0 : 0 ≤ s := h_step_45916.le.trans hβ
  set s' : ℝ≥0 := (s / E.A).toNNReal with h_step_47902
  have h_step_31579 : s' ≤ 1 := by
    rw [h_step_47902, Real.toNNReal_le_one]
    exact (div_le_one h_step_37854).2 hsA
  have h_step_9981 : (E.A : ℝ) * (s' : ℝ) = s := by
    rw [h_step_47902, Real.coe_toNNReal _ (div_nonneg hs0 h_step_37854.le)]
    field_simp
  have hmn : m ≤ E.sc.n := by exact_mod_cast h_step_38147.trans E.aux_sym_10437
  have h_step_26231 := aux_le_lem_5841 aux_sym_7739 f m hf hd
  obtain ⟨h_step_33655, h_step_29079, hu0, h_step_51652⟩ := h_step_45126 E h_step_47734 aux_sym_7739 m q q' X aux_sym_7894 hF Θ s' h_step_23016 h_step_31579 f h_step_26231
  have hU : E.finsetDef_364 aux_sym_7739 Θ s X aux_sym_7894 = E.A • (E.finsetDef_88 Θ (fun _ => q') aux_sym_7894 ⊞₂ s' • E.auxDef_12045 aux_sym_7739 X aux_sym_7894) := by
    have hc : E.A * s' = s.toNNReal := by
      apply NNReal.coe_injective
      rw [NNReal.coe_mul, h_step_9981, Real.coe_toNNReal _ hs0]
    rw [AuxNs3964.finsetDef_364, AuxNs3964.finsetDef_88, aux_sym_10020.aux_sym_7451, aux_sym_9833.aux_sym_670, smul_smul, hc]
  rw [hU]
  set Y := aux_sym_4518 Finset.univ (fun k₁ => E.ℛ.aux_sym_3555 (E.aux_sym_205 (f k₁)) q (X k₁)) ⊞₂ E.auxDef_12045 aux_sym_7739 X aux_sym_7894 with h_step_47949
  set Y' := E.finsetDef_131 aux_sym_7739 f q' aux_sym_7894 ⊞₂ E.auxDef_12045 aux_sym_7739 X aux_sym_7894 with h_step_45242
  set u' := E.finsetDef_88 Θ (fun _ => q') aux_sym_7894 ⊞₂ s' • E.auxDef_12045 aux_sym_7739 X aux_sym_7894 with h_step_52376
  have hM : dist Y Y' ≤ (E.Z ^ (k + aux_sym_6518 + 5))⁻¹ := h₁ E h_step_20940 aux_sym_7739 m q q' X aux_sym_7894 hF f hf hd
  have hlip := E.S.aux_sym_195.dist_le_lem_354 Y Y' (aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs74.aux_eq_zero_lem_582 E.S.aux_sym_195 (E.A • u'))
  have h_step_42919 : E.S.b Y (E.S.aux_sym_344 (E.A • u')) - E.S.b Y' (E.S.aux_sym_344 (E.A • u')) ≤
      2 * dist Y Y' * dist (E.S.aux_sym_344 (E.A • u')) AuxNs423.o := (abs_le.mp hlip).2
  have h_step_47938 : (E.A • u').aux_sym_181 = 0 := by
    rw [aux_sym_6440.aux_sym_1080, hu0, mul_zero]
  have hno : dist (E.S.aux_sym_344 (E.A • u')) AuxNs423.o = E.A * aux_sym_2804 u' := by
    have h := E.S.aux_sym_195.dist_eq_lem_21 (E.A • u')
    rw [aux_eq_lem_12444 h_step_47938, aux_sym_10020.aux_eq_lem_14871] at h
    exact h
  have aux_sym_10764 : E.S.b Y' (E.S.aux_sym_344 (E.A • u')) ≤ E.A * aux_sym_6129 (E.S.aux_sym_27 Y') (E.S.aux_sym_27 u') + E.g.β * (E.Z ^ (k + 2))⁻¹ :=
    hu E h_step_50981 Y' u' h_step_33655 hu0 h_step_29079
  have hΓ : Real.log (Fintype.card (κ → aux_sym_8728 E.w.D q)) = E.logCardDef_10 κ q := by
    rw [AuxNs3964.logCardDef_10, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    ring
  have h_step_20452 : ∀ b, E.AuxNs2627 m (E.aux_sym_205 (AuxNs3964.finsetSumDef_124 aux_sym_7739 f b)) q' := fun b =>
    aux_lem_27419 (E := E) (AuxNs3964.finsetSumDef_124 aux_sym_7739 f b) (h_step_26231 b) hm1 hmn h_step_38147 h_step_47823
  have h_step_2247 : ∀ b, E.AuxNs2627 m (Θ b) q' := fun b => ⟨hm1, hmn, h_step_38147, h_step_23016 b, h_step_47823⟩
  have h_step_47158 : Real.log (Fintype.card (κ → aux_sym_8728 E.w.D q)) ≤ E.Z ^ aux_sym_6518 := by rw [hΓ]; exact h_step_7401
  have hmono : aux_sym_6129 (E.S.aux_sym_27 Y') (E.S.aux_sym_27 u') ≤
      ∑ b, sumDef_210 m (Θ b) + (s' : ℝ) * E.logCardDef_10 κ q + (E.Z ^ (k + 3))⁻¹ := by
    rw [← hΓ]
    exact hm E h_step_7437 m r (fun b => E.aux_sym_205 (AuxNs3964.finsetSumDef_124 aux_sym_7739 f b)) Θ (fun _ => q') aux_sym_7894
      (fun o k => E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k o) s' h_step_44439 hr h_step_47158 h_step_31579 h_step_20452 h_step_2247 h_step_29834 (fun _ => hS')
      (fun _ => h_step_29836) h_step_46721
  have aux_sym_6646 : (0 : ℝ) ≤ (E.Z ^ k)⁻¹ := inv_nonneg.2 (pow_nonneg h_step_1054.le _)
  have hZne : E.Z ≠ 0 := h_step_1054.ne'
  have e1 : E.Z ^ (aux_sym_6518 + 2) * E.Z * (E.Z ^ (k + aux_sym_6518 + 5))⁻¹ = (E.Z ^ (k + 2))⁻¹ := by
    rw [show k + aux_sym_6518 + 5 = (k + 2) + (aux_sym_6518 + 2) + 1 by ring, pow_add, pow_add, pow_one]
    field_simp <;> ring
  have e2 : E.Z * (E.Z ^ (k + 3))⁻¹ = (E.Z ^ (k + 2))⁻¹ := by
    rw [show k + 3 = (k + 2) + 1 by ring, pow_succ]
    field_simp <;> ring
  have aux_sym_7858 : 4 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hZ2 : (4 : ℝ) ≤ E.Z ^ 2 := by nlinarith [E.aux_sym_5516]
    rw [pow_add, mul_inv]
    calc 4 * ((E.Z ^ k)⁻¹ * (E.Z ^ 2)⁻¹) = (E.Z ^ k)⁻¹ * (4 * (E.Z ^ 2)⁻¹) := by ring
      _ ≤ (E.Z ^ k)⁻¹ * 1 := by
        apply mul_le_mul_of_nonneg_left _ aux_sym_6646
        rw [← div_eq_mul_inv, div_le_one (by positivity)]
        exact hZ2
      _ = (E.Z ^ k)⁻¹ := mul_one _
  have h_step_13830 : dist (E.S.aux_sym_344 (E.A • u')) AuxNs423.o ≤ E.A * E.Z ^ (aux_sym_6518 + 2) := by
    rw [hno]
    exact mul_le_mul_of_nonneg_left h_step_51652 h_step_37854.le
  have aux_sym_8200 : 2 * dist Y Y' * dist (E.S.aux_sym_344 (E.A • u')) AuxNs423.o ≤ 2 * (E.g.β * (E.Z ^ (k + 2))⁻¹) := by
    have h := mul_le_mul hM h_step_13830 dist_nonneg (inv_nonneg.2 (pow_nonneg h_step_1054.le _))
    have h' : (E.Z ^ (k + aux_sym_6518 + 5))⁻¹ * (E.A * E.Z ^ (aux_sym_6518 + 2)) = E.g.β * (E.Z ^ (k + 2))⁻¹ := by
      rw [hA, ← e1]
      ring
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.trans h'.le) (by norm_num)
  have h_step_38975 : (E.A : ℝ) * aux_sym_6129 (E.S.aux_sym_27 Y') (E.S.aux_sym_27 u') ≤
      ∑ b, (E.A : ℝ) * sumDef_210 m (Θ b) + s * E.logCardDef_10 κ q + E.g.β * (E.Z ^ (k + 2))⁻¹ := by
    calc (E.A : ℝ) * aux_sym_6129 (E.S.aux_sym_27 Y') (E.S.aux_sym_27 u') ≤
          (E.A : ℝ) * (∑ b, sumDef_210 m (Θ b) + (s' : ℝ) * E.logCardDef_10 κ q + (E.Z ^ (k + 3))⁻¹) :=
          mul_le_mul_of_nonneg_left hmono h_step_37854.le
      _ = ∑ b, (E.A : ℝ) * sumDef_210 m (Θ b) + ((E.A : ℝ) * (s' : ℝ)) * E.logCardDef_10 κ q +
          E.g.β * (E.Z * (E.Z ^ (k + 3))⁻¹) := by
          rw [mul_add, mul_add, Finset.mul_sum, hA]
          ring
      _ = _ := by rw [h_step_9981, e2]
  have h4 : 4 * (E.g.β * (E.Z ^ (k + 2))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    calc 4 * (E.g.β * (E.Z ^ (k + 2))⁻¹) = E.g.β * (4 * (E.Z ^ (k + 2))⁻¹) := by ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left aux_sym_7858 h_step_45916.le
  linarith [h_step_42919, aux_sym_8200, aux_sym_10764, h_step_38975, h4]

end aux_sym_10207.AuxNs4356

end
