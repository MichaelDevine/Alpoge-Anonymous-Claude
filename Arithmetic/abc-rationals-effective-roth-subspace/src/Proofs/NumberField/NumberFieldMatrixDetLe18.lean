import Proofs.NumberField.NumberFieldPlaceMatrixDefs4
import Proofs.NumberField.NumberFieldPlaceMatrixLe51

noncomputable section
namespace aux_sym_4781.AuxNs4098.AuxNs2724
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open _root_.NumberField aux_sym_5167


section Field
variable {F : Type} [Field F] [NumberField F]

theorem prod_le_of_finset_lem_5 {ι : Type*} (s : Finset ι) (f : ι → F) :
    house (∏ i ∈ s, f i) ≤ ∏ i ∈ s, house (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (house_intCast (K := F) 1).le
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (house_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (house_nonneg _))

theorem det_le_of_matrix_lem_24 {m : ℕ} (M : Matrix (Fin m) (Fin m) F) (E : ℝ)
    (hE : ∀ i j, house (M i j) ≤ E) :
    house M.det ≤ m.factorial * E ^ m := by
  rw [Matrix.det_apply']
  calc house (∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : F) * ∏ i, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin m), house (((Equiv.Perm.sign σ : ℤ) : F) * ∏ i, M (σ i) i) :=
        house_sum_le_sum_house _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), E ^ m := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have hε : house ((Equiv.Perm.sign σ : ℤ) : F) = 1 := by
          rw [house_intCast]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        calc house (((Equiv.Perm.sign σ : ℤ) : F) * ∏ i, M (σ i) i)
            ≤ house ((Equiv.Perm.sign σ : ℤ) : F) * house (∏ i, M (σ i) i) := house_mul_le _ _
          _ ≤ ∏ i, house (M (σ i) i) := by rw [hε, one_mul]; exact prod_le_of_finset_lem_5 _ _
          _ ≤ ∏ _i : Fin m, E := Finset.prod_le_prod₀ (fun i _ => house_nonneg _) fun i _ => hE _ _
          _ = E ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = m.factorial * E ^ m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

theorem aux_eq_lem_9994 {N : ℕ} (y : Fin (N - 1) → Fin N → 𝓞 F) (j : Fin N) :
    ((aux_sym_3289 y j : 𝓞 F) : F) = aux_sym_3289 (fun b i => ((y b i : 𝓞 F) : F)) j := by
  simp only [aux_sym_3289, RingOfIntegers.coe_eq_algebraMap, map_mul, map_pow, map_neg, map_one,
      RingHom.map_det]
  rfl

theorem aux_le_lem_5734 {N : ℕ} (y : Fin (N - 1) → Fin N → F) (E : ℝ) (hE : ∀ b i, house (y b i) ≤ E)
    (j : Fin N) : house (aux_sym_3289 y j) ≤ (N - 1).factorial * E ^ (N - 1) := by
  have h1 : house ((-1 : F) ^ (j : ℕ)) = 1 := by
    have : house (-1 : F) = 1 := by simpa using house_intCast (K := F) (-1)
    rw [house_pow, this, one_pow]
  unfold aux_sym_3289
  calc house ((-1 : F) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (auxDef_7887 j i)))
      ≤ house ((-1 : F) ^ (j : ℕ)) *
          house (Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (auxDef_7887 j i))) :=
              house_mul_le _ _
    _ = house (Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (auxDef_7887 j i))) := by
      rw [h1, one_mul]
    _ ≤ _ := det_le_of_matrix_lem_24 _ E fun b i => hE b _

end Field

theorem aux_lem_31995 (hMN : linIndepDef_11) (h_step_29835 : numberFieldDef_111) (hP : numberFieldFinrankNormDef_11) :
    numberFieldMatrixFinrankDef_16 aux_decl_693 := by
  intro N q d t u hN F _ _ hd B y hy J h_step_5562 aux_sym_5952 ξ hξ h_step_32370 h_step_41913
  obtain ⟨aux_sym_2955, -, -, -, hint, -, h_step_32330, -⟩ := aux_lem_5927
  have hcoe : ∀ j, ((aux_sym_3289 y j : 𝓞 F) : F) = aux_sym_3289 (fun b i => ((y b i : 𝓞 F) : F)) j := aux_eq_lem_9994 y
  obtain ⟨μ, hμ, h_step_48595⟩ := hMN N F hN (fun b i => ((y b i : 𝓞 F) : F)) hy ξ hξ h_step_32370
  obtain ⟨X, hX⟩ : ∃ X : Fin N → F, X = aux_sym_3289 (fun b i => ((y b i : 𝓞 F) : F)) := ⟨_, rfl⟩
  rw [← hX] at h_step_48595
  have h_step_3949 : ∀ j, ((aux_sym_3289 y j : 𝓞 F) : F) = X j := fun j => by rw [hcoe, hX]
  have h_step_23603 : X = μ • ξ := funext fun j => by simp [h_step_48595 j]
  have h_step_46345 : X ≠ 0 := by rw [h_step_23603]; exact smul_ne_zero hμ hξ
  have h_step_40088 : aux_decl_372 X = aux_decl_372 ξ := by rw [h_step_23603]; exact aux_sym_2955 F N ξ μ hμ
  obtain ⟨j₁, j₂, hj, hX1, h_step_37984⟩ := h_step_29835 N F hN X h_step_46345
  have h_step_28908 : aux_sym_3289 y j₁ ≠ 0 := fun h => hX1 (by simpa [h] using (h_step_3949 j₁).symm)
  obtain ⟨a, cc, g, s₀, t₀, M₀, aux_sym_4775, h_step_34372, aux_sym_7333, h_step_39581, hr1, aux_sym_4352, h_step_20222, hcc, aux_sym_2965, hg, hnorm⟩ :=
    hP d F hd (aux_sym_3289 y j₁) (aux_sym_3289 y j₂) h_step_28908
  have h_step_16059 : (![((aux_sym_3289 y j₁ : 𝓞 F) : F), ((aux_sym_3289 y j₂ : 𝓞 F) : F)] : Fin 2 → F) = ![X j₁, X j₂] := by
    rw [h_step_3949, h_step_3949]
  obtain ⟨H, hH⟩ : ∃ H, H = aux_decl_372 (![X j₁, X j₂] : Fin 2 → F) := ⟨_, rfl⟩
  rw [h_step_16059, ← hH] at aux_sym_2965 hnorm
  rw [← hH] at h_step_37984
  obtain ⟨S, hS⟩ : ∃ S, S = numberFieldLogDef_27 F d := ⟨_, rfl⟩
  rw [← hS] at aux_sym_2965 hnorm hg h_step_39581
  have aux_sym_6653 : 0 < d := by rw [← hd]; exact Module.finrank_pos
  have aux_sym_1538 : (1 : ℝ) ≤ d := by exact_mod_cast aux_sym_6653
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := (h_step_32330 F 0 0 (fun _ _ => 0) ∅).1
  have h_step_30116 : 0 ≤ Real.log (matrixISupDef_3 B) := Real.log_nonneg (le_max_left _ _)
  have h_step_28323 : 1 ≤ matrixLogDef_2 B := by unfold matrixLogDef_2; linarith
  have hA : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith
  have hU : (1 : ℝ) ≤ (u : ℝ) + 1 := by have : (0 : ℝ) ≤ u := Nat.cast_nonneg u; linarith
  have hS0 : 0 ≤ S := by
    rw [hS]; unfold numberFieldLogDef_27; exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h_step_49971 : S ≤ 16 * ((d : ℝ) + 1) ^ 2 * matrixLogDef_2 B := by
    rw [hS]; unfold numberFieldLogDef_27 aux_sym_1329 matrixLogDef_2; push_cast
    have h0 : (0 : ℝ) ≤ 16 * ((d : ℝ) + 1) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left
      (show 1 + Real.log |(discr F : ℝ)| ≤ 1 + Real.log |(discr F : ℝ)| + Real.log
          (matrixISupDef_3 B) by linarith) h0
    linarith
  have hc : ((aux_decl_693 N q d t u : ℕ) : ℝ) =
      2 * (N.factorial : ℝ) + 64 * (((d : ℝ) + 1) ^ 3 * ((u : ℝ) + 1) * N) := by
    unfold aux_decl_693; push_cast; ring
  rw [hc] at aux_sym_5952
  obtain ⟨P, hP'⟩ : ∃ P : ℝ, P = ((d : ℝ) + 1) ^ 3 * ((u : ℝ) + 1) * N := ⟨_, rfl⟩
  rw [← hP'] at aux_sym_5952
  have hfac : (1 : ℝ) ≤ N.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero N)
  have h_step_50473 : ((d : ℝ) + 1) ^ 2 ≤ P := by
    rw [hP']
    have h1 : ((d : ℝ) + 1) ^ 2 * 1 ≤ ((d : ℝ) + 1) ^ 2 * (((d : ℝ) + 1) * (((u : ℝ) + 1) * N)) :=
      mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hA
        (one_le_mul_of_one_le_of_one_le hU (by linarith))) (by positivity)
    calc ((d : ℝ) + 1) ^ 2 = ((d : ℝ) + 1) ^ 2 * 1 := (mul_one _).symm
      _ ≤ _ := h1
      _ = _ := by ring
  have hP0 : 0 ≤ P := le_trans (by positivity) h_step_50473
  have h_step_15765 : 0 < J := by
    have h1 := mul_le_mul (show (2 : ℝ) ≤ 2 * N.factorial + 64 * P by linarith) h_step_28323 (by norm_num)
        (by linarith)
    linarith
  have hm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have h_step_8017 : (d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * ((N : ℝ) - 1)) ≤ P := by
    rw [hP']
    have h1 : (d : ℝ) * ((d : ℝ) + 1) ^ 2 ≤ ((d : ℝ) + 1) ^ 3 :=
      calc (d : ℝ) * ((d : ℝ) + 1) ^ 2 ≤ ((d : ℝ) + 1) * ((d : ℝ) + 1) ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
    have h2 : ((u : ℝ) + 1) * ((N : ℝ) - 1) ≤ ((u : ℝ) + 1) * N :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc _ ≤ ((d : ℝ) + 1) ^ 3 * (((u : ℝ) + 1) * N) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by ring
  have aux_sym_10280 : 4 * d * S * (((u : ℝ) + 1) * ((N : ℝ) - 1)) ≤ J := by
    have h1 : 4 * d * S * (((u : ℝ) + 1) * ((N : ℝ) - 1)) ≤
        4 * d * (16 * ((d : ℝ) + 1) ^ 2 * matrixLogDef_2 B) * (((u : ℝ) + 1) * ((N : ℝ) - 1)) := by
      gcongr
    have h2 : 4 * (d : ℝ) * (16 * ((d : ℝ) + 1) ^ 2 * matrixLogDef_2 B) * (((u : ℝ) + 1) * ((N : ℝ) - 1)) =
        64 * ((d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * ((N : ℝ) - 1))) * matrixLogDef_2 B := by ring
    have h3 : 64 * ((d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * ((N : ℝ) - 1))) * matrixLogDef_2 B ≤
        64 * P * matrixLogDef_2 B := by gcongr
    have h4 : 0 ≤ 2 * (N.factorial : ℝ) * matrixLogDef_2 B := by positivity
    linarith
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (1 + 1 / (8 * (N : ℝ))) * J := ⟨_, rfl⟩
  have h_step_33655 : 0 ≤ Y := by rw [hY]; exact mul_nonneg (by positivity) h_step_15765.le
  obtain ⟨h_step_43083, h_step_14704⟩ : ∃ h_step_43083 : ℝ, h_step_43083 = Real.log ((N - 1).factorial : ℝ) + ((N - 1 : ℕ) : ℝ) * Y :=
      ⟨_, rfl⟩
  have h_step_37172 : (1 : ℝ) ≤ ((N - 1).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  have h_step_31895 : 0 ≤ h_step_43083 := by
    rw [h_step_14704]; exact add_nonneg (Real.log_nonneg h_step_37172) (mul_nonneg (Nat.cast_nonneg _) h_step_33655)
  have h_step_40408 : ∀ b i, house (((y b i : 𝓞 F) : F)) ≤ Real.exp Y := fun b i => by
    have h1 := h_step_5562 b i
    rw [← hY] at h1
    unfold aux_sym_349.aux_sym_2211 at h1
    calc house (((y b i : 𝓞 F) : F)) ≤ max 1 (house (((y b i : 𝓞 F) : F))) := le_max_right _ _
      _ = Real.exp (Real.log (max 1 (house (((y b i : 𝓞 F) : F))))) :=
          (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm
      _ ≤ Real.exp Y := Real.exp_le_exp.2 h1
  have h_step_22194 : ∀ j, house (X j) ≤ Real.exp h_step_43083 := fun j => by
    rw [hX]
    refine (aux_le_lem_5734 _ _ h_step_40408 j).trans (le_of_eq ?_)
    rw [h_step_14704, Real.exp_add, Real.exp_log (by linarith), ← Real.exp_nat_mul]
  have hlh : ∀ j, aux_sym_349.aux_sym_2211 (aux_sym_3289 y j) ≤ h_step_43083 := fun j => by
    unfold aux_sym_349.aux_sym_2211
    rw [h_step_3949]
    calc Real.log (max 1 (house (X j))) ≤ Real.log (max 1 (Real.exp h_step_43083)) :=
          Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl (h_step_22194 j))
      _ = h_step_43083 := by rw [max_eq_right (Real.one_le_exp h_step_31895), Real.log_exp]
  have h_step_789 : H ≤ h_step_43083 := by
    rw [hH]
    refine hint F 2 _ h_step_43083 (fun h => hX1 (by simpa using congrFun h 0)) ?_ ?_
    · intro k
      fin_cases k
      · show IsIntegral ℤ (X j₁)
        exact h_step_3949 j₁ ▸ RingOfIntegers.isIntegral_coe (aux_sym_3289 y j₁)
      · show IsIntegral ℤ (X j₂)
        exact h_step_3949 j₂ ▸ RingOfIntegers.isIntegral_coe (aux_sym_3289 y j₂)
    · intro k
      fin_cases k
      · exact h_step_22194 j₁
      · exact h_step_22194 j₂
  have E2 : h_step_43083 + S ≤ N * J := by
    have h1 : Real.log ((N - 1).factorial : ℝ) ≤ N.factorial := by
      have := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos h_step_37172)
      have h2 : ((N - 1).factorial : ℝ) ≤ N.factorial := by
        exact_mod_cast Nat.factorial_le (Nat.sub_le N 1)
      linarith
    have h2 : ((N - 1 : ℕ) : ℝ) * Y ≤ ((N : ℝ) - 7 / 8) * J := by
      rw [hY, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      have h3 : ((N : ℝ) - 1) * (1 + 1 / (8 * (N : ℝ))) ≤ (N : ℝ) - 7 / 8 := by
        have h4 : ((N : ℝ) - 1) / (8 * N) ≤ 1 / 8 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        have h5 : ((N : ℝ) - 1) * (1 + 1 / (8 * (N : ℝ))) =
            (N : ℝ) - 1 + ((N : ℝ) - 1) / (8 * N) := by
          rw [mul_add, mul_one, mul_one_div]
        linarith
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h3 h_step_15765.le
    have h3 : (N.factorial : ℝ) + 16 * ((d : ℝ) + 1) ^ 2 * matrixLogDef_2 B ≤ 7 / 8 * J := by
      have h4 : (N.factorial : ℝ) ≤ N.factorial * matrixLogDef_2 B :=
          le_mul_of_one_le_right (by positivity) h_step_28323
      have h5 : 16 * ((d : ℝ) + 1) ^ 2 * matrixLogDef_2 B ≤ 16 * P * matrixLogDef_2 B := by gcongr
      have aux_sym_10106 : 0 ≤ (N.factorial : ℝ) * matrixLogDef_2 B := by positivity
      have h7 : 0 ≤ P * matrixLogDef_2 B := mul_nonneg hP0 (by linarith)
      linarith
    rw [h_step_14704]
    linarith
  have h_step_26661 : J < ((u : ℝ) + 1) * ((N : ℝ) - 1) * H := by
    rw [h_step_40088.symm] at h_step_41913
    have h1 : J / ((u : ℝ) + 1) < ((N : ℝ) - 1) * H := lt_of_lt_of_le h_step_41913 h_step_37984
    rw [div_lt_iff₀ (by linarith)] at h1
    linarith
  have h_step_28446 : 4 * d * S ≤ H := by
    have h1 : 4 * d * S * (((u : ℝ) + 1) * ((N : ℝ) - 1)) <
        H * (((u : ℝ) + 1) * ((N : ℝ) - 1)) := by
      linarith
    exact le_of_lt (lt_of_mul_lt_mul_right h1 (by positivity))
  have h_step_7039 : S ≤ H / (4 * d) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hwb : (N : ℝ) + 1 ≤ aux_sym_10959 N q d t := by
    have : N + 1 ≤ aux_sym_10959 N q d t := by unfold aux_sym_10959; omega
    exact_mod_cast this
  have h_step_55315 : H / J * J = H := div_mul_cancel₀ H h_step_15765.ne'
  have hsize : ∀ x ∈ [a, cc, s₀, t₀], aux_sym_349.aux_sym_2211 x ≤ (1 + 1 / (4 * (d : ℝ))) * (H / J) * J :=
      fun x hx => by
    rw [mul_assoc, h_step_55315]
    have h1 := aux_sym_2965 x hx
    have h2 : (1 + 1 / (4 * (d : ℝ))) * H = H + H / (4 * d) := by ring
    linarith
  have h_step_10817 : ∀ x ∈ [a, cc, s₀, t₀], aux_sym_349.aux_sym_2211 x ≤ (aux_sym_10959 N q d t : ℝ) * J := fun x hx => by
    have h1 := aux_sym_2965 x hx
    have h2 := mul_le_mul_of_nonneg_right hwb h_step_15765.le
    linarith
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hr1
    exact mul_ne_zero (Int.cast_ne_zero.2 aux_sym_7333) h_step_28908 hr1
  refine ⟨j₁, j₂, aux_sym_4775, M₀, a, cc, g, s₀, t₀, H / J, ?_⟩
  exact
    { aux_sym_9316 := hj
      aux_sym_9365 := h_step_34372
      fld_1589 := aux_sym_7333
      fld_147 := by
        rw [hc, ← hP']
        have h1 : 16 * ((d : ℝ) + 1) ^ 2 * matrixLogDef_2 B ≤ 16 * P * matrixLogDef_2 B := by gcongr
        have h2 : 0 ≤ (N.factorial : ℝ) * matrixLogDef_2 B := by positivity
        have h3 : 0 ≤ P * matrixLogDef_2 B := mul_nonneg hP0 (by linarith)
        linarith
      aux_sym_9384 := hr1
      aux_sym_8888 := aux_sym_4352
      aux_sym_4609 := h_step_20222
      fld_1928 := hg0
      fld_27 := hcc
      h_pos := by
        rw [show ((u : ℝ) + 1) * ((N : ℝ) - 1) * (H / J) =
            ((u : ℝ) + 1) * ((N : ℝ) - 1) * H / J by ring,
          one_lt_div h_step_15765]
        exact h_step_26661
      h_le := by rw [div_le_iff₀ h_step_15765]; linarith
      fld_1715 := hsize a (by simp)
      fld_836 := hsize cc (by simp)
      fld_1745 := by
        have := max_le (hlh j₁) (hlh j₂)
        linarith
      fld_651 := h_step_10817 s₀ (by simp)
      fld_1106 := h_step_10817 t₀ (by simp)
      norm := by
        rw [mul_assoc, h_step_55315]
        have := mul_le_mul_of_nonneg_right aux_sym_1538 hS0
        linarith }

end aux_sym_4781.AuxNs4098.AuxNs2724
