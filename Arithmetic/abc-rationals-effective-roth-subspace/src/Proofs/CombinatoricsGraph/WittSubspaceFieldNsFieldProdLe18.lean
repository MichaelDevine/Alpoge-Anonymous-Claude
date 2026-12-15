import Proofs.WittSubspace.WittSubspaceFieldNsFieldInfPlaceMatrix
import Proofs.WittSubspace.WittSubspaceNs696FinPlaceLe

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open _root_.NumberField Arithmetic2


section Field
variable {F : Type} [Field F] [NumberField F]

theorem prod_le_lem_18 {ι : Type*} (s : Finset ι) (f : ι → F) :
    house (∏ i ∈ s, f i) ≤ ∏ i ∈ s, house (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (house_intCast (K := F) 1).le
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (house_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (house_nonneg _))

theorem det_le_of_matrix_lem_46 {m : ℕ} (M : Matrix (Fin m) (Fin m) F) (E : ℝ)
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
          _ ≤ ∏ i, house (M (σ i) i) := by rw [hε, one_mul]; exact prod_le_lem_18 _ _
          _ ≤ ∏ _i : Fin m, E := Finset.prod_le_prod₀ (fun i _ => house_nonneg _) fun i _ => hE _ _
          _ = E ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = m.factorial * E ^ m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

theorem combinatorics_graph_eq_lem_3740 {N : ℕ} (y : Fin (N - 1) → Fin N → 𝓞 F) (j : Fin N) :
    ((mvpolyPolyDef_418 y j : 𝓞 F) : F) = mvpolyPolyDef_418 (fun b i => ((y b i : 𝓞 F) : F)) j := by
  simp only [mvpolyPolyDef_418, RingOfIntegers.coe_eq_algebraMap, map_mul, map_pow, map_neg, map_one,
      RingHom.map_det]
  rfl

theorem combinatorics_graph_le_lem_1716 {N : ℕ} (y : Fin (N - 1) → Fin N → F) (E : ℝ) (hE : ∀ b i, house (y b i) ≤ E)
    (j : Fin N) : house (mvpolyPolyDef_418 y j) ≤ (N - 1).factorial * E ^ (N - 1) := by
  have h1 : house ((-1 : F) ^ (j : ℕ)) = 1 := by
    have : house (-1 : F) = 1 := by simpa using house_intCast (K := F) (-1)
    rw [house_pow, this, one_pow]
  unfold mvpolyPolyDef_418
  calc house ((-1 : F) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (IsMatrixLinearLtPred40 j i)))
      ≤ house ((-1 : F) ^ (j : ℕ)) *
          house (Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (IsMatrixLinearLtPred40 j i))) :=
              house_mul_le _ _
    _ = house (Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (IsMatrixLinearLtPred40 j i))) := by
      rw [h1, one_mul]
    _ ≤ _ := det_le_of_matrix_lem_46 _ E fun b i => hE b _

end Field

theorem combinatorics_graph_prop_lem_1572 (hMN : IsLinIndepExistsPred18) (h_step_hyp_33864 : IsWittSubspaceExistsPred142) (hP : IsFinrankExistsPred194) :
    IsFinrankLinIndepMatrixNeZeroPred4 kappa27 := by
  intro N q d t u hN F _ _ hd B y hy J h_step_hyp_6362 matrix_eq_zero_lem_168 ξ hξ h_eq_hyp_5628 h_eq_hyp_7314
  obtain ⟨supp_deg_mem_lem, -, -, -, hint, -, h_scheme_hyp_30, -⟩ := log_height_eq_lem_8
  have hcoe : ∀ j, ((mvpolyPolyDef_418 y j : 𝓞 F) : F) = mvpolyPolyDef_418 (fun b i => ((y b i : 𝓞 F) : F)) j := combinatorics_graph_eq_lem_3740 y
  obtain ⟨μ, hμ, h_ne_zero_hyp_1816⟩ := hMN N F hN (fun b i => ((y b i : 𝓞 F) : F)) hy ξ hξ h_eq_hyp_5628
  obtain ⟨X, hX⟩ : ∃ X : Fin N → F, X = mvpolyPolyDef_418 (fun b i => ((y b i : 𝓞 F) : F)) := ⟨_, rfl⟩
  rw [← hX] at h_ne_zero_hyp_1816
  have h_step_hyp_4502 : ∀ j, ((mvpolyPolyDef_418 y j : 𝓞 F) : F) = X j := fun j => by rw [hcoe, hX]
  have h_step_hyp_26674 : X = μ • ξ := funext fun j => by simp [h_ne_zero_hyp_1816 j]
  have h_mem_hyp_3608 : X ≠ 0 := by rw [h_step_hyp_26674]; exact smul_ne_zero hμ hξ
  have h_le_hyp_11190 : affineHeight X = affineHeight ξ := by rw [h_step_hyp_26674]; exact supp_deg_mem_lem F N ξ μ hμ
  obtain ⟨j₁, j₂, hj, hX1, h_cont_hyp_184⟩ := h_step_hyp_33864 N F hN X h_mem_hyp_3608
  have h_eq_hyp_4992 : mvpolyPolyDef_418 y j₁ ≠ 0 := fun h => hX1 (by simpa [h] using (h_step_hyp_4502 j₁).symm)
  obtain ⟨a, cc, g, s₀, t₀, M₀, combinatoricsGraphDef_306, h_step_hyp_38906, prop_fld_1538, h_step_hyp_44836, hr1, norm_le_lem_480, h_step_hyp_22856, hcc, log_height_finrank_log_le_lem_8, hg, hnorm⟩ :=
    hP d F hd (mvpolyPolyDef_418 y j₁) (mvpolyPolyDef_418 y j₂) h_eq_hyp_4992
  have h_step_hyp_18170 : (![((mvpolyPolyDef_418 y j₁ : 𝓞 F) : F), ((mvpolyPolyDef_418 y j₂ : 𝓞 F) : F)] : Fin 2 → F) = ![X j₁, X j₂] := by
    rw [h_step_hyp_4502, h_step_hyp_4502]
  obtain ⟨H, hH⟩ : ∃ H, H = affineHeight (![X j₁, X j₂] : Fin 2 → F) := ⟨_, rfl⟩
  rw [h_step_hyp_18170, ← hH] at log_height_finrank_log_le_lem_8 hnorm
  rw [← hH] at h_cont_hyp_184
  obtain ⟨S, hS⟩ : ∃ S, S = discrLogAbsDef_10 F d := ⟨_, rfl⟩
  rw [← hS] at log_height_finrank_log_le_lem_8 hnorm hg h_step_hyp_44836
  have core_arithmetic_exists_lem_828 : 0 < d := by rw [← hd]; exact Module.finrank_pos
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by exact_mod_cast core_arithmetic_exists_lem_828
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := (h_scheme_hyp_30 F 0 0 (fun _ _ => 0) ∅).1
  have h_exp_hyp_84 : 0 ≤ Real.log (matrixMatrixDef_218 B) := Real.log_nonneg (le_max_left _ _)
  have h_step_hyp_32114 : 1 ≤ finPlaceDiscrLogDef_2 B := by unfold finPlaceDiscrLogDef_2; linarith
  have hA : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith
  have hU : (1 : ℝ) ≤ (u : ℝ) + 1 := by have : (0 : ℝ) ≤ u := Nat.cast_nonneg u; linarith
  have hS0 : 0 ≤ S := by
    rw [hS]; unfold discrLogAbsDef_10; exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h_le_hyp_13786 : S ≤ 16 * ((d : ℝ) + 1) ^ 2 * finPlaceDiscrLogDef_2 B := by
    rw [hS]; unfold discrLogAbsDef_10 kappa3 finPlaceDiscrLogDef_2; push_cast
    have h0 : (0 : ℝ) ≤ 16 * ((d : ℝ) + 1) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left
      (show 1 + Real.log |(discr F : ℝ)| ≤ 1 + Real.log |(discr F : ℝ)| + Real.log
          (matrixMatrixDef_218 B) by linarith) h0
    linarith
  have hc : ((kappa27 N q d t u : ℕ) : ℝ) =
      2 * (N.factorial : ℝ) + 64 * (((d : ℝ) + 1) ^ 3 * ((u : ℝ) + 1) * N) := by
    unfold kappa27; push_cast; ring
  rw [hc] at matrix_eq_zero_lem_168
  obtain ⟨P, hP'⟩ : ∃ P : ℝ, P = ((d : ℝ) + 1) ^ 3 * ((u : ℝ) + 1) * N := ⟨_, rfl⟩
  rw [← hP'] at matrix_eq_zero_lem_168
  have hfac : (1 : ℝ) ≤ N.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero N)
  have h_le_hyp_13944 : ((d : ℝ) + 1) ^ 2 ≤ P := by
    rw [hP']
    have h1 : ((d : ℝ) + 1) ^ 2 * 1 ≤ ((d : ℝ) + 1) ^ 2 * (((d : ℝ) + 1) * (((u : ℝ) + 1) * N)) :=
      mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hA
        (one_le_mul_of_one_le_of_one_le hU (by linarith))) (by positivity)
    calc ((d : ℝ) + 1) ^ 2 = ((d : ℝ) + 1) ^ 2 * 1 := (mul_one _).symm
      _ ≤ _ := h1
      _ = _ := by ring
  have hP0 : 0 ≤ P := le_trans (by positivity) h_le_hyp_13944
  have h_lt_hyp_600 : 0 < J := by
    have h1 := mul_le_mul (show (2 : ℝ) ≤ 2 * N.factorial + 64 * P by linarith) h_step_hyp_32114 (by norm_num)
        (by linarith)
    linarith
  have hm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have h_sum_le_hyp_20 : (d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * ((N : ℝ) - 1)) ≤ P := by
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
  have CoreArithmeticNs3744 : 4 * d * S * (((u : ℝ) + 1) * ((N : ℝ) - 1)) ≤ J := by
    have h1 : 4 * d * S * (((u : ℝ) + 1) * ((N : ℝ) - 1)) ≤
        4 * d * (16 * ((d : ℝ) + 1) ^ 2 * finPlaceDiscrLogDef_2 B) * (((u : ℝ) + 1) * ((N : ℝ) - 1)) := by
      gcongr
    have h2 : 4 * (d : ℝ) * (16 * ((d : ℝ) + 1) ^ 2 * finPlaceDiscrLogDef_2 B) * (((u : ℝ) + 1) * ((N : ℝ) - 1)) =
        64 * ((d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * ((N : ℝ) - 1))) * finPlaceDiscrLogDef_2 B := by ring
    have h3 : 64 * ((d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * ((N : ℝ) - 1))) * finPlaceDiscrLogDef_2 B ≤
        64 * P * finPlaceDiscrLogDef_2 B := by gcongr
    have h4 : 0 ≤ 2 * (N.factorial : ℝ) * finPlaceDiscrLogDef_2 B := by positivity
    linarith
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (1 + 1 / (8 * (N : ℝ))) * J := ⟨_, rfl⟩
  have h_mem_hyp_2608 : 0 ≤ Y := by rw [hY]; exact mul_nonneg (by positivity) h_lt_hyp_600.le
  obtain ⟨h_eq_hyp_7516, h_le_hyp_4022⟩ : ∃ h_eq_hyp_7516 : ℝ, h_eq_hyp_7516 = Real.log ((N - 1).factorial : ℝ) + ((N - 1 : ℕ) : ℝ) * Y :=
      ⟨_, rfl⟩
  have h_step_hyp_42144 : (1 : ℝ) ≤ ((N - 1).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  have h_eq_hyp_5540 : 0 ≤ h_eq_hyp_7516 := by
    rw [h_le_hyp_4022]; exact add_nonneg (Real.log_nonneg h_step_hyp_42144) (mul_nonneg (Nat.cast_nonneg _) h_mem_hyp_2608)
  have h_submodule_mem_hyp_62 : ∀ b i, house (((y b i : 𝓞 F) : F)) ≤ Real.exp Y := fun b i => by
    have h1 := h_step_hyp_6362 b i
    rw [← hY] at h1
    unfold WittSubspaceNs70.logHeightFinrankDef_2 at h1
    calc house (((y b i : 𝓞 F) : F)) ≤ max 1 (house (((y b i : 𝓞 F) : F))) := le_max_right _ _
      _ = Real.exp (Real.log (max 1 (house (((y b i : 𝓞 F) : F))))) :=
          (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm
      _ ≤ Real.exp Y := Real.exp_le_exp.2 h1
  have h_step_hyp_25070 : ∀ j, house (X j) ≤ Real.exp h_eq_hyp_7516 := fun j => by
    rw [hX]
    refine (combinatorics_graph_le_lem_1716 _ _ h_submodule_mem_hyp_62 j).trans (le_of_eq ?_)
    rw [h_le_hyp_4022, Real.exp_add, Real.exp_log (by linarith), ← Real.exp_nat_mul]
  have hlh : ∀ j, WittSubspaceNs70.logHeightFinrankDef_2 (mvpolyPolyDef_418 y j) ≤ h_eq_hyp_7516 := fun j => by
    unfold WittSubspaceNs70.logHeightFinrankDef_2
    rw [h_step_hyp_4502]
    calc Real.log (max 1 (house (X j))) ≤ Real.log (max 1 (Real.exp h_eq_hyp_7516)) :=
          Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl (h_step_hyp_25070 j))
      _ = h_eq_hyp_7516 := by rw [max_eq_right (Real.one_le_exp h_eq_hyp_5540), Real.log_exp]
  have h_le_hyp_196 : H ≤ h_eq_hyp_7516 := by
    rw [hH]
    refine hint F 2 _ h_eq_hyp_7516 (fun h => hX1 (by simpa using congrFun h 0)) ?_ ?_
    · intro k
      fin_cases k
      · show IsIntegral ℤ (X j₁)
        exact h_step_hyp_4502 j₁ ▸ RingOfIntegers.isIntegral_coe (mvpolyPolyDef_418 y j₁)
      · show IsIntegral ℤ (X j₂)
        exact h_step_hyp_4502 j₂ ▸ RingOfIntegers.isIntegral_coe (mvpolyPolyDef_418 y j₂)
    · intro k
      fin_cases k
      · exact h_step_hyp_25070 j₁
      · exact h_step_hyp_25070 j₂
  have E2 : h_eq_hyp_7516 + S ≤ N * J := by
    have h1 : Real.log ((N - 1).factorial : ℝ) ≤ N.factorial := by
      have := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos h_step_hyp_42144)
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
      exact mul_le_mul_of_nonneg_right h3 h_lt_hyp_600.le
    have h3 : (N.factorial : ℝ) + 16 * ((d : ℝ) + 1) ^ 2 * finPlaceDiscrLogDef_2 B ≤ 7 / 8 * J := by
      have h4 : (N.factorial : ℝ) ≤ N.factorial * finPlaceDiscrLogDef_2 B :=
          le_mul_of_one_le_right (by positivity) h_step_hyp_32114
      have h5 : 16 * ((d : ℝ) + 1) ^ 2 * finPlaceDiscrLogDef_2 B ≤ 16 * P * finPlaceDiscrLogDef_2 B := by gcongr
      have core_arithmetic_eq_lem_23628 : 0 ≤ (N.factorial : ℝ) * finPlaceDiscrLogDef_2 B := by positivity
      have h7 : 0 ≤ P * finPlaceDiscrLogDef_2 B := mul_nonneg hP0 (by linarith)
      linarith
    rw [h_le_hyp_4022]
    linarith
  have h_step_hyp_30206 : J < ((u : ℝ) + 1) * ((N : ℝ) - 1) * H := by
    rw [h_le_hyp_11190.symm] at h_eq_hyp_7314
    have h1 : J / ((u : ℝ) + 1) < ((N : ℝ) - 1) * H := lt_of_lt_of_le h_eq_hyp_7314 h_cont_hyp_184
    rw [div_lt_iff₀ (by linarith)] at h1
    linarith
  have h_eq_hyp_4918 : 4 * d * S ≤ H := by
    have h1 : 4 * d * S * (((u : ℝ) + 1) * ((N : ℝ) - 1)) <
        H * (((u : ℝ) + 1) * ((N : ℝ) - 1)) := by
      linarith
    exact le_of_lt (lt_of_mul_lt_mul_right h1 (by positivity))
  have h_eq_hyp_1224 : S ≤ H / (4 * d) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hwb : (N : ℝ) + 1 ≤ coreArithmeticDef_2932 N q d t := by
    have : N + 1 ≤ coreArithmeticDef_2932 N q d t := by unfold coreArithmeticDef_2932; omega
    exact_mod_cast this
  have h_le_hyp_15222 : H / J * J = H := div_mul_cancel₀ H h_lt_hyp_600.ne'
  have hsize : ∀ x ∈ [a, cc, s₀, t₀], WittSubspaceNs70.logHeightFinrankDef_2 x ≤ (1 + 1 / (4 * (d : ℝ))) * (H / J) * J :=
      fun x hx => by
    rw [mul_assoc, h_le_hyp_15222]
    have h1 := log_height_finrank_log_le_lem_8 x hx
    have h2 : (1 + 1 / (4 * (d : ℝ))) * H = H + H / (4 * d) := by ring
    linarith
  have h_mem_hyp_874 : ∀ x ∈ [a, cc, s₀, t₀], WittSubspaceNs70.logHeightFinrankDef_2 x ≤ (coreArithmeticDef_2932 N q d t : ℝ) * J := fun x hx => by
    have h1 := log_height_finrank_log_le_lem_8 x hx
    have h2 := mul_le_mul_of_nonneg_right hwb h_lt_hyp_600.le
    linarith
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hr1
    exact mul_ne_zero (Int.cast_ne_zero.2 prop_fld_1538) h_eq_hyp_4992 hr1
  refine ⟨j₁, j₂, combinatoricsGraphDef_306, M₀, a, cc, g, s₀, t₀, H / J, ?_⟩
  exact
    { mvpoly_poly_matrix_exists_lem_12 := hj
      core_arithmetic_le_lem_5736 := h_step_hyp_38906
      val_fld_3598 := prop_fld_1538
      prop_fld_136 := by
        rw [hc, ← hP']
        have h1 : 16 * ((d : ℝ) + 1) ^ 2 * finPlaceDiscrLogDef_2 B ≤ 16 * P * finPlaceDiscrLogDef_2 B := by gcongr
        have h2 : 0 ≤ (N.factorial : ℝ) * finPlaceDiscrLogDef_2 B := by positivity
        have h3 : 0 ≤ P * finPlaceDiscrLogDef_2 B := mul_nonneg hP0 (by linarith)
        linarith
      PrimeStruct136 := hr1
      mvpoly_poly_exists_of_finrank_lem_4 := norm_le_lem_480
      ncard_eq_lem_16 := h_step_hyp_22856
      prop_fld_1524 := hg0
      val_fld_62 := hcc
      h_pos := by
        rw [show ((u : ℝ) + 1) * ((N : ℝ) - 1) * (H / J) =
            ((u : ℝ) + 1) * ((N : ℝ) - 1) * H / J by ring,
          one_lt_div h_lt_hyp_600]
        exact h_step_hyp_30206
      h_le := by rw [div_le_iff₀ h_lt_hyp_600]; linarith
      prop_fld_1350 := hsize a (by simp)
      prop_fld_624 := hsize cc (by simp)
      prop_fld_1372 := by
        have := max_le (hlh j₁) (hlh j₂)
        linarith
      prop_fld_478 := h_mem_hyp_874 s₀ (by simp)
      prop_fld_842 := h_mem_hyp_874 t₀ (by simp)
      norm := by
        rw [mul_assoc, h_le_hyp_15222]
        have := mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_3242 hS0
        linarith }

end ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
