module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasurableMeasureFilterEq11
public import Proofs.Measure.MeasurableMeasureGaloisLe3
public import Proofs.Measure.MeasureNnrealFinset6
public import Proofs.Measure.MeasureFilterDistLe15
public import Proofs.Measure.MeasureFilterDistEq10

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.MeasureZmodNs76

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem log_nnreal_le_lem_4 : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)],
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc (Q α.2) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α),
    ∀ X : aux_sym_1797 → aux_sym_8954 𝓔 N, AuxNs2909 X →
      aux_sym_2804 ((aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302).Y X) ≤ sc.T ^ (1 / 1000 : ℝ) := by
  refine ⟨0, 5000, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl aux_sym_2565 hS 𝓔 Q _ hQ J X hX
  classical
  have hΘ : (100 : ℝ) ≤ Θ := hS.aux_sym_1209
  have h_step_986 : Θ ^ 5000 ≤ sc.T := hS.fld_748
  have aux_sym_4786 : 0 ≤ sc.T := le_trans (pow_nonneg (by linarith) _) h_step_986
  have aux_sym_9449 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg aux_sym_4786 _
  have aux_sym_4785 : 4 * Θ ^ 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (4 * Θ ^ 4) ^ 1000 ≤ Θ ^ 5000 := by
      have e1 : (4 * Θ ^ 4) ^ 1000 = 4 ^ 1000 * Θ ^ 4000 := by ring
      have e2 : Θ ^ 5000 = Θ ^ 1000 * Θ ^ 4000 := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) 1000) (by positivity)
    have h2 : (0 : ℝ) ≤ 4 * Θ ^ 4 := by positivity
    have h3 : ((4 * Θ ^ 4) ^ (1000 : ℕ)) ^ ((1000 : ℕ) : ℝ)⁻¹ = 4 * Θ ^ 4 :=
      Real.pow_rpow_inv_natCast h2 (by norm_num)
    calc 4 * Θ ^ 4 = ((4 * Θ ^ 4) ^ (1000 : ℕ)) ^ ((1000 : ℕ) : ℝ)⁻¹ := h3.symm
      _ ≤ sc.T ^ ((1000 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) (h1.trans h_step_986) (by positivity)
      _ = sc.T ^ (1 / 1000 : ℝ) := by norm_num
  have hcard : (Fintype.card (AuxStruct196 κ m) : ℝ) ≤ Θ ^ 4 := by
    have hm : (m : ℝ) ≤ r := by exact_mod_cast hS.fld_1062
    have h1 : (κ : ℝ) * ((m : ℝ) + 1) ≤ Θ * (2 * Θ) :=
      mul_le_mul hS.fld_2473 (by linarith [hS.r_le]) (by positivity) (by linarith)
    have h2 : Θ ^ 2 * 2 ≤ Θ ^ 2 * Θ ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg Θ)
    simp only [AuxStruct196, Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith
  have aux_sym_5417 : Real.log (Fintype.card (aux_sym_2880 (κ := κ) Q)) ≤
      Fintype.card (AuxStruct196 κ m) * (sc.T ^ (1 / 1000 : ℝ) / 2) := by
    simp only [aux_sym_2880, Fintype.card_pi, ZMod.card]
    push_cast
    rw [Real.log_prod (fun α _ => Nat.cast_ne_zero.mpr (NeZero.ne (Q α.2)))]
    calc ∑ α : AuxStruct196 κ m, Real.log (Q α.2 : ℝ) ≤ ∑ _α : AuxStruct196 κ m, sc.T ^ (1 / 1000 : ℝ) / 2 :=
          Finset.sum_le_sum fun α _ => hQ α.2
      _ = Fintype.card (AuxStruct196 κ m) * (sc.T ^ (1 / 1000 : ℝ) / 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases hC : ∃ C : aux_sym_1797 → aux_sym_2880 (κ := κ) Q, AuxNs2909 (aux_sym_352 C X)
  · obtain ⟨C, hCX⟩ := hC
    have e := AuxStruct302.aux_eq_lem_10801 (AuxNs207.nnreal_aux 1 Prod.fst
      (AuxNs207.aux_sym_254 (fun p : aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N => zmodFinsetDef_12 1 p.1 p.2) of_finset_lem_362
        (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302))) C X hCX
    unfold aux_sym_5996
    rw [e]
    have hB : AuxNs2909 fun o => zmodFinsetDef_12 (𝓔 := 𝓔) (N := N) 1 (C o) (X o) :=
      AuxNs207.aux_lem_24513 of_finset_lem_362 (aux_sym_352 C X) hCX
    have hpi := AuxNs3637.le_of_nnreal_lem_16 hE.aux_sym_4140 hS J _ hB
    have h_step_44638 : AuxNs2909 C := (aux_sym_3104.1 hCX).1
    have hF := AuxNs5123.log_card_le_lem w.A.toAuxStruct53 h_step_44638 (Z := C) (fun _ _ h => h)
    have aux_sym_4641 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 C) ≤ sc.T ^ (1 / 1000 : ℝ) / 2 := by
      have h1 : Real.log (Fintype.card (aux_sym_2880 (κ := κ) Q)) ≤ (sc.T ^ (1 / 1000 : ℝ) / 2) ^ 2 := by
        have := mul_le_mul_of_nonneg_right (hcard.trans (by linarith : Θ ^ 4 ≤ sc.T ^ (1 / 1000 : ℝ) / 2))
          (by positivity : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) / 2)
        nlinarith
      nlinarith [aux_sym_6881 (aux_sym_9505 w.A.toAuxStruct53 C)]
    have h_step_34051 : ∀ u : w.A.M.F, aux_sym_2804 (aux_decl_921 X u) ≤ aux_sym_2804 u := by
      intro u
      have h := AuxNs5947.dist_le_lem_83 (W := w.A.toAuxStruct53) X u 0
      rw [AuxNs4126.aux_eq_lem_10327 (AuxNs207.aux_lem_18798 X)] at h
      unfold aux_sym_2804
      exact h
    refine (h_step_34051 _).trans ((aux_sym_7357.aux_sym_7504.aux_le_lem_3726 _ _).trans ?_)
    rw [aux_eq_lem_14871, NNReal.coe_one, one_mul]
    have h_step_44270 : aux_sym_2804 ((AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y fun o => zmodFinsetDef_12 (𝓔 := 𝓔) (N := N) 1 (C o) (X o)) ≤
        Θ ^ 4 := hpi
    show aux_sym_2804 ((AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y fun o => zmodFinsetDef_12 (𝓔 := 𝓔) (N := N) 1 (C o) (X o)) +
      aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 C) ≤ _
    linarith
  · unfold aux_sym_5996
    show aux_sym_2804 (AuxStruct302.aux_sym_7293 _ X) ≤ _
    rw [AuxStruct302.aux_sym_7293, dif_neg hC]
    simpa using aux_sym_9449

end aux_sym_10207.Filter.MeasureZmodNs76

end
