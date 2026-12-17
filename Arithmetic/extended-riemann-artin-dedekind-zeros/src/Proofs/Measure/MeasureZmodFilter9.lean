module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureZmodFilterEqZero4
public import Proofs.Measure.MeasureFilterNnrealLe13
public import Proofs.Measure.MeasureZmodFilterLe25
public import Proofs.Measure.MeasureFilterNnrealLe11
public import Proofs.Measure.MeasureZmodFilter16
public import Proofs.Measure.MeasureMatrixDet16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs762

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

set_option maxHeartbeats 800000 in
theorem small (hH : expNnrealDef_4) : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), Function.Injective (finsetDef_400 𝓔 N) →
    ∀ aux_sym_2776 : ℝ, (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) → Real.log aux_sym_2776 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, aux_sym_2776 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc (Q α.2) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α),
    (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N →
      ∀ (X : aux_sym_1797 → aux_sym_8954 𝓔 N) (D : aux_sym_1797 → (AuxStruct196 κ m → ZMod N₁)), AuxNs2909 (fun o => (X o, D o)) →
        dist ((AuxNs207.aux_sym_1960 1 (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302)).Y X)
          ((AuxNs207.aux_sym_1960 1 (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302)).Y fun o => zmodFinsetDef_5 (X o) (D o)) ≤
          aux_sym_7357.aux_decl_302 sc 3) →
      AuxNs207.aux_sym_1607 (AuxNs207.aux_sym_1960 1 (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302)) ≤ aux_sym_7357.aux_decl_302 sc 5 := by
  obtain ⟨C₁, c₁, hO⟩ := MeasureZmodNs77.aux_sym_8686 hH
  obtain ⟨C₃, c₃, h_step_10881⟩ := MeasureZmodNs76.log_nnreal_le_lem_4
  refine ⟨C₁ + C₃ + 1, c₁ + c₃ + 20, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl aux_sym_2565 hS 𝓔 hinj aux_sym_2776 h_step_29691 h_step_33487 Q _ h_step_8187 h_step_21208 J hyp
  classical
  have h_step_42554 : (10 : ℝ) ≤ 10 ^ (5000 : ℕ) := le_self_pow₀ (by norm_num) (by norm_num)
  have h_step_49059 : (2 : ℝ) ≤ sc.T := le_trans (by norm_num) (h_step_42554.trans hE.aux_sym_4140.1)
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_18935 : 0 ≤ aux_sym_7357.aux_decl_302 sc 5 := Real.rpow_nonneg aux_sym_4786.le _
  by_cases hX : ∃ X : aux_sym_1797 → aux_sym_8954 𝓔 N, AuxNs2909 X
  swap
  · simp only [AuxNs207.aux_sym_1607, dif_neg hX]
    exact h_step_18935
  obtain ⟨X₀, h_step_36059⟩ := hX
  have h_step_10439 : (1 : ℝ) ≤ ((C₁ + C₃ + 1 : ℕ) : ℝ) / ε := by
    have aux_sym_9197 : (1 : ℝ) ≤ ((C₁ + C₃ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
    rw [le_div_iff₀ hS.ε_pos]
    linarith [hS.aux_sym_4997]
  have h_step_53901 : 0 < sc.T ^ 10 := pow_pos aux_sym_4786 10
  have h_step_38920 : 2 * sc.T ^ 10 ≤ (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ (((C₁ + C₃ + 1 : ℕ) : ℝ) / ε) ^ r := one_le_pow₀ h_step_10439
    have h2 : sc.T ^ 11 ≤ sc.T ^ (c₁ + c₃ + 20) := pow_le_pow_right₀ aux_sym_9572 (by omega)
    have h3 : 2 * sc.T ^ 10 ≤ sc.T ^ 11 := by
      rw [pow_succ]
      nlinarith
    have h4 := hS.aux_sym_3267
    have h5 := mul_le_mul_of_nonneg_right h1 (pow_pos aux_sym_4786 (c₁ + c₃ + 20)).le
    linarith
  obtain ⟨N₁, h_step_1068⟩ : ∃ n : ℕ, n = ⌊(N : ℝ) / sc.T ^ 10⌋₊ := ⟨_, rfl⟩
  have hq : (2 : ℝ) ≤ (N : ℝ) / sc.T ^ 10 := by
    rw [le_div_iff₀ h_step_53901]
    linarith
  have h_step_37601 : 1 ≤ N₁ := by
    rw [h_step_1068]
    exact Nat.le_floor (by push_cast; linarith)
  haveI : NeZero N₁ := ⟨by omega⟩
  have h_step_38908 : (N₁ : ℝ) * sc.T ^ 10 ≤ N := by
    have h := Nat.floor_le (show (0 : ℝ) ≤ (N : ℝ) / sc.T ^ 10 by positivity)
    rw [← h_step_1068, le_div_iff₀ h_step_53901] at h
    exact h
  have h_step_4555 : (N : ℝ) ≤ 2 * N₁ * sc.T ^ 10 := by
    have h1 := Nat.lt_floor_add_one ((N : ℝ) / sc.T ^ 10)
    rw [← h_step_1068] at h1
    have h2 : (1 : ℝ) ≤ N₁ := by exact_mod_cast h_step_37601
    have h3 : (N : ℝ) / sc.T ^ 10 ≤ 2 * N₁ := by linarith
    rw [div_le_iff₀ h_step_53901] at h3
    linarith
  obtain ⟨D, h_step_32482, h_step_44711⟩ := aux_lem_9289 (AuxStruct196 κ m → ZMod N₁) h_step_36059.1
  have hXD : AuxNs2909 (fun o => (X₀ o, D o)) := aux_sym_3104.2 ⟨h_step_36059, h_step_32482, h_step_44711.symm⟩
  have hf : Function.Bijective (fun p : aux_sym_8954 𝓔 N × (AuxStruct196 κ m → ZMod N₁) => (zmodFinsetDef_5 p.1 p.2, p.2)) := by
    constructor
    · rintro ⟨x, d⟩ ⟨x', d'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      exact Prod.ext ((AuxNs969.MeasureZmodNs118.bijective_of_zmod_lem 𝓔 d).1 h1) rfl
    · rintro ⟨z, d⟩
      obtain ⟨x, hx⟩ := (AuxNs969.MeasureZmodNs118.bijective_of_zmod_lem 𝓔 d).2 z
      exact ⟨(x, d), Prod.ext hx rfl⟩
  have h_step_45997 : AuxNs2909 (fun o => zmodFinsetDef_5 (X₀ o) (D o)) :=
    aux_sym_1069.aux_sym_9113 (E := (fun o => zmodFinsetDef_5 (X₀ o) (D o))) (E' := D) (AuxNs2909.comp hXD (aux_lem_11283 hf))
  have h_step_28698 : dist ((AuxNs207.aux_sym_1960 1 (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302)).Y X₀) ((AuxNs207.aux_sym_1960 1 (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302)).Y (fun o => zmodFinsetDef_5 (X₀ o) (D o))) ≤ aux_sym_7357.aux_decl_302 sc 3 := hyp N₁ h_step_38908 X₀ D hXD
  have hu0 : ((AuxNs207.aux_sym_1960 1 (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302)).Y X₀).aux_sym_181 = 0 := (AuxNs207.aux_sym_1960 1 (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302)).mean X₀ h_step_36059
  have h_step_10444 : aux_sym_34 X₀ ((AuxNs207.aux_sym_1960 1 (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302)).Y X₀) := (AuxNs207.aux_sym_1960 1 (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302)).fix X₀ h_step_36059
  have h_step_6597 : aux_sym_6129 ((aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302).Y (fun o => zmodFinsetDef_5 (X₀ o) (D o))) ((AuxNs207.aux_sym_1960 1 (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302)).Y X₀) ≤ aux_sym_7357.aux_decl_302 sc 4 * aux_sym_2804 ((AuxNs207.aux_sym_1960 1 (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302)).Y X₀) :=
    hO w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl aux_sym_2565 (hS.mono (by omega) (by omega)) 𝓔 hinj aux_sym_2776 h_step_29691 h_step_33487
      Q (fun i => aux_le_lem_4027 sc (Nat.cast_nonneg _) (by omega) (h_step_8187 i)) h_step_21208 J N₁ h_step_38908 h_step_4555 X₀ D hXD _ hu0 h_step_10444
  have hnx : aux_sym_2804 ((aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302).Y (fun o => zmodFinsetDef_5 (X₀ o) (D o))) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    h_step_10881 w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl aux_sym_2565 (hS.mono (by omega) (by omega)) 𝓔 Q h_step_21208 J _ h_step_45997
  have hsq : aux_sym_2804 ((AuxNs207.aux_sym_1960 1 (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302)).Y (fun o => zmodFinsetDef_5 (X₀ o) (D o))) ^ 2 ≤ aux_sym_6129 ((aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302).Y (fun o => zmodFinsetDef_5 (X₀ o) (D o))) ((AuxNs207.aux_sym_1960 1 (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302)).Y (fun o => zmodFinsetDef_5 (X₀ o) (D o))) := MeasureFilterNs5.aux_le_lem_4386 (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302) _ h_step_45997
  have h_step_13830 : aux_sym_2804 ((AuxNs207.aux_sym_1960 1 (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302)).Y X₀) = aux_sym_2804 ((AuxNs207.aux_sym_1960 1 (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302)).Y (fun o => zmodFinsetDef_5 (X₀ o) (D o))) := by
    rw [← AuxNs207.aux_eq_lem_14495 (AuxNs207.aux_sym_1960 1 (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302)) X₀ h_step_36059, ← AuxNs207.aux_eq_lem_14495 (AuxNs207.aux_sym_1960 1 (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302)) (fun o => zmodFinsetDef_5 (X₀ o) (D o)) h_step_45997]
  rw [AuxNs207.aux_eq_lem_14495 (AuxNs207.aux_sym_1960 1 (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302)) (fun o => zmodFinsetDef_5 (X₀ o) (D o)) h_step_45997]
  have aux_sym_10642 : 0 ≤ aux_sym_2804 ((AuxNs207.aux_sym_1960 1 (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302)).Y (fun o => zmodFinsetDef_5 (X₀ o) (D o))) := dist_nonneg
  have hx0 : 0 ≤ aux_sym_2804 ((aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302).Y (fun o => zmodFinsetDef_5 (X₀ o) (D o))) := dist_nonneg
  have h_step_55401 : aux_sym_6129 ((aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302).Y (fun o => zmodFinsetDef_5 (X₀ o) (D o))) ((AuxNs207.aux_sym_1960 1 (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302)).Y (fun o => zmodFinsetDef_5 (X₀ o) (D o))) ≤ aux_sym_2804 ((aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302).Y (fun o => zmodFinsetDef_5 (X₀ o) (D o))) * aux_sym_2804 ((AuxNs207.aux_sym_1960 1 (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302)).Y (fun o => zmodFinsetDef_5 (X₀ o) (D o))) := (abs_le.1 (aux_le_lem_2748 _ _)).2
  have hvx : aux_sym_2804 ((AuxNs207.aux_sym_1960 1 (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302)).Y (fun o => zmodFinsetDef_5 (X₀ o) (D o))) ≤ aux_sym_2804 ((aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302).Y (fun o => zmodFinsetDef_5 (X₀ o) (D o))) := by
    rcases eq_or_lt_of_le aux_sym_10642 with h | h
    · rw [← h]
      exact hx0
    · exact le_of_mul_le_mul_right (by nlinarith [hsq, h_step_55401]) h
  have hsub := (abs_le.1 (aux_le_lem_3977 ((aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302).Y (fun o => zmodFinsetDef_5 (X₀ o) (D o))) ((AuxNs207.aux_sym_1960 1 (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302)).Y (fun o => zmodFinsetDef_5 (X₀ o) (D o))) ((AuxNs207.aux_sym_1960 1 (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302)).Y X₀))).2
  have hdist : dist ((AuxNs207.aux_sym_1960 1 (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302)).Y (fun o => zmodFinsetDef_5 (X₀ o) (D o))) ((AuxNs207.aux_sym_1960 1 (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302)).Y X₀) ≤ aux_sym_7357.aux_decl_302 sc 3 := by
    rw [dist_comm]
    exact h_step_28698
  have h_step_7688 : aux_sym_2804 ((AuxNs207.aux_sym_1960 1 (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302)).Y (fun o => zmodFinsetDef_5 (X₀ o) (D o))) ^ 2 ≤ aux_sym_7357.aux_decl_302 sc 4 * aux_sym_2804 ((AuxNs207.aux_sym_1960 1 (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302)).Y (fun o => zmodFinsetDef_5 (X₀ o) (D o))) + aux_sym_2804 ((aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302).Y (fun o => zmodFinsetDef_5 (X₀ o) (D o))) * aux_sym_7357.aux_decl_302 sc 3 := by
    have h1 := mul_le_mul_of_nonneg_left hdist hx0
    rw [h_step_13830] at h_step_6597
    linarith
  have h_step_9279 : aux_sym_7357.aux_decl_302 sc 3 = sc.T ^ (-(1 / 27 : ℝ)) := by
    unfold aux_sym_7357.aux_decl_302
    norm_num
  have h_step_51153 : aux_sym_7357.aux_decl_302 sc 4 = sc.T ^ (-(1 / 81 : ℝ)) := by
    unfold aux_sym_7357.aux_decl_302
    norm_num
  have h_step_28215 : aux_sym_7357.aux_decl_302 sc 5 = sc.T ^ (-(1 / 243 : ℝ)) := by
    unfold aux_sym_7357.aux_decl_302
    norm_num
  have aux_sym_4030 : aux_sym_7357.aux_decl_302 sc 3 ≤ aux_sym_7357.aux_decl_302 sc 4 := by
    rw [h_step_9279, h_step_51153]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_54178 : 0 ≤ aux_sym_7357.aux_decl_302 sc 3 := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_18104 : 0 ≤ aux_sym_7357.aux_decl_302 sc 4 := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_35489 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg aux_sym_4786.le _
  have hb : aux_sym_2804 ((AuxNs207.aux_sym_1960 1 (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302)).Y (fun o => zmodFinsetDef_5 (X₀ o) (D o))) ^ 2 ≤ 2 * aux_sym_7357.aux_decl_302 sc 4 * sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : aux_sym_7357.aux_decl_302 sc 4 * aux_sym_2804 ((AuxNs207.aux_sym_1960 1 (aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302)).Y (fun o => zmodFinsetDef_5 (X₀ o) (D o))) ≤ aux_sym_7357.aux_decl_302 sc 4 * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_left (hvx.trans hnx) h_step_18104
    have h2 : aux_sym_2804 ((aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302).Y (fun o => zmodFinsetDef_5 (X₀ o) (D o))) * aux_sym_7357.aux_decl_302 sc 3 ≤ sc.T ^ (1 / 1000 : ℝ) * aux_sym_7357.aux_decl_302 sc 4 :=
      mul_le_mul hnx aux_sym_4030 h_step_54178 h_step_35489
    linarith
  have h_step_2030 : 2 * aux_sym_7357.aux_decl_302 sc 4 * sc.T ^ (1 / 1000 : ℝ) ≤ aux_sym_7357.aux_decl_302 sc 5 ^ 2 := by
    rw [h_step_51153, h_step_28215]
    have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      have h : (2 : ℝ) ^ (1000 : ℕ) ≤ sc.T := by
        calc (2 : ℝ) ^ (1000 : ℕ) ≤ 10 ^ (1000 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
          _ ≤ 10 ^ (5000 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
          _ ≤ sc.T := hE.aux_sym_4140.1
      calc (2 : ℝ) = ((2 : ℝ) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)
    have hA : sc.T ^ (-(1 / 81 : ℝ)) * sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (-(1 / 81 : ℝ) + 1 / 1000) :=
      (Real.rpow_add aux_sym_4786 _ _).symm
    have hB : (sc.T ^ (-(1 / 243 : ℝ))) ^ 2 =
        sc.T ^ (-(1 / 81 : ℝ) + 1 / 1000) * sc.T ^ (1 / 243 - 1 / 1000 : ℝ) := by
      rw [← Real.rpow_add aux_sym_4786, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
      norm_num
    have hC : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 243 - 1 / 1000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    have hpos : 0 ≤ sc.T ^ (-(1 / 81 : ℝ) + 1 / 1000) := Real.rpow_nonneg aux_sym_4786.le _
    rw [hB, mul_assoc, hA]
    linarith [mul_le_mul_of_nonneg_left (h2.trans hC) hpos]
  exact le_of_pow_le_pow_left₀ two_ne_zero h_step_18935 (hb.trans h_step_2030)

end aux_sym_10207.Filter.AuxNs762
