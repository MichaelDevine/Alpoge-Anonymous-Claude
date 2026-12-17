module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureFilterNnreal12
public import Proofs.Measure.MeasureMatrixFilterEq4
public import Proofs.Measure.MeasureDistLogLe7
public import Proofs.Measure.MeasureZmodFilter16
public import Proofs.Measure.MeasureFilterLogLe6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs969.MeasureZmodNs87

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs77.MeasureFilterNs20

theorem aux_lem_8022 {w : aux_sym_9833.AuxNs1686} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ h_step_47798 : AuxStruct302 w Γ} {y aux_sym_3429 : AuxStruct302 w Δ} {δ : ℝ} (h : Le act h_step_47798 aux_sym_3429 δ) (h₁ : aux_sym_7087 ξ h_step_47798 0) (h₂ : aux_sym_7087 y aux_sym_3429 0) :
    Le act ξ y δ := by
  have h₁' : aux_sym_7087 h_step_47798 ξ 0 := fun X hX => by rw [dist_comm]; exact h₁ X hX
  have h₂' : aux_sym_7087 aux_sym_3429 y 0 := fun X hX => by rw [dist_comm]; exact h₂ X hX
  have := aux_lem_32163 (aux_lem_9056 h h₁') h₂'
  simpa using this

theorem log_nnreal_le_lem_17 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ) (C : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), Function.Injective (finsetDef_400 𝓔 N) →
    ∀ aux_sym_2776 : ℝ, (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) → Real.log aux_sym_2776 ≤ Θ ^ 2 →
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ∀ v : AuxNs269,
      Le (zmodFinsetDef_5 (𝓔 := 𝓔) (N₁ := N₁)) (auxDef_66 (w := w) m v (finsetDef_400 𝓔 N)) (AuxStruct302.aux_sym_8746 (m : ℝ≥0)) (aux_sym_7357.aux_decl_302 sc 5) := by
  refine ⟨3000, fun c hc w sc g hE ε Θ r κ m N _ ϖ i₀ kl aux_sym_2565 C hS 𝓔 _ aux_sym_2776 _ _ N₁ _ hN₁ v => ?_⟩
  have hT := hE.aux_sym_4140
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have aux_sym_6804 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h_step_36657 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.aux_sym_1209
  have h_step_23845 : (0 : ℝ) ≤ Θ := by linarith
  have h_step_24126 : (κ : ℝ) * (m + 1) ≤ Θ ^ 3 := by
    have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.fld_1062) hS.r_le
    have hm1 : (m : ℝ) + 1 ≤ Θ ^ 2 := by nlinarith [hS.aux_sym_1209]
    calc (κ : ℝ) * (m + 1) ≤ Θ * Θ ^ 2 := mul_le_mul hS.fld_2473 hm1 (by positivity) h_step_23845
      _ = Θ ^ 3 := by ring
  have aux_sym_7601 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_step_36657 hc) hS.fld_748
    have h2 : (Θ ^ 3000) ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 : (Θ ^ 3000) ^ (1 / 1000 : ℝ) = Θ ^ 3 := by
      rw [← Real.rpow_natCast Θ 3000, ← Real.rpow_mul h_step_23845, ← Real.rpow_natCast Θ 3]
      norm_num
    rw [h3] at h2
    exact h2
  have hκ := h_step_24126.trans aux_sym_7601
  have h_step_14994 : (N₁ : ℝ) * sc.T ^ 4 ≤ N :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by norm_num)) (Nat.cast_nonneg _)) hN₁
  have h_step_26125 : N₁ ≤ N := by
    have : (N₁ : ℝ) ≤ N :=
      le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ aux_sym_9572)) h_step_14994
    exact_mod_cast this
  have hsum := MeasureFilterNs17.log_finset_le_lem_42 hT aux_sym_6804 (Nat.cast_nonneg N₁) h_step_14994 hκ
  have hact : ∀ D : AuxStruct196 κ m → ZMod N₁, Function.Bijective fun x : aux_sym_8954 𝓔 N => zmodFinsetDef_5 x D :=
    fun D => MeasureZmodNs118.bijective_of_zmod_lem 𝓔 D
  have h_step_13602 : 0 ≤ (κ : ℝ) * (m + 1) * N₁ / N := by positivity
  have hτ := MeasureZmodNs118.zmod_finset_ne_zero_lem_3 (𝓔 := 𝓔) (N := N) (N₁ := N₁)
  have hh : Real.log (Fintype.piFinset fun _ : AuxStruct196 κ m => ({-1, 0, 1} : Finset ℤ)).card ≤
      (κ : ℝ) * (m + 1) * Real.log 3 := by
    have h3 : ({-1, 0, 1} : Finset ℤ).card = 3 := by decide
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, h3, Nat.cast_pow, Real.log_pow]
    push_cast
    exact le_of_eq (by ring)
  have h_step_12338 : ∀ i : ℕ, Le (zmodFinsetDef_5 (𝓔 := 𝓔) (N₁ := N₁))
      (nnrealDef_50 (w := w) 1 fun a => auxDef_10052 v i (finsetDef_400 𝓔 N a))
      (nnrealDef_50 1 (id : (AuxStruct196 κ m → ZMod N₁) → AuxStruct196 κ m → ZMod N₁))
      (2 * aux_sym_406 ((κ : ℝ) * (m + 1) * N₁ / N) ((κ : ℝ) * (m + 1) * Real.log 3)) := by
    intro i
    refine ⟨hact, fun A X h_step_34477 => ?_⟩
    simp only [eq_of_nnreal_lem_482, one_smul]
    refine aux_sym_10207.AuxNs77.MeasureDistNs24.dist_le_of_log_finset_lem_3 hact (fun a => auxDef_10052 v i (finsetDef_400 𝓔 N a)) id
      (MeasureZmodNs118.aux_sym_6927 𝓔 N)
      (fun e u x => x + auxDef_10052 v i (fun α => ((e α).val : ℤ)) - auxDef_10052 v i ((N : ℤ) • u))
      (fun e u x y hxy => by simpa using hxy) (fun a d => ?_) 0 _
      (fun a d => MeasureZmodNs118.finset_mem_of_zmod_lem h_step_26125 a d) h_step_13602 hτ hh A X h_step_34477
    simp only [MeasureZmodNs118.eq_of_zmod_finset_lem_11, aux_sym_10207.AuxNs77.MeasureMatrixNs60.aux_eq_lem_6722, aux_sym_10207.AuxNs77.MeasureMatrixNs60.aux_eq_lem_987, id]
  have hright : aux_sym_7087 (AuxStruct302.aux_sym_8746 (w := w) (m : ℝ≥0) : AuxStruct302 w (AuxStruct196 κ m → ZMod N₁))
      (aux_decl_49 (fun _ => nnrealDef_50 (w := w) 1 (id : (AuxStruct196 κ m → ZMod N₁) → AuxStruct196 κ m → ZMod N₁)) m) 0 := by
    intro X hX
    have h := nnreal_lt_lem_18 (w := w) (Nat.zero_le m) (0 : ℤ)
      (fun (_ : AuxStruct196 κ m → ZMod N₁) (_ : Unit × Fin (0 + 1)) => (0 : ℤ)) X hX
    simp only [Nat.not_lt_zero, ↓reduceIte] at h
    convert h using 2
    simp [AuxStruct302.aux_sym_8746, nnreal_aux, auxDef_66, finsetDef_102]
  refine aux_lem_29511 (aux_lem_8022 (aux_lem_18612 hact m
    (t := fun i => nnrealDef_50 (w := w) 1 fun a => auxDef_10052 v i (finsetDef_400 𝓔 N a))
    (y := fun _ => nnrealDef_50 (w := w) 1 (id : (AuxStruct196 κ m → ZMod N₁) → AuxStruct196 κ m → ZMod N₁))
    (δ := fun _ => 2 * aux_sym_406 ((κ : ℝ) * (m + 1) * N₁ / N) ((κ : ℝ) * (m + 1) * Real.log 3))
    (fun i _ => h_step_12338 i)) (aux_lem_22274 m v _) hright) hsum

end aux_sym_10207.Filter.AuxNs969.MeasureZmodNs87

end
