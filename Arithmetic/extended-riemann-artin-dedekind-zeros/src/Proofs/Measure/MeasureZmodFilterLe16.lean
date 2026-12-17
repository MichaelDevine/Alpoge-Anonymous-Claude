module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Topology.ZmodFilterLogLe3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829

private theorem log_le_lem_516 {Θ : ℝ} (hΘ : 100 ≤ Θ) : Real.log Θ ≤ Θ / 5 := by
  have h := Real.log_le_rpow_div (x := Θ) (ε := 1 / 2) (by linarith) (by norm_num)
  rw [← Real.sqrt_eq_rpow] at h
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ Θ by linarith)
  have h_step_42554 : (10 : ℝ) ≤ Real.sqrt Θ := by
    rw [show (10 : ℝ) = Real.sqrt 100 by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hΘ
  nlinarith

private theorem log_le_lem_106 {Θ : ℝ} {C κ m N : ℕ} (hN : 1 ≤ N) (hC : 1 ≤ C) (hκ : 1 ≤ κ) (hm : 1 ≤ m)
    (hΘ : 100 ≤ Θ) (h_step_36125 : (C : ℝ) ≤ Θ) (h_step_14765 : (κ : ℝ) ≤ Θ) (h_step_22233 : (m : ℝ) ≤ Θ)
    (h_step_5841 : Real.log N ≤ Θ) :
    Real.log ((N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ≤ Θ ^ 2 := by
  have aux_sym_6804 : (0 : ℝ) < N := by exact_mod_cast hN
  have aux_sym_9197 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have h_step_9480 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_step_24126 : (1 : ℝ) ≤ (κ : ℝ) * m := one_le_mul_of_one_le_of_one_le h_step_9480 hm1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  have h_step_55170 : Real.log C ≤ Real.log Θ := Real.log_le_log (by linarith) h_step_36125
  have h_step_55532 : Real.log ((κ : ℝ) * m) ≤ 2 * Real.log Θ := by
    have h2 : Real.log ((κ : ℝ) * m) ≤ Real.log (Θ ^ 2) :=
      Real.log_le_log (by linarith) (by nlinarith)
    rwa [Real.log_pow, Nat.cast_ofNat] at h2
  have h1 : (m : ℝ) * Real.log C ≤ Θ * Real.log Θ :=
    mul_le_mul h_step_22233 h_step_55170 (Real.log_nonneg aux_sym_9197) (by linarith)
  have h2 : (C : ℝ) * Real.log ((κ : ℝ) * m) ≤ Θ * (2 * Real.log Θ) :=
    mul_le_mul h_step_36125 h_step_55532 (Real.log_nonneg h_step_24126) (by linarith)
  have h5 := log_le_lem_516 hΘ
  have aux_sym_10106 : Θ * Real.log Θ ≤ Θ * (Θ / 5) := mul_le_mul_of_nonneg_left h5 (by linarith)
  nlinarith

private theorem le_of_finset_lem_76 {κ m : ℕ} {E : Finset (Fin κ → Fin (m + 1) → ℤ)} {h_step_27860 : ℝ}
    (aux_sym_7917 : ∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ h_step_27860) :
    ∀ z ∈ finsetDef_78 E, ∀ α, |((z α : ℤ) : ℝ)| ≤ h_step_27860 := by
  intro z hz α
  simp only [finsetDef_78, Finset.mem_map] at hz
  obtain ⟨a, ha, rfl⟩ := hz
  exact aux_sym_7917 a ha α.1 α.2

private theorem injective_of_finset_lem_6 {κ m N : ℕ} [NeZero N] (𝓔 : Finset (AuxStruct196 κ m → ℤ)) :
    Function.Injective (finsetDef_400 𝓔 N) := by
  intro x y hxy
  have h : ∀ α, (N : ℤ) * x.1.1 α + ((x.2 α).val : ℤ) = (N : ℤ) * y.1.1 α + ((y.2 α).val : ℤ) :=
    fun α => congrFun hxy α
  have hξ : ∀ α, x.2 α = y.2 α := by
    intro α
    have h' := congrArg (fun z : ℤ => (z : ZMod N)) (h α)
    simpa using h'
  have he : ∀ α, x.1.1 α = y.1.1 α := by
    intro α
    have h' := h α
    rw [hξ α] at h'
    have hN : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
    exact mul_left_cancel₀ hN (by linarith)
  exact Prod.ext (Subtype.ext (funext he)) (funext hξ)

theorem zmod_exp_le_lem_4 : ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∀ (Θ : ℝ) (κ m N : ℕ) [NeZero N], 1 ≤ κ → 1 ≤ m →
    100 ≤ Θ → (C : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → (m : ℝ) ≤ Θ → Real.log N ≤ Θ →
    ∃ E : Finset (Fin κ → Fin (m + 1) → ℤ), (finsetDef_78 E).Nonempty ∧
      Function.Injective (finsetDef_400 (finsetDef_78 E) N) ∧
      (∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ Real.exp (Θ ^ 2)) ∧
      (∀ x α, |(finsetDef_400 (finsetDef_78 E) N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ∧
      1 ≤ (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C ∧
      Real.log ((N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ≤ Θ ^ 2 ∧
      (∑ v, aux_decl_274 v * ∑ i : Fin m,
          aux_sym_4249.aux_sym_10343.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
            fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
              aux_decl_460 v (aux_sym_10369 (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) ≤
        m * aux_sym_4249.aux_sym_10343.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) => ω) +
          κ * (aux_sym_7106 m : ℝ) * aux_sym_9676 + m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4)) := by
  obtain ⟨aux_sym_10572, h_step_16998, hreg⟩ := aux_decl_649
  refine ⟨⌈8 * aux_sym_10572⌉₊, ?_⟩
  intro C hC Θ κ m N _ hκ hm hΘ h_step_36125 h_step_14765 h_step_22233 h_step_5841
  obtain ⟨E, h_step_27860, aux_sym_8036, hRb, aux_sym_7917, hH⟩ := hreg m κ hκ
  have h_step_3777 : 8 * aux_sym_10572 ≤ (C : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hC)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have aux_sym_9197 : 1 ≤ C := by exact_mod_cast (show (1 : ℝ) ≤ C by linarith)
  have h_step_9480 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_step_24126 : (1 : ℝ) ≤ (κ : ℝ) * m := one_le_mul_of_one_le_of_one_le h_step_9480 hm1
  have aux_sym_5417 := log_le_lem_106 (N := N) (by exact_mod_cast hN1) aux_sym_9197 hκ hm hΘ h_step_36125 h_step_14765 h_step_22233 h_step_5841
  have h_step_9863 : 0 ≤ h_step_27860 := by
    obtain ⟨y, hy⟩ := aux_sym_8036
    exact (abs_nonneg _).trans (aux_sym_7917 y hy ⟨0, hκ⟩ 0)
  have hsq : (((m + 1) * κ : ℕ) : ℝ) ^ 2 ≤ 4 * ((κ : ℝ) * m) ^ 2 := by
    push_cast
    have h1 : ((m : ℝ) + 1) * κ ≤ 2 * ((κ : ℝ) * m) := by nlinarith
    have h0 : (0 : ℝ) ≤ ((m : ℝ) + 1) * κ := by positivity
    calc (((m : ℝ) + 1) * κ) ^ 2 ≤ (2 * ((κ : ℝ) * m)) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = 4 * ((κ : ℝ) * m) ^ 2 := by ring
  have aux_sym_10051 : 8 * aux_sym_10572 ^ m ≤ (C : ℝ) ^ m := by
    have h_step_21241 : (8 : ℝ) ≤ 8 ^ m := by
      calc (8 : ℝ) = 8 ^ 1 := by norm_num
        _ ≤ 8 ^ m := pow_le_pow_right₀ (by norm_num) hm
    calc 8 * aux_sym_10572 ^ m ≤ 8 ^ m * aux_sym_10572 ^ m :=
          mul_le_mul_of_nonneg_right h_step_21241 (by positivity)
      _ = (8 * aux_sym_10572) ^ m := (mul_pow _ _ _).symm
      _ ≤ (C : ℝ) ^ m := pow_le_pow_left₀ (by positivity) h_step_3777 m
  have aux_sym_2752 : 2 ≤ C := by exact_mod_cast (show (2 : ℝ) ≤ C by linarith)
  have h_step_19693 : ((κ : ℝ) * m) ^ 2 ≤ ((κ : ℝ) * m) ^ C := pow_le_pow_right₀ h_step_24126 aux_sym_2752
  have hX1 : 1 ≤ ((κ : ℝ) * m) ^ 2 * aux_sym_10572 ^ m := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_step_24126) (one_le_pow₀ h_step_16998)
  have h_step_28928 : h_step_27860 ≤ 4 * ((κ : ℝ) * m) ^ 2 * aux_sym_10572 ^ m :=
    hRb.trans (mul_le_mul_of_nonneg_right hsq (by positivity))
  have h_step_38131 : h_step_27860 + 1 ≤ (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C :=
    calc h_step_27860 + 1 ≤ ((κ : ℝ) * m) ^ 2 * (8 * aux_sym_10572 ^ m) := by nlinarith
      _ ≤ ((κ : ℝ) * m) ^ C * (C : ℝ) ^ m := mul_le_mul h_step_19693     aux_sym_10051 (by positivity) (by positivity)
      _ = (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := mul_comm _ _
  have h_step_4617 : 1 ≤ (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by
    have h1 : (1 : ℝ) ≤ (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by linarith
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ (N : ℝ) * ((C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) := mul_le_mul hN1 h1 (by norm_num) (by linarith)
      _ = (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by ring
  have h_step_4808 : h_step_27860 ≤ (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by
    have h1 : (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C ≤ (N : ℝ) * ((C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) :=
      le_mul_of_one_le_left (by positivity) hN1
    rw [← mul_assoc] at h1
    linarith
  refine ⟨E, aux_sym_8036.map, injective_of_finset_lem_6 _, ?_, ?_, h_step_4617, aux_sym_5417, hH N⟩
  · intro y hy k l
    calc |((y k l : ℤ) : ℝ)| ≤ h_step_27860 := aux_sym_7917 y hy k l
      _ ≤ (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := h_step_4808
      _ = Real.exp (Real.log ((N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C)) :=
          (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (Θ ^ 2) := Real.exp_le_exp.mpr aux_sym_5417
  · intro x α
    have hz := le_of_finset_lem_76 aux_sym_7917 x.1.1 x.1.2 α
    have aux_sym_10642 : (0 : ℝ) ≤ ((x.2 α).val : ℝ) := by positivity
    have h_step_54789 : ((x.2 α).val : ℝ) < N := by exact_mod_cast ZMod.val_lt (x.2 α)
    have hT : (finsetDef_400 (finsetDef_78 E) N x α : ℝ) = (N : ℝ) * (x.1.1 α : ℝ) + ((x.2 α).val : ℝ) := by
      simp [finsetDef_400]
    rw [hT]
    have aux_sym_6804 : (0 : ℝ) ≤ N := by linarith
    calc |(N : ℝ) * (x.1.1 α : ℝ) + ((x.2 α).val : ℝ)|
        ≤ |(N : ℝ) * (x.1.1 α : ℝ)| + |((x.2 α).val : ℝ)| := abs_add_le _ _
      _ = (N : ℝ) * |(x.1.1 α : ℝ)| + ((x.2 α).val : ℝ) := by
          rw [abs_mul, abs_of_nonneg aux_sym_6804, abs_of_nonneg aux_sym_10642]
      _ ≤ (N : ℝ) * h_step_27860 + N := by nlinarith
      _ = (N : ℝ) * (h_step_27860 + 1) := by ring
      _ ≤ (N : ℝ) * ((C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) := mul_le_mul_of_nonneg_left h_step_38131 aux_sym_6804
      _ = (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by ring

end aux_sym_10207.Filter
