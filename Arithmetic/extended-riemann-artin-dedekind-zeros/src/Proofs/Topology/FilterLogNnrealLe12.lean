module
public import Proofs.Topology.ZmodFilterLog6
public import Proofs.Finset.LogNnrealFinset7
public import Proofs.Measure.MeasureZmodFilter25
public import Proofs.Measure.MeasureMatrixZmodEq17
public import Proofs.Measure.MeasureZmodFilter11
public import Proofs.Measure.MeasureDistNnreal2
public import Proofs.Measure.MeasureFilterNnreal11
public import Proofs.Measure.MeasureNnreal4
public import Proofs.Finset.LogFinsetCardNonempty

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base.AuxNs1762

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.Filter aux_sym_10207.AuxNs77 aux_sym_10207.AuxNs259 aux_sym_10207.AuxNs829

theorem log_le_lem_348 (hH : aux_sym_9833.expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∀ aux_sym_8737 : ℕ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (h η ε Θ : ℝ) (m κ kl aux_sym_2565 N R : ℕ) [NeZero N],
    ∀ hS : AuxNs3334 ce C c B x sc h η ε Θ m κ kl aux_sym_2565 N R,
    ∀ (e q : ℕ) [NeZero q], 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
      e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) → (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q →
      Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ (a : Fin κ → ℕ → ℝ → ℝ≥0), (∀ φ, aux_sym_9833.integralNnrealFinsetDef sc.n (a φ) (a φ) ≤ sc.T) →
    ∀ J₀ : ∀ φ, w.AuxNs3805 sc q (a φ),
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), finsetDef_284 aux_sym_8737 𝓔 N →
      (N : ℝ) * (aux_sym_8737 : ℝ) ^ m * ((κ : ℝ) * m) ^ aux_sym_8737 * sc.T ^ 4 ≤ 2 ^ e →
    ∀ v : AuxNs269, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      AuxNs5581 (AuxStruct302.smul (aux_sym_4323 v) (aux_sym_86.aux_sym_201 (fun _ : AuxStruct196 κ m => 2 ^ e) v 0 (aux_sym_86.zmodNnrealDef_29 (Q := fun _ : AuxStruct196 κ m => q) 0 fun α => J₀ α.1)))
        (((κ * ⌈(nnrealDef_219 h : ℝ) * sc.G ^ 2⌉₊ : ℕ) : ℝ) / (nnrealDef_219 h : ℝ)) (aux_sym_7357.aux_decl_302 sc 5) := by
  refine ⟨0, fun ce _ aux_sym_8737 => ⟨0, fun C _ => ⟨3000, fun c hc => ?_⟩⟩⟩
  intro B x w sc h η ε Θ m κ kl aux_sym_2565 N R _ hS e q _ he1 aux_sym_5187 hq hlq a ha J₀ 𝓔 h_step_45126 hN v aux_sym_6589
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith [hS.aux_sym_1209]
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_7601 : Θ ^ (3 : ℕ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h_step_10790 : Θ ^ (3000 : ℕ) ≤ sc.T := (pow_le_pow_right₀ h_step_36657 hc).trans hS.fld_2450
    have hr := Real.rpow_le_rpow (by positivity) h_step_10790 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    have he : (Θ ^ (3000 : ℕ)) ^ (1 / 1000 : ℝ) = Θ ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
      norm_num
    rw [he] at hr
    exact hr
  have hm : (m : ℝ) ≤ Θ := hS.fld_2815
  have hκ : (κ : ℝ) ≤ Θ := hS.fld_1792
  have h_step_51869 : ∀ u : ℤ, v = some u → |u| ≤ 2 := by
    intro u hu
    rcases aux_sym_6589 with aux_sym_6589 | aux_sym_6589 | aux_sym_6589 <;> rw [aux_sym_6589] at hu <;> simp at hu <;> subst hu <;> norm_num
  have h_step_19795 : ((aux_sym_4323 v : ℝ≥0) : ℝ) ≤ 4 := by
    cases v with
    | none => simp [aux_sym_4323]
    | some _ => simp [aux_sym_4323]; norm_num
  have hρ : ((aux_sym_4323 v : ℝ≥0) : ℝ) + m + ((0 : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : (4 : ℝ) + Θ ≤ Θ ^ (3 : ℕ) := by
      have h1 : 2 * Θ ≤ Θ * Θ := by nlinarith [hS.aux_sym_1209]
      have h2 : Θ * Θ ≤ Θ ^ (3 : ℕ) := by
        rw [pow_succ, pow_two]
        nlinarith [hS.aux_sym_1209]
      linarith [hS.aux_sym_1209]
    simp only [NNReal.coe_zero, add_zero]
    linarith
  have h_step_40752 : (1 : ℝ) ≤ sc.Y := by linarith [sc.aux_le_lem_6323]
  have aux_sym_8602 : 0 < h := hS.hh
  have h_step_36435 : 1 ≤ h * sc.T := by
    have h1 : 1 ≤ sc.T ^ c := one_le_pow₀ (by linarith [sc.aux_sym_5686])
    have h2 : sc.T ^ c ≤ h := hS.aux_sym_4392.fld_2143
    nlinarith [sc.aux_sym_5686]
  have h_step_25392 : 10 * h ≤ sc.Y := by
    have h1 : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ h_step_36435 (by omega)
    have h2 : (h * sc.T) ^ c ≤ sc.lo := hS.aux_sym_4392.aux_sym_4805
    have h3 : sc.lo ≤ sc.Y := sc.aux_le_lem_5434
    nlinarith [sc.aux_sym_5686]
  have h_step_35208 : sc.Y ^ (3 * sc.n) ≤ (2 : ℝ) ^ e := by
    have hl : Real.log (sc.Y ^ (3 * sc.n)) ≤ Real.log ((2 : ℝ) ^ e) := by
      rw [Real.log_pow, Real.log_pow]
      push_cast
      linarith
    exact (Real.log_le_log_iff (by positivity) (by positivity)).1 hl
  have hn1 : 1 ≤ sc.n := sc.aux_sym_1418
  have aux_sym_5406 : sc.Y ^ sc.n * (10 * h) ≤ (2 : ℝ) ^ e := by
    have h_step_42197 : sc.Y ≤ sc.Y ^ (2 * sc.n) := le_self_pow₀ h_step_40752 (by omega)
    calc sc.Y ^ sc.n * (10 * h) ≤ sc.Y ^ sc.n * sc.Y ^ (2 * sc.n) := by
          gcongr
          exact h_step_25392.trans h_step_42197
      _ = sc.Y ^ (3 * sc.n) := by rw [← pow_add]; ring_nf
      _ ≤ (2 : ℝ) ^ e := h_step_35208
  have hτ : sc.T * h⁻¹ ≤ sc.τ := hS.aux_sym_4392.fld_2550
  have hQ' : ∀ α : AuxStruct196 κ m, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * (((fun _ : AuxStruct196 κ m => 2 ^ e) α : ℕ) : ℝ) := by
    intro α
    push_cast
    calc 10 * sc.Y ^ sc.n * sc.T = (sc.T * h⁻¹) * (sc.Y ^ sc.n * (10 * h)) := by
          field_simp
      _ ≤ sc.τ * (2 : ℝ) ^ e := mul_le_mul hτ aux_sym_5406 (by positivity) sc.aux_sym_3445.le
  have aux_sym_5417 : ∀ α : AuxStruct196 κ m, Real.log (((fun _ : AuxStruct196 κ m => q) α : ℕ) : ℝ) +
      Real.log (((fun _ : AuxStruct196 κ m => 2 ^ e) α : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro α
    push_cast
    rw [Real.log_pow]
    have := Real.rpow_nonneg aux_sym_4786.le (1 / 1000 : ℝ)
    linarith
  have hnm : (Fintype.card (Fin κ × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    have : (κ : ℝ) * ((m : ℝ) + 1) ≤ Θ ^ (3 : ℕ) := by
      have h_step_18868 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
      have h1 : (κ : ℝ) * ((m : ℝ) + 1) ≤ Θ * (Θ + 1) :=
        mul_le_mul hκ (by linarith) (by positivity) (by linarith)
      have h2 : Θ * (Θ + 1) ≤ Θ ^ (3 : ℕ) := by
        rw [pow_succ, pow_two]
        nlinarith [hS.aux_sym_1209]
      linarith
    linarith
  have hE := aux_sym_86.of_log_nnreal_lem_12 (w := w) (Φ := Fin κ) (r := m) (Q := fun _ => q)
    (Q' := fun _ => 2 ^ e) hS.aux_sym_4140 v h_step_51869 0 (aux_sym_4323 v) hρ (g := fun α => a α.1) (fun α => J₀ α.1) hQ' aux_sym_5417 hnm
  refine aux_sym_10207.AuxNs200.MeasureNnrealNs5.aux_lem_6665 hE ?_
  have hϖ : (0 : ℝ) < (nnrealDef_219 h : ℝ) := by
    simp only [nnrealDef_219, Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ 2 / 5 * h)]
    positivity
  have h_step_9480 : (1 : ℝ) ≤ κ := by
    have : 1 ≤ κ := by
      rw [hS.fld_690]
      exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by have := hS.ε_pos; positivity)).ne'
    exact_mod_cast this
  rw [le_div_iff₀ hϖ]
  push_cast
  have hc1 : (nnrealDef_219 h : ℝ) * sc.G ^ 2 ≤ (⌈(nnrealDef_219 h : ℝ) * sc.G ^ 2⌉₊ : ℝ) := Nat.le_ceil _
  have hc0 : (0 : ℝ) ≤ (⌈(nnrealDef_219 h : ℝ) * sc.G ^ 2⌉₊ : ℝ) := Nat.cast_nonneg _
  nlinarith

end aux_sym_10207.Base.AuxNs1762
