module
public import Proofs.Measure.MeasureGaloisNumberField322
public import Proofs.Galois.GaloisNumberFieldDist18

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305.AuxNs3303
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {aux_sym_3147 : κ → ℕ} [∀ α, NeZero (aux_sym_3147 α)] {aux_sym_9753 : ℕ} [NeZero aux_sym_9753]

theorem aux_lem_14989 (D : aux_sym_7425 w c c₁ k κ aux_sym_3147 aux_sym_9753) (hc₁ : 100 ≤ c₁) (hk : 20 * c₁ + 2 ≤ k)
    {X : κ × Fin D.N → aux_sym_1797 → aux_sym_8728 w.D aux_sym_9753} (hX : AuxNs2909 fun o i => X i o) :
    ∃ B₁ B₂ : ℝ, 0 ≤ B₁ ∧ B₁ ≤ (D.N * D.aux_sym_5316.T) ^ (c₁ + 2) ∧ 0 ≤ B₂ ∧ B₂ ≤ (D.N * D.aux_sym_5316.T) ^ (c₁ + 2) ∧
      w.aux_sym_49 (aux_sym_9505 w.W fun o i => auxDef_9061 (aux_sym_3147 i.1) (D.v' i.1) (X i o)) (D.aux_sym_5316.T ^ (c₁ + 110)) B₁
        (D.aux_sym_5316.T ^ 20)⁻¹ ∧
      w.aux_sym_49 (aux_sym_9505 w.W fun o i => zmodDef_25 w.m0 (D.M i.1) D.v₁ (aux_sym_3147 i.1) (X i o)) (D.aux_sym_5316.T ^ (c₁ + 110)) B₁
        (D.aux_sym_5316.T ^ 20)⁻¹ ∧
      w.aux_sym_49 ((⌈D.aux_sym_5316.T ^ 10⌉₊ : ℝ).toNNReal • D.aux_sym_3981 X) (D.aux_sym_5316.T ^ (c₁ + 110)) B₂ (D.aux_sym_5316.T ^ 20)⁻¹ := by
  set T := D.sc.T with h_step_53689
  set S := D.aux_sym_5316.T with h_step_38171
  have aux_sym_10464 : (2 : ℝ) ≤ T := le_trans (by exact_mod_cast D.q₀.2.two_le) D.fld_2985
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have hST : S = T ^ k := D.fld_2165.2.2.2.2.1
  have aux_sym_969 : 2 ≤ k := by omega
  have hTS : T ^ 2 ≤ S := hST ▸ pow_le_pow_right₀ aux_sym_9572 aux_sym_969
  have h_step_47786 : T ≤ S := le_trans (le_self_pow₀ aux_sym_9572 (by norm_num)) hTS
  have h_step_10886 : (64 : ℝ) ≤ S := by
    rw [hST]
    calc (64 : ℝ) = 2 ^ 6 := by norm_num
      _ ≤ T ^ 6 := pow_le_pow_left₀ (by norm_num) aux_sym_10464 6
      _ ≤ T ^ k := pow_le_pow_right₀ aux_sym_9572 (by omega)
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hN1 : (1 : ℝ) ≤ D.N := by exact_mod_cast D.aux_sym_2120
  have h_step_44574 : (D.N : ℝ) ≤ S := by
    have h1 : D.sc'.T ^ c₁ = T ^ (20 * c₁) := by rw [D.inner'.2.2.2.2.1, ← pow_mul]
    have h2 : T ^ (20 * c₁) + 1 ≤ T ^ (20 * c₁ + 1) := by
      have h3 : (1 : ℝ) ≤ T ^ (20 * c₁) := one_le_pow₀ aux_sym_9572
      rw [pow_succ]; nlinarith
    calc (D.N : ℝ) ≤ D.sc'.T ^ c₁ + 1 := D.aux_sym_9794
      _ = T ^ (20 * c₁) + 1 := by rw [h1]
      _ ≤ T ^ (20 * c₁ + 1) := h2
      _ ≤ S := hST ▸ pow_le_pow_right₀ aux_sym_9572 (by omega)
  have aux_sym_10160 : w.aux_sym_9065 ≤ S := by
    have h_step_45000 : w.aux_sym_9065 ^ 10 ≤ T := D.aux_sym_7415.2.2.2
    by_cases h : 1 ≤ w.aux_sym_9065
    · exact le_trans (le_trans (le_self_pow₀ h (by norm_num)) h_step_45000) h_step_47786
    · push_neg at h; linarith
  have h_step_18726 : 0 ≤ D.z := by
    have hq : (1 : ℝ) ≤ aux_sym_9753 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne aux_sym_9753)
    have := Real.log_nonneg hq
    exact le_trans (mul_nonneg (Nat.cast_nonneg _) this) D.log_card_fld_2
  have h_step_37984 : H (fun o i => X i o) ≤ S ^ 2 := by
    rw [hX.H]
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card, Nat.cast_pow, Real.log_pow,
      Nat.cast_mul]
    have hκ : (Fintype.card κ : ℝ) ≤ T := D.card_le
    calc ((Fintype.card κ : ℝ) * D.N) * ((Fintype.card w.D : ℝ) * Real.log aux_sym_9753)
        ≤ ((Fintype.card κ : ℝ) * D.N) * D.z := mul_le_mul_of_nonneg_left D.log_card_fld_2 (by positivity)
      _ ≤ (T * S) * T := by
          apply mul_le_mul (mul_le_mul hκ h_step_44574 (by positivity) (by linarith)) D.aux_sym_7790 h_step_18726 (by positivity)
      _ = T ^ 2 * S := by ring
      _ ≤ S * S := mul_le_mul_of_nonneg_right hTS hS0.le
      _ = S ^ 2 := by ring
  have h_step_24291 : Loc (fun o i => X i o) := hX.1
  have h_step_26614 : auxDef_10189 (fun o (i : κ × Fin D.N) => auxDef_9061 (aux_sym_3147 i.1) (D.v' i.1) (X i o)) (fun o i => X i o) := by
    intro o o' h; funext i
    have hi : X i o = X i o' := congrFun h i
    simp only [hi]
  have h_step_53188 : auxDef_10189 (fun o (i : κ × Fin D.N) => zmodDef_25 w.m0 (D.M i.1) D.v₁ (aux_sym_3147 i.1) (X i o))
      (fun o i => X i o) := by
    intro o o' h; funext i
    have hi : X i o = X i o' := congrFun h i
    simp only [hi]
  have aux_sym_3294 : auxDef_10189 (fun o i => D.auxDef_7190 X i o) (fun o i => X i o) := by
    intro o o' h; funext i
    have hi : X i o = X i o' := congrFun h i
    simp only [aux_sym_7425.auxDef_7190, aux_sym_7425.auxDef_673, aux_sym_7425.auxDef_2719, AuxNs1686.algHomDef_175, hi]
  set e : ℝ := (S ^ 20)⁻¹ with h_step_49467
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
  have hrange : 10 * S ^ 2 / e ≤ S ^ (c₁ + 110) := by
    rw [h_step_49467, div_inv_eq_mul]
    calc 10 * S ^ 2 * S ^ 20 ≤ S * S ^ 2 * S ^ 20 := by gcongr; linarith
      _ = S ^ 23 := by ring
      _ ≤ S ^ (c₁ + 110) := pow_le_pow_right₀ hS1 (by omega)
  have h_step_13691 : w.aux_sym_9065 * (S + 1) ≤ S ^ 3 := by
    calc w.aux_sym_9065 * (S + 1) ≤ S * (S + 1) := mul_le_mul_of_nonneg_right aux_sym_10160 (by linarith)
      _ ≤ S ^ 3 := by nlinarith
  have h_step_9003 : 1 ≤ (D.N : ℝ) * S := one_le_mul_of_one_le_of_one_le hN1 hS1
  have aux_sym_5406 : ∀ m : ℕ, m ≤ c₁ + 2 → S ^ m ≤ (D.N * S) ^ (c₁ + 2) := fun m hm =>
    le_trans (pow_le_pow_right₀ hS1 hm) (pow_le_pow_left₀ hS0.le (le_mul_of_one_le_left hS0.le hN1) _)
  set ρ : ℕ := ⌈S ^ 10⌉₊ with h_step_16157
  have h_step_36804 : (1 : ℝ) ≤ ρ := by
    have : 0 < ρ := Nat.ceil_pos.mpr (by positivity)
    exact_mod_cast this
  have h_step_18911 : (ρ : ℝ) ≤ 2 * S ^ 10 := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ S ^ 10)).le
    have h2 : (1 : ℝ) ≤ S ^ 10 := one_le_pow₀ hS1
    linarith
  have h_step_22640 : (0 : ℝ) < ρ := by linarith
  have hr : (((ρ : ℝ).toNNReal : ℝ≥0) : ℝ) = ρ := Real.coe_toNNReal _ (Nat.cast_nonneg _)
  refine ⟨S ^ 3, ρ * S ^ 3, by positivity, aux_sym_5406 3 (by omega), by positivity, ?_, ?_, ?_, ?_⟩
  · calc (ρ : ℝ) * S ^ 3 ≤ 2 * S ^ 10 * S ^ 3 := by gcongr
      _ ≤ S * S ^ 10 * S ^ 3 := by gcongr; linarith
      _ = S ^ 14 := by ring
      _ ≤ _ := aux_sym_5406 14 (by omega)
  · have hA := aux_lem_15272 w (Loc.aux_decl_1006 h_step_24291 h_step_26614) hS1 he0 he1 ((aux_le_lem_9674 h_step_24291 h_step_26614).trans h_step_37984)
    exact AuxNs1686.aux_sym_49.mono w hA hrange h_step_13691 le_rfl
  · have hA := aux_lem_15272 w (Loc.aux_decl_1006 h_step_24291 h_step_53188) hS1 he0 he1 ((aux_le_lem_9674 h_step_24291 h_step_53188).trans h_step_37984)
    exact AuxNs1686.aux_sym_49.mono w hA hrange h_step_13691 le_rfl
  · have h_step_13700 : 0 < e / ρ := div_pos he0 h_step_22640
    have h_step_39026 : e / ρ ≤ 1 := (div_le_one h_step_22640).mpr (he1.trans h_step_36804)
    have hA := AuxNs1686.aux_sym_49.smul w
      (aux_lem_15272 w (Loc.aux_decl_1006 h_step_24291 aux_sym_3294) hS1 h_step_13700 h_step_39026 ((aux_le_lem_9674 h_step_24291 aux_sym_3294).trans h_step_37984)) ((ρ : ℝ).toNNReal)
    rw [hr] at hA
    refine AuxNs1686.aux_sym_49.mono w hA ?_ ?_ ?_
    · have e1 : (ρ : ℝ) * (10 * S ^ 2 / (e / ρ)) = 10 * (ρ : ℝ) ^ 2 * S ^ 2 * S ^ 20 := by
        rw [h_step_49467]; field_simp
      rw [e1]
      calc 10 * (ρ : ℝ) ^ 2 * S ^ 2 * S ^ 20 ≤ 10 * (2 * S ^ 10) ^ 2 * S ^ 2 * S ^ 20 := by gcongr
        _ = 40 * S ^ 42 := by ring
        _ ≤ S * S ^ 42 := by gcongr; linarith
        _ = S ^ 43 := by ring
        _ ≤ S ^ (c₁ + 110) := pow_le_pow_right₀ hS1 (by omega)
    · exact mul_le_mul_of_nonneg_left h_step_13691 h_step_22640.le
    · exact le_of_eq (by field_simp)

end aux_sym_9833.Field.AuxNs305.AuxNs3303
