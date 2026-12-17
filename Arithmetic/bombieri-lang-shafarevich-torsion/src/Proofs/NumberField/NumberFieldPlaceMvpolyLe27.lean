import Proofs.NumberField.NumberFieldLogEq
import Proofs.NumberField.NumberFieldPlaceMvpoly26
import Proofs.NumberField.NumberFieldMvpolyFinsetLe2

noncomputable section
namespace aux_sym_5167.AuxNs395
open NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681
open aux_sym_5167.V.aux_sym_7037 (aux_sym_6190)
open aux_sym_4157 (aux_sym_8097)

private theorem aux_le_lem_6371 (h x : ℕ) : x ≤ aux_sym_8097 h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans (Nat.lt_two_pow_self).le

private theorem place_finrank_le_of_number_field_lem_14 (E : ℕ → ℕ) (hQ : AuxNs5905 E) {g n B : ℕ} (hn : n ≤ g) (h_step_47354 : g + 2 ≤ B)
    (h_step_21099 : E ((g + 2) ^ 2) ≤ B) (F : Type) [Field F] [NumberField F] (hT₀ : 0 ≤ auxDef_26 (E ((g + 2) ^ 2)) F)
    (hB : 2 * Real.log (n + 1) + 2 * auxDef_26 (E ((g + 2) ^ 2)) F ≤ auxDef_26 B F) (x : Fin n → F) :
    aux_sym_6190 B x ∨ logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ (1 + 1 / (g + 1) : ℝ) *
      (∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), AuxNs6103.aux_sym_4393 w) +
      finrank ℚ F * auxDef_26 B F := by
  by_cases hz : ∃ k, AuxNs3655.aux_sym_10853 x k = 0
  · left
    obtain ⟨k, hk⟩ := hz
    cases k with
    | none =>
      refine ⟨1 + ∑ i, X i, AuxNs3655.mvpoly_sum_ne_zero_lem id, AuxNs3655.mvpoly_sum_lem (by omega) id, ?_⟩
      simpa [AuxNs3655.aux_sym_10853] using hk
    | some i =>
      exact ⟨X i, X_ne_zero i, AuxNs3655.mvpoly_lem_226 (by omega) i, by simpa [AuxNs3655.aux_sym_10853] using hk⟩
  push Not at hz
  have hQ' := hQ ((g + 2) ^ 2) (Fin n) Empty (Option (Fin n)) (fun e => e.elim)
    (fun k => k.elim (1 + ∑ i, X (Sum.inl i)) fun i => X (Sum.inl i)) (fun _ => 1)
    (by simp; nlinarith) (fun e => e.elim)
    (fun k => by
      cases k with
      | none => exact ⟨AuxNs3655.mvpoly_sum_lem (by nlinarith) _, AuxNs3655.aux_sym_413 _⟩
      | some i => exact ⟨AuxNs3655.mvpoly_lem_226 (by nlinarith) _, AuxNs3655.aux_sym_413 _⟩)
    F (Sum.elim x fun e => e.elim) (fun s => Sum.elim (fun t => if s = t then 1 else 0) fun e => e.elim)
    (AuxNs3655.aux_sym_10853 x) AuxNs3655.auxDef_11055
    ⟨fun e => e.elim, by rw [Matrix.det_isEmpty]; exact one_ne_zero, fun s t => rfl, fun s e => e.elim⟩
    (fun k => by cases k <;> simp [AuxNs3655.aux_sym_10853])
    (fun s k => by
      cases k with
      | none => simp [AuxNs3655.auxDef_11055, Fintype.sum_sum_type, pderiv_X, Pi.single_apply, Finset.filter_eq']
      | some i => simp [AuxNs3655.auxDef_11055, pderiv_X, Pi.single_apply])
  rcases hQ' with hE | aux_sym_3246
  · left
    obtain ⟨H, h_step_8519, h_step_53716, h_step_39941⟩ := hE
    exact ⟨H, h_step_8519, AuxNs3655.aux_sym_6714 h_step_53716 (by omega), h_step_39941⟩
  right
  obtain ⟨a, b, ha, hb, aux_sym_8976⟩ := AuxNs3655.aux_ne_zero_lem_260 x hz
  have aux_sym_10764 := aux_sym_3246 a b ha hb
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at aux_sym_10764
  set Y := logHeight (Fin.cons 1 x : Fin (n + 1) → F)
  set N := ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), AuxNs6103.aux_sym_4393 w
  set d := finrank ℚ F
  set T₀ := auxDef_26 (E ((g + 2) ^ 2)) F
  set T := auxDef_26 B F
  have hY : 0 ≤ Y := logHeight_nonneg _
  have hN : 0 ≤ N := finsum_nonneg fun w => finsum_nonneg fun _ => AuxNs3655.aux_le_lem_7951 w
  have hS1 : ∑ i, logHeight₁ (x i) ≤ n * Y := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => AuxNs3655.le_of_number_field_lem_85 x i
  have hc := AuxNs3655.le_of_number_field_lem_73 x
  set α : ℝ := 1 / ((((g + 2) ^ 2 : ℕ) : ℝ) + 1) with h_step_15877
  have hα0 : 0 ≤ α := one_div_nonneg.2 (by positivity)
  have h_step_26521 : α * n ≤ 1 / (g + 2) := by
    have hng : (n : ℝ) * (g + 2) ≤ (((g + 2) ^ 2 : ℕ) : ℝ) + 1 := by
      have : n * (g + 2) ≤ (g + 2) ^ 2 + 1 := by nlinarith
      exact_mod_cast this
    rw [h_step_15877, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h_step_3023 : α * ∑ i, logHeight₁ (x i) ≤ 1 / (g + 2) * Y :=
    (mul_le_mul_of_nonneg_left hS1 hα0).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h_step_26521 hY)
  have h_step_46413 : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  set K : ℝ := d * Real.log (n + 1) + d * T₀ with h_step_23840
  have hK0 : 0 ≤ K := by positivity
  have h_step_37091 : Y - 1 / (g + 2) * Y ≤ N + K := by
    have := hc
    linarith
  have h_step_33477 : Y ≤ (1 + 1 / (g + 1 : ℝ)) * (N + K) := by
    have aux_sym_8526 : Y = (1 + 1 / (g + 1 : ℝ)) * (Y - 1 / (g + 2) * Y) := by
      field_simp
      ring
    rw [aux_sym_8526]
    exact mul_le_mul_of_nonneg_left h_step_37091 (by positivity)
  have h2 : (1 + 1 / (g + 1 : ℝ)) * K ≤ d * T := by
    have hg1 : 1 / (g + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    calc (1 + 1 / (g + 1 : ℝ)) * K ≤ 2 * K := mul_le_mul_of_nonneg_right (by linarith) hK0
      _ = d * (2 * Real.log (n + 1) + 2 * T₀) := by rw [h_step_23840]; ring
      _ ≤ d * T := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg d)
  nlinarith

theorem aux_sym_7226 : AuxNs550 := by
  intro hS h_step_54020 hF g n hn F _ _ x
  beta_reduce
  have h_step_5414 := AuxNs3655.aux_le_lem_2679 g
  have h_step_47354 : g + 2 ≤ aux_sym_8097 3 (10 ^ 26 * (g + 1) ^ 30) := by
    refine le_trans ?_ (aux_le_lem_6371 3 _)
    calc g + 2 ≤ 1 * (g + 1) ^ 30 + 1 * (g + 1) ^ 30 := by
          have := Nat.le_self_pow (by norm_num : 30 ≠ 0) (g + 1); omega
      _ ≤ 10 ^ 26 * (g + 1) ^ 30 := by rw [← add_mul]; exact Nat.mul_le_mul_right _ (by norm_num)
  have hT₀ : 0 ≤ auxDef_26 (aux_sym_8097 3 (10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5) + 1) F := by
    obtain ⟨-, h⟩ := hS F
    obtain ⟨h1, h2, -⟩ := h (aux_sym_8097 3 (10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5) + 1)
    rw [h2]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  exact place_finrank_le_of_number_field_lem_14 (fun g => aux_sym_8097 3 (10 ^ 15 * ((g + 1) ^ 3 + 1) ^ 5) + 1) (h_step_54020 hS _ hF) hn h_step_47354
    (by omega) F hT₀ (AuxNs3655.log_le_of_number_field_lem_3 hS hn F) x

end aux_sym_5167.AuxNs395
