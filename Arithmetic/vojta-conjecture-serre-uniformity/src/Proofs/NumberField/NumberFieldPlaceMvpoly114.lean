import Proofs.NumberField.NumberFieldPolyMatrix29
import Proofs.General.AuxLemmas1228
import Proofs.NumberField.NumberFieldPlacePolyLe23
import Proofs.NumberField.NumberFieldPolyFinrankLe26
import Proofs.NumberField.NumberFieldMvpolyPolyNeZero6
import Proofs.NumberField.NumberFieldMvpolyPolyLe52

namespace aux_sym_5167.AuxNs4750.AuxNs3829
open NumberField Polynomial aux_sym_4249 aux_sym_5167.D aux_sym_349 aux_sym_10058
open aux_sym_5167.D.AuxNs312 aux_sym_5167.D.AuxNs6858 aux_sym_5167.D.AuxNs3742

def auxDef_1480 (a N : ℕ) : ℕ := (auxDef_4771 a N 0 + 1) * (64 * (a + N + 2) ^ 8)

theorem aux_le_lem_8753 (a N : ℕ) :
    2 + N + (a + 1) * (N + 1) * (N * (a * (N - 1)) + 4) ≤ auxDef_1480 a N ∧
      auxDef_4771 a N 0 * (2 + N + (a + 1) * (N + 1) * (N * (a * (N - 1)) + 4)) +
        (N * (a * (N - 1)) + 3) ≤ auxDef_1480 a N := by
  set s := a + N + 2 with hs
  have aux_sym_4074 : 2 ≤ s := by omega
  have hD : N * (a * (N - 1)) ≤ s ^ 3 := by
    calc N * (a * (N - 1)) ≤ s * (s * s) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ = s ^ 3 := by ring
  have h_step_21241 : 8 ≤ s ^ 3 :=
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ s ^ 3 := Nat.pow_le_pow_left aux_sym_4074 3
  have hab : (a + 1) * (N + 1) ≤ s ^ 2 :=
    calc (a + 1) * (N + 1) ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
      _ = s ^ 2 := by ring
  have h_step_18467 : s ^ 3 ≤ s ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_step_47911 : s ^ 5 ≤ s ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_step_39230 : s ≤ s ^ 5 := Nat.le_self_pow (by norm_num) s
  have hQ : 2 + N + (a + 1) * (N + 1) * (N * (a * (N - 1)) + 4) ≤ 64 * s ^ 8 := by
    have h1 : (a + 1) * (N + 1) * (N * (a * (N - 1)) + 4) ≤ s ^ 2 * (2 * s ^ 3) :=
      Nat.mul_le_mul hab (by omega)
    have h2 : s ^ 2 * (2 * s ^ 3) = 2 * s ^ 5 := by ring
    omega
  have hc : auxDef_1480 a N = (auxDef_4771 a N 0 + 1) * (64 * s ^ 8) := rfl
  rw [hc]
  refine ⟨hQ.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)), ?_⟩
  calc auxDef_4771 a N 0 * (2 + N + (a + 1) * (N + 1) * (N * (a * (N - 1)) + 4)) +
        (N * (a * (N - 1)) + 3) ≤ auxDef_4771 a N 0 * (64 * s ^ 8) + 64 * s ^ 8 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hQ) (by omega)
    _ = (auxDef_4771 a N 0 + 1) * (64 * s ^ 8) := by ring

theorem aux_lem_26923 : numberFieldPlaceMvpolyDef_35 auxDef_1480 := by
  intro a N F _ _ G α β lam Λ hD hΛ s t hst
  classical
  set X := numberFieldDef_65 G α β lam + aux_sym_7889 F with h_step_47152
  set D := N * (a * (N - 1)) with h_step_7547
  have aux_sym_1538 : 1 ≤ Module.finrank ℚ F := Module.finrank_pos
  have h_step_8519 := aux_le_lem_3711 G α β lam
  have hfe := finrank_log_le_lem_21 (F := F)
  have h_step_9656 := aux_le_lem_6563 (F := F)
  have hX1 : 1 ≤ X := by linarith
  have h_step_54353 : 0 ≤ X := by linarith
  have h_step_40286 : 0 ≤ Real.log (Module.finrank ℚ F) := Real.log_natCast_nonneg _
  obtain ⟨hc1, aux_sym_514⟩ := aux_le_lem_8753 a N
  set cr := auxDef_4771 a N 0 with h_step_36781
  set Q := 2 + N + (a + 1) * (N + 1) * (D + 4) with h_step_49587
  have h_step_4347 : (Q : ℝ) ≤ auxDef_1480 a N := by exact_mod_cast hc1
  have h_step_46496 : (cr : ℝ) * Q + (D + 3) ≤ auxDef_1480 a N := by exact_mod_cast aux_sym_514
  have h_step_20444 : (0 : ℝ) ≤ cr := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have h_step_24673 : 0 ≤ Λ := by rw [hΛ]; positivity
  have h_step_11388 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h_step_33162 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  by_cases aux_sym_9449 : t = 0
  · left
    rw [aux_sym_9449, aux_eq_zero_lem_1564]
    exact h_step_24673
  have h_step_33472 := AuxNs312.aux_lem_19187 hD.form
  have h_step_36501 := aux_ne_zero_lem_304 hD
  obtain ⟨j, h_step_3397, h_step_12684, h_step_10780⟩ := aux_lem_3381 t⁻¹
    (MvPolynomial.aeval (![Polynomial.X, 1] : Fin 2 → F[X]) (aux_sym_81 G (derivative G))) (mvpoly_poly_ne_zero_lem_15 h_step_33472 h_step_36501)
  have h_step_10419 : j ≤ Module.finrank ℚ F + D := h_step_3397.trans (Nat.add_le_add_left (mvpoly_poly_le_lem_37 h_step_33472) _)
  have h_step_46658 : MvPolynomial.eval ![-(j : F), 1] (aux_sym_81 G (derivative G)) ≠ 0 := by
    rwa [mvpoly_poly_eq_lem_46] at h_step_12684
  have hℓ := log_le_lem_605 aux_sym_1538 h_step_10419
  set ℓ : ℝ := 1 + Real.log (Module.finrank ℚ F) + D with h_step_46911
  have h_step_6812 : 0 ≤ ℓ := by positivity
  have h_step_31913 : ℓ ≤ (1 + D) * X := by
    have : (D : ℝ) ≤ D * X := le_mul_of_one_le_right hD0 hX1
    linarith
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) :=
    Fintype.card_pos_iff.1 (by rw [Embeddings.card]; exact Module.finrank_pos)
  have hu0 : t⁻¹ + (j : F) ≠ 0 := by
    intro h0
    have h := h_step_10780 (InfinitePlace.mk φ)
    rw [h0, ← (InfinitePlace.mk φ).norm_embedding_eq, map_zero, norm_zero] at h
    norm_num at h
  have h_step_15035 : 1 + (j : F) * t ≠ 0 := by
    have e : 1 + (j : F) * t = t * (t⁻¹ + j) := by rw [mul_add, mul_inv_cancel₀ aux_sym_9449]; ring
    rw [e]
    exact mul_ne_zero aux_sym_9449 hu0
  have h_step_15506 : t / (1 + (j : F) * t) = (t⁻¹ + (j : F))⁻¹ := by
    rw [show t⁻¹ + (j : F) = (1 + (j : F) * t) / t by rw [eq_div_iff aux_sym_9449, add_mul, inv_mul_cancel₀ aux_sym_9449],
      inv_div]
  have hw' : ∀ w : InfinitePlace F, w (t / (1 + (j : F) * t)) ≤ 2 := by
    intro w
    have h := h_step_10780 w
    rw [h_step_15506, ← w.norm_embedding_eq, map_inv₀, norm_inv, w.norm_embedding_eq]
    calc (w (t⁻¹ + (j : F)))⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) h
      _ = 2 := by norm_num
  have h_step_43670 : aux_sym_4157.ht t ≤ aux_sym_4157.ht (t / (1 + (j : F) * t)) + Real.log 2 + Real.log (1 + j) := by
    rw [h_step_15506, (aux_sym_5167.F.aux_sym_9712 F (t⁻¹ + (j : F))).2.2.1]
    have h := log_le_lem_116 (t⁻¹ + (j : F)) j
    rwa [add_sub_cancel_right, (aux_sym_5167.F.aux_sym_9712 F t).2.2.1] at h
  obtain ⟨m, hm0, hml, h_step_17485, h_step_37682, h_step_12594, h_step_10423⟩ := coeff_ne_zero_lem_8 aux_lem_27738 G α β lam
  have hB0 : 0 ≤ numberFieldDef_65 G α β lam + 2 * aux_sym_7889 F := by linarith
  obtain ⟨aux_sym_5294, α₁, β₁, h_step_20242, h_step_21813, h_step_41516, h_step_10988, h_step_4260, h_step_46571, h_step_12611, h_step_27026, h_step_29010⟩ :=
    aux_sym_7973 hD hm0 hB0 h_step_6812 hml h_step_17485 h_step_37682 h_step_12594 h_step_10423 j hℓ
  obtain ⟨M, h_step_20107⟩ : ∃ M : ℝ, M = (a + 1) * (N + 1) * (1 + (numberFieldDef_65 G α β lam + 2 * aux_sym_7889 F) + ℓ) :=
    ⟨_, rfl⟩
  rw [← h_step_20107] at h_step_4260 h_step_46571 h_step_12611 h_step_27026 h_step_29010
  have aux_sym_8470 : M ≤ (a + 1) * (N + 1) * (D + 4) * X := by
    have h1 : 1 + (numberFieldDef_65 G α β lam + 2 * aux_sym_7889 F) + ℓ ≤ (D + 4) * X := by linarith
    have h2 : (0 : ℝ) ≤ (a + 1) * (N + 1) := by positivity
    calc M = (a + 1) * (N + 1) * (1 + (numberFieldDef_65 G α β lam + 2 * aux_sym_7889 F) + ℓ) := h_step_20107
      _ ≤ (a + 1) * (N + 1) * ((D + 4) * X) := mul_le_mul_of_nonneg_left h1 h2
      _ = (a + 1) * (N + 1) * (D + 4) * X := by ring
  have aux_sym_7333 : 0 ≤ M := by rw [h_step_20107]; positivity
  have h_step_12133 : ((a + 1) * (N + 1) * (D + 4) : ℝ) * X ≤ Λ := by
    rw [hΛ]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ h_step_4347) h_step_54353
    rw [h_step_49587]
    push_cast
    linarith
  have h_step_8671 : M ≤ Λ := aux_sym_8470.trans h_step_12133
  have aux_sym_1617 : (m : F) ≠ 0 := by exact_mod_cast hm0
  have h_step_49070 : aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294)) =
      mvpolyAlgHomAevalDef_29 (m : F) (j : F) (aux_sym_81 G (derivative G)) := by
    rw [h_step_21813]
    exact ring_hom_of_poly_lem hD.form.monic _ _
  have aux_sym_3145 : MvPolynomial.eval ![0, 1] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) ≠ 0 := by
    rw [h_step_49070, mvpoly_eval_lem_10, show (m : F) * (0 - (j : F) * 1) = (m : F) * -(j : F) by ring,
      eval_of_mvpoly_lem_5 h_step_33472]
    exact mul_ne_zero (pow_ne_zero _ aux_sym_1617) h_step_46658
  have aux_sym_6589 : ![(m : F) * (1 - (j : F) * (t / (1 + (j : F) * t))), (m : F) * (t / (1 + (j : F) * t))] =
      ![(m : F) / (1 + (j : F) * t) * 1, (m : F) / (1 + (j : F) * t) * t] := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
  have h_step_6279 : MvPolynomial.eval ![1, t / (1 + (j : F) * t)] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) =
      ((m : F) / (1 + (j : F) * t)) ^ (N * (a * (N - 1))) * MvPolynomial.eval ![1, t] (aux_sym_81 G (derivative G)) := by
    rw [h_step_49070, mvpoly_eval_lem_10, aux_sym_6589, eval_of_mvpoly_lem_5 h_step_33472]
  have aux_sym_2202 : (numberFieldMvpolyAlgHomDef_10 aux_sym_5294).eval₂ (MvPolynomial.eval ![1, t / (1 + (j : F) * t)])
      (((m : F) / (1 + (j : F) * t)) ^ a * s) = 0 := by
    rw [h_step_21813, mvpoly_ring_hom_lem_4 hD.form (m : F) (j : F) s t h_step_15035, hst, mul_zero]
  by_cases hz : MvPolynomial.eval ![1, t] (aux_sym_81 G (derivative G)) = 0
  · left
    have hz' : MvPolynomial.eval ![1, t / (1 + (j : F) * t)]
        (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) = 0 := by
      rw [h_step_6279, hz, mul_zero]
    have aux_sym_5102 := log_le_of_place_mvpoly_lem aux_lem_6182 rfl h_step_41516 (L := M + N) (by linarith)
      (fun i e => (h_step_4260 i e).trans (by linarith)) h_step_46571 aux_sym_3145 hz' hw'
    have h_step_48792 : (auxDef_4771 a N (Module.finrank ℚ F) : ℝ) = cr := rfl
    rw [h_step_48792] at aux_sym_5102
    have hL : 1 + M + N ≤ (Q : ℝ) * X := by
      rw [h_step_49587]
      push_cast
      have : (N : ℝ) ≤ N * X := le_mul_of_one_le_right aux_sym_6804 hX1
      linarith
    have h1 : (cr : ℝ) * (1 + (M + N)) ≤ cr * (Q * X) := by
      rw [← add_assoc]
      exact mul_le_mul_of_nonneg_left hL h_step_20444
    have h2 : ((cr : ℝ) * Q + (D + 3)) * X ≤ Λ := by
      rw [hΛ]
      exact mul_le_mul_of_nonneg_right h_step_46496 h_step_54353
    have h3 : 2 + ℓ ≤ (D + 3) * X := by linarith
    linarith
  · right
    refine ⟨aux_sym_5294, α₁, β₁, h_step_20242, ((m : F) / (1 + (j : F) * t)) ^ a * s, t / (1 + (j : F) * t),
      { nonneg := h_step_24673, form := h_step_41516, size := fun i e => (h_step_4260 i e).trans h_step_8671, lead := aux_sym_3145, data := h_step_10988,
        small := ⟨h_step_12611.trans h_step_8671, h_step_27026.trans h_step_8671, fun e => (h_step_29010 e).trans h_step_8671⟩ }, ?_, aux_sym_2202, ?_, hw'⟩
    · rw [h_step_6279]
      exact mul_ne_zero (pow_ne_zero _ (div_ne_zero aux_sym_1617 h_step_15035)) hz
    · have h_step_7227 : (0 : ℝ) ≤ cr * Q := by positivity
      have h1 : (D + 3 : ℝ) ≤ auxDef_1480 a      N := by linarith
      have h2 : (D + 3 : ℝ) * X ≤ Λ := by
        rw [hΛ]
        exact mul_le_mul_of_nonneg_right h1  h_step_54353
      have h3 : Real.log 2 + Real.log (1 +   j) ≤ (D + 3) * X := by linarith
      linarith

end aux_sym_5167.AuxNs4750.AuxNs3829
