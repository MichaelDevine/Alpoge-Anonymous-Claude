import Proofs.NumberField.NumberFieldPlaceValuation2
import Proofs.NumberField.NumberFieldMvpolyFinrank59

set_option autoImplicit false

noncomputable section
namespace AuxNs604.aux_sym_956
open Finset Real NumberField Height Module MvPolynomial

def numberFieldPlaceMvpolyDef_30 (m : ℕ) : Prop :=
  ∃ (H : MvPolynomial (Fin m) ℤ) (B : ℕ), H ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (z : Fin (m + 3) → F),
    z 0 = 0 → z 1 = 0 → z 2 = 1 → aeval (fun k => z (aux_decl_202 k)) H ≠ 0 →
    ∀ (a : InfinitePlace F → Fin m → Fin (m + 3)) (b : FinitePlace F → Fin m → Fin (m + 3)),
      (∀ v k, a v k < aux_decl_202 k ∧ z (aux_decl_202 k) - z (a v k) ≠ 0) → (∀ w k, b w k < aux_decl_202 k ∧ z (aux_decl_202 k) - z (b w k) ≠ 0) →
      placeIdealLogDef_4 z a b ≤ 1 / (2 * m + 1) * ∑ k, logHeight₁ (z (aux_decl_202 k)) +
        finrank ℚ F * (B * ((1 + log (finrank ℚ F)) ^ B + log |(discr F : ℝ)| / finrank ℚ F))

variable {m : ℕ}

def den (m : ℕ) : MvPolynomial (Fin (m + 3)) ℤ := ∏ k : Fin m, (X (aux_decl_202 k) - X 0) * (X 2 - X 1)

theorem aeval_prod_eq_lem {K : Type} [Field K] (y : Fin (m + 3) → K) :
    aeval y (den m) = ∏ k : Fin m, (y (aux_decl_202 k) - y 0) * (y 2 - y 1) := by
  simp [den]

theorem aux_lem_4706 (H : MvPolynomial (Fin m) ℤ) : ∃ (Θ : MvPolynomial (Fin (m + 3)) ℤ) (N : ℕ),
    ∀ (K : Type) [Field K] (y : Fin (m + 3) → K), aeval y (den m) ≠ 0 →
      aeval y Θ = aeval y (den m) ^ N * aeval (fun k => aux_sym_243 y (aux_decl_202 k)) H := by
  classical
  induction H using MvPolynomial.induction_on with
  | C a => exact ⟨C a, 0, fun K _ y _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨h_step_39495, N₁, h₁⟩ := hp
    obtain ⟨h_step_52831, N₂, h₂⟩ := hq
    refine ⟨h_step_39495 * den m ^ N₂ + h_step_52831 * den m ^ N₁, N₁ + N₂, fun K _ y hy => ?_⟩
    simp only [map_add, map_mul, map_pow, h₁ K y hy, h₂ K y hy]
    ring
  | mul_X p k hp =>
    obtain ⟨Θ, N, h⟩ := hp
    refine ⟨Θ * ((X (aux_decl_202 k) - X 1) * (X 2 - X 0) * ∏ l ∈ univ.erase k, (X (aux_decl_202 l) - X 0) * (X 2 - X 1)), N + 1,
      fun K _ y hy => ?_⟩
    have hd := aeval_prod_eq_lem y
    rw [← mul_prod_erase _ _ (mem_univ k)] at hd
    have hk : (y (aux_decl_202 k) - y 0) * (y 2 - y 1) ≠ 0 := left_ne_zero_of_mul (hd ▸ hy)
    have hc : aeval y (den m) * aux_sym_243 y (aux_decl_202 k) = (y (aux_decl_202 k) - y 1) * (y 2 - y 0) *
        ∏ l ∈ univ.erase k, (y (aux_decl_202 l) - y 0) * (y 2 - y 1) := by
      rw [hd, aux_sym_243, mul_right_comm, mul_div_cancel₀ _ hk]
    simp only [map_mul, map_sub, map_prod, aeval_X, h K y hy, ← hc]
    ring

theorem aux_lem_24918 {H : MvPolynomial (Fin m) ℤ} (hH : H ≠ 0) : ∃ Θ : MvPolynomial (Fin (m + 3)) ℤ, Θ ≠ 0 ∧
    ∀ (K : Type) [Field K] (y : Fin (m + 3) → K), Function.Injective y → aeval y Θ ≠ 0 →
      aeval (fun k => aux_sym_243 y (aux_decl_202 k)) H ≠ 0 := by
  obtain ⟨Θ, N, h⟩ := aux_lem_4706 H
  refine ⟨Θ, fun h0 => ?_, fun K _ y hy hΘ => ?_⟩
  · obtain ⟨K, _, ι, hinj⟩ : ∃ (K : Type) (_ : Field K) (ι : MvPolynomial (Fin m) ℤ →+* K), Function.Injective ι :=
      ⟨FractionRing (MvPolynomial (Fin m) ℤ), inferInstance, algebraMap _ _, IsFractionRing.injective _ _⟩
    have hι : ∀ p, p ≠ 0 → ι p ≠ 0 := fun p hp h => hp (hinj (h.trans (map_zero _).symm))
    have aux_sym_398 : ∀ p, aeval (fun k => ι (X k)) p = ι p := fun p => by
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp => simp [hp]
    have h1 : ∀ k, ι (X k) + 1 ≠ 0 := fun k => by
      rw [← map_one ι, ← map_add]
      exact hι _ fun h => by simpa using congrArg constantCoeff h
    have h2 : (2 : K) ≠ 0 := by
      rw [← map_ofNat ι 2]
      exact hι _ two_ne_zero
    let y : Fin (m + 3) → K := Fin.cons 0 (Fin.cons 2 (Fin.cons 1 fun k => 2 / (ι (X k) + 1)))
    have aux_sym_3129 : y 0 = 0 := rfl
    have aux_sym_2778 : y 1 = 2 := rfl
    have y2 : y 2 = 1 := rfl
    have h_step_28263 : ∀ k, y (aux_decl_202 k) = 2 / (ι (X k) + 1) := fun k => rfl
    have h12 : (1 : K) - 2 = -1 := by ring
    have hden : aeval y (den m) ≠ 0 := by
      rw [aeval_prod_eq_lem]
      refine prod_ne_zero_iff.2 fun k _ => ?_
      rw [aux_sym_3129, aux_sym_2778, y2, h_step_28263, sub_zero, h12]
      exact mul_ne_zero (div_ne_zero h2 (h1 k)) (neg_ne_zero.2 one_ne_zero)
    have hc : (fun k => aux_sym_243 y (aux_decl_202 k)) = fun k => ι (X k) := funext fun k => by
      have := h1 k
      rw [aux_sym_243, aux_sym_3129, aux_sym_2778, y2, h_step_28263, sub_zero, sub_zero, h12]
      field_simp
      ring
    have := h K y hden
    rw [h0, map_zero, hc, aux_sym_398] at this
    exact mul_ne_zero (pow_ne_zero _ hden) (hι H hH) this.symm
  · rw [h K y] at hΘ
    · exact right_ne_zero_of_mul hΘ
    · rw [aeval_prod_eq_lem]
      exact prod_ne_zero_iff.2 fun k _ =>
        mul_ne_zero (aux_ne_zero_lem_1177 hy (Fin.succ_ne_zero k.succ.succ)) (aux_ne_zero_lem_1177 hy aux_ne_lem_245)

theorem aux_le_lem_2929 {d B : ℕ} {C ℓ : ℝ} (hd : 0 < d) (hC : 0 ≤ C) (hℓ : 0 ≤ ℓ) :
    B * ((1 + log d) ^ B + ℓ) + C ≤ (B + C) * 2 ^ B * log (2 * d) ^ B * (1 + ℓ) := by
  have h0 := log_natCast_nonneg d
  have h1 : 1 + log d ≤ 2 * log (2 * d) := by
    rw [log_mul two_ne_zero (by positivity)]
    linarith [log_two_gt_d9]
  have h2 := pow_le_pow_left₀ (by linarith) h1 B
  have h3 : 1 ≤ (1 + log d) ^ B := one_le_pow₀ (by linarith)
  rw [mul_assoc (B + C), ← mul_pow]
  generalize (1 + log d) ^ B = u at h2 h3
  generalize (2 * log (2 * d)) ^ B = u' at h2
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have h4 : u + ℓ ≤ u' * (1 + ℓ) := by nlinarith
  have h5 := mul_le_mul_of_nonneg_left h4 hB
  have aux_sym_10106 := mul_le_mul_of_nonneg_left (show 1 ≤ u' * (1 + ℓ) by linarith) hC
  linarith

theorem aux_lem_29997 (hT : ∀ m, numberFieldPlaceMvpolyDef_30 m) {r : ℕ} (hr : 13 ≤ r) : auxDef_7069 r := by
  obtain ⟨m, hm⟩ : ∃ m, r + r = m + 3 := ⟨r + r - 3, by omega⟩
  let τ₁ : Fin r ⊕ Fin r ≃ Fin (m + 3) := finSumFinEquiv.trans (finCongr hm)
  obtain ⟨H, B, hH, hT⟩ := hT m
  obtain ⟨Θ, h_step_23845, hΘ⟩ := aux_lem_24918 hH
  refine ⟨rename τ₁.symm Θ, 2 * ((B + 32 * r ^ 4) * 2 ^ B), B,
    fun h => h_step_23845 (rename_injective _ τ₁.symm.injective (h.trans (map_zero _).symm)), fun K _ _ y hy h_step_9333 => ?_⟩
  rw [aeval_rename] at h_step_9333
  have hy' := hy.comp τ₁.symm.injective
  let e : Equiv.Perm (Fin r ⊕ Fin r) ≃ (Fin r ⊕ Fin r ≃ Fin (m + 3)) := Equiv.equivCongr (Equiv.refl _) τ₁
  have hM : prodDef_23 y = prodDef_76 (y ∘ τ₁.symm) ∘ e := funext fun σ => by simp [prodDef_23, prodDef_76, e]
  have h_step_47210 : finsetProdDef_11 y = prodDef_6 (y ∘ τ₁.symm) ∘ e := funext fun σ => by simp [finsetProdDef_11, prodDef_6, e]
  rw [hM, h_step_47210, logHeight_comp_equiv, logHeight_comp_equiv]
  obtain ⟨a, b, ha, hb, h1⟩ := place_finrank_ne_zero_lem_2 hy' (by omega) τ₁
  have h2 := hT K _ aux_eq_zero_lem_1672 aux_eq_zero_lem_54 (aux_eq_lem_14288 hy') (hΘ K _ hy' h_step_9333) a b ha hb
  have h3 := sum_le_card_nsmul univ _ _ fun k _ => aux_le_lem_287 hy' (by omega) τ₁ k
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  have aux_sym_7333 := logHeight_nonneg (prodDef_76 (r := r) (y ∘ τ₁.symm))
  have h_step_8519 := logHeight_nonneg (prodDef_6 (r := r) (y ∘ τ₁.symm))
  have hℓ : 0 ≤ log |(discr K : ℝ)| / finrank ℚ K :=
    div_nonneg (log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))) (Nat.cast_nonneg _)
  have h4 := aux_le_lem_2929 (B := B) (C := 32 * r ^ 4) (Module.finrank_pos (R := ℚ) (M := K)) (by positivity) hℓ
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hr' : (13 : ℝ) ≤ r := by exact_mod_cast hr
  have h5 : 1 / (2 * (m : ℝ) + 1) * ∑ k, logHeight₁ (aux_sym_243 (y ∘ τ₁.symm) (aux_decl_202 k)) ≤
      logHeight (prodDef_76 (r := r) (y ∘ τ₁.symm)) / 2 := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  rw [mul_assoc 2, mul_assoc 2]
  generalize ((B : ℝ) + 32 * r ^ 4) * 2 ^ B * log (2 * finrank ℚ K) ^ B * (1 + log |(discr K : ℝ)| / finrank ℚ K) = E at h4 ⊢
  generalize (B : ℝ) * ((1 + log (finrank ℚ K)) ^ B + log |(discr K : ℝ)| / finrank ℚ K) = E₀ at h2 h4
  generalize logHeight (prodDef_76 (r := r) (y ∘ τ₁.symm)) = M at h1 h5 aux_sym_7333 ⊢
  generalize logHeight (prodDef_6 (r := r) (y ∘ τ₁.symm)) = Y at h1 h_step_8519 ⊢
  generalize (finrank ℚ K : ℝ) = d at h1 h2 hd ⊢
  have hC : (0 : ℝ) ≤ d * (32 * r ^ 4) := by positivity
  have aux_sym_10106 : placeIdealLogDef_4 (aux_sym_243 (y ∘ τ₁.symm)) a b ≤ M / 2 + d * E₀ := by linarith
  have h7 := mul_le_mul_of_nonneg_left aux_sym_10106 (show (0 : ℝ) ≤ r - 1 by linarith)
  have h_step_21241 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hd.le) (show (0 : ℝ) ≤ r - 1 by linarith)
  have h_step_256 : 6 * Y ≤ (r - 1) * (13 / (2 * r) * Y) := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ h_step_8519
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith
  have h_step_42554 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ r - 1 by linarith) hC
  have h_step_11541 : M ≤ 13 / (2 * r) * Y + 2 * E * d :=
    le_of_mul_le_mul_left (a := (r : ℝ) - 1) (by linarith) (by linarith)
  rw [div_le_iff₀ hd, add_mul, mul_assoc, div_mul_cancel₀ _ hd.ne']
  exact h_step_11541

end AuxNs604.aux_sym_956
