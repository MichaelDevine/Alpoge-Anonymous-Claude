module
public import Proofs.NumberField.NumberFieldPlaceFinrank42
public import Proofs.NumberField.NumberFieldPlaceFinrank47

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

theorem aux_lem_22842 {A : ℕ → ℕ → ℕ → ℕ} (hN : auxDef_7604 A) (hU : numberFieldPlaceFinrankDef_12)
    (h1 : numberFieldDef_211) (hB : numberFieldDef_204) (h_step_20790 : numberFieldPlaceLogDef_7) : auxDef_8405 (auxDef_7442 A) := by
  intro n d K _ _ hd T a x hx hsum h_step_48919
  obtain ⟨h_step_37854, hAD⟩ := hB.1 K n a
  obtain ⟨_, _, aux_sym_6804, _⟩ := h_step_20790 K n 0 (fun _ => 0) T
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [logDef_125] at hAD; linarith
  have aux_sym_1538 : (1 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hcast : (auxDef_7442 A n d : ℝ) =
      (A n d 0 : ℝ) + ((n.choose 2 : ℝ) + 1) * (2 * n + 1) + n + 1 := by
    simp only [auxDef_7442]; push_cast; ring
  rw [hcast]
  have h_step_39618 : (0 : ℝ) ≤ A n d 0 := Nat.cast_nonneg _
  have aux_sym_989 : (0 : ℝ) ≤ n.choose 2 := Nat.cast_nonneg _
  have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  match n, a, x, hx, hsum, h_step_48919, h_step_37854, hAD, hcast, h_step_39618, aux_sym_989, aux_sym_1930 with
  | 0, a, x, _, hsum, _, _, _, _, _, _, _ => simp at hsum
  | 1, a, x, _, hsum, _, h_step_37854, _, _, h_step_39618, aux_sym_989, aux_sym_1930 =>
    have aux_sym_3753 := h1 K a x (by simpa using hsum)
    have hpos : 0 ≤ aux_sym_9179 a + Real.log |(discr K : ℝ)| + Real.log (placeIdealFinsetDef T) := by positivity
    have h_step_36023 : (1 : ℝ) ≤ (A 1 d 0 : ℝ) + ((Nat.choose 1 2 : ℕ) + 1) * (2 * ((1 : ℕ) : ℝ) + 1) + ((1 : ℕ) : ℝ) + 1 := by
      push_cast; nlinarith
    have := mul_le_mul_of_nonneg_right h_step_36023 (by positivity : (0 : ℝ) ≤ 1 + aux_sym_9179 a + Real.log |(discr K : ℝ)| + Real.log (placeIdealFinsetDef T))
    nlinarith
  | m + 2, a, x, hx, hsum, h_step_48919, h_step_37854, _, _, h_step_39618, aux_sym_989, aux_sym_1930 =>
    obtain ⟨h_step_17323, hN1, h_step_55359⟩ := hU K (m + 2) T a x hx hsum h_step_48919
    have hs : ∑ i, auxDef_9410 a x i = 0 := by
      rw [Fin.sum_univ_succ]; simp only [auxDef_9410, Fin.cons_zero, Fin.cons_succ]; rw [hsum]; ring
    have key := hN (m + 2) d 0 (by omega) K hd (auxDef_9410 a x) hs h_step_17323
    simp only [Nat.cast_zero, zero_add, div_one] at key
    have h_step_3412 : Real.log (placeIdealFinsetDef T) / (Module.finrank ℚ K : ℝ) ≤ Real.log (placeIdealFinsetDef T) := div_le_self aux_sym_6804 aux_sym_1538
    have hc0 : (0 : ℝ) ≤ (((m + 2).choose 2 : ℕ) : ℝ) + 1 := by positivity
    have aux_sym_7333 : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : placeFinrankIdealDef_2 (auxDef_9410 a x) ≤ Real.log (placeIdealFinsetDef T) + 2 * ((m + 2 : ℕ) : ℝ) * aux_sym_9179 a := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hc0
    have h_step_34918 : Real.log (placeIdealFinsetDef T) + 2 * ((m + 2 : ℕ) : ℝ) * aux_sym_9179 a ≤ (2 * ((m + 2 : ℕ) : ℝ) + 1) *
        (1 + aux_sym_9179 a + Real.log |(discr K : ℝ)| + Real.log (placeIdealFinsetDef T)) := by
      nlinarith [mul_nonneg aux_sym_7333 hD0, mul_nonneg aux_sym_7333 aux_sym_6804]
    have aux_sym_7635 := mul_le_mul_of_nonneg_left h_step_34918 hc0
    have aux_sym_4725 : (A (m + 2) d 0 : ℝ) * (1 + Real.log |(discr K : ℝ)|) ≤
        (A (m + 2) d 0 : ℝ) * (1 + aux_sym_9179 a + Real.log |(discr K : ℝ)| + Real.log (placeIdealFinsetDef T)) :=
      mul_le_mul_of_nonneg_left (by linarith) h_step_39618
    have aux_sym_5959 : ((m + 2 : ℕ) : ℝ) * aux_sym_9179 a ≤
        ((m + 2 : ℕ) : ℝ) * (1 + aux_sym_9179 a + Real.log |(discr K : ℝ)| + Real.log (placeIdealFinsetDef T)) :=
      mul_le_mul_of_nonneg_left (by linarith) aux_sym_7333
    have hS0 : 0 ≤ 1 + aux_sym_9179 a + Real.log |(discr K : ℝ)| + Real.log (placeIdealFinsetDef T) := by linarith
    linarith

theorem aux_lem_19010 {A : ℕ → ℕ → ℕ → ℕ} (hN : auxDef_7604 A) (aux_sym_5944 : logFinsetProdDef)
    (h2 : logFinsetDef_2) : auxDef_11225 (auxDef_8955 A) := by
  intro n a hsum hgcd h_step_48919 i
  have h_step_51003 : ∀ m : ℕ, (1 : ℝ) ≤ 2 * (prodDef_16 m : ℝ) → (1 : ℝ) ≤ (2 * (prodDef_16 m : ℝ)) ^ auxDef_8955 A n :=
    fun m h => one_le_pow₀ h
  match n, a, hsum, hgcd, h_step_48919, i with
  | 0, a, hsum, hgcd, _, _ =>
    exfalso
    have h0 : a 0 = 0 := by simpa using hsum
    have : Finset.univ.gcd a = 0 := Finset.gcd_eq_zero_iff.mpr (by intro j _; fin_cases j; exact h0)
    rw [this] at hgcd; exact zero_ne_one hgcd
  | 1, a, hsum, hgcd, h_step_48919, i =>
    have aux_sym_8036 : ∀ j, a j ≠ 0 := by
      intro j hj
      have := h_step_48919 {j} (Finset.singleton_nonempty j) (by
        intro h; have := congrArg Finset.card h; simp at this)
      simp [hj] at this
    obtain ⟨_, hR, _⟩ := aux_sym_5944 1 a hgcd aux_sym_8036
    have aux_sym_3145 : a 0 + a 1 = 0 := by simpa [Fin.sum_univ_two] using hsum
    have hi := h2.1 a aux_sym_3145 hgcd i
    have : |(a i : ℝ)| = 1 := by exact_mod_cast hi
    rw [this]
    exact h_step_51003 _ (by linarith)
  | m + 2, a, hsum, hgcd, h_step_48919, i =>
    have aux_sym_8036 : ∀ j, a j ≠ 0 := by
      intro j hj
      have := h_step_48919 {j} (Finset.singleton_nonempty j) (by
        intro h; have := congrArg Finset.card h; simp at this)
      simp [hj] at this
    obtain ⟨hH, hU, hR, hle⟩ := aux_sym_5944 (m + 2) a hgcd aux_sym_8036
    have h_step_39897 : ∑ j, (a j : ℚ) = 0 := by exact_mod_cast hsum
    have h_step_50090 : finsetSumDef_128 (fun j => (a j : ℚ)) := by
      intro I hI h_step_33445 h
      apply h_step_48919 I hI h_step_33445
      simp only at h
      exact_mod_cast h
    have key := hN (m + 2) 1 0 (by omega) ℚ (Module.finrank_self ℚ) (fun j => (a j : ℚ)) h_step_39897 h_step_50090
    rw [hH, h2.2] at key
    push_cast at key
    have hai : (1 : ℝ) ≤ |(a i : ℝ)| := by exact_mod_cast Int.one_le_abs (aux_sym_8036 i)
    have h_step_11388 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have h_step_12273 : (0 : ℝ) < prodDef_16 (∏ j, (a j).natAbs) := by linarith
    have h_step_37945 : 0 ≤ Real.log (prodDef_16 (∏ j, (a j).natAbs) : ℝ) := Real.log_nonneg hR
    rw [← Real.log_le_log_iff (by linarith) (by positivity), Real.log_pow,
      Real.log_mul (by norm_num) (by linarith)]
    have h_step_8431 : Real.log |(a i : ℝ)| ≤ Real.log (aux_sym_7327 a) := Real.log_le_log (by linarith) (hle i)
    have h_step_37854 : (0 : ℝ) ≤ A (m + 2) 1 0 := Nat.cast_nonneg _
    have hcast : ((auxDef_8955 A (m + 2) : ℕ) : ℝ) =
        2 * (A (m + 2) 1 0 : ℝ) + (((m + 2).choose 2 : ℕ) : ℝ) + 1 := by
      simp only [auxDef_8955]; push_cast; ring
    rw [hcast]
    have aux_sym_989 : (0 : ℝ) ≤ (((m + 2).choose 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast at aux_sym_989 ⊢
    have hU' := mul_le_mul_of_nonneg_left hU (by positivity : (0 : ℝ) ≤ ((m + 2 : ℕ).choose 2 : ℝ) + 1)
    push_cast at hU'
    nlinarith [mul_nonneg h_step_37854 h_step_37945, mul_nonneg aux_sym_989 h_step_37945, mul_le_mul_of_nonneg_left h_step_11388 h_step_37854]

end aux_sym_5167.AuxNs191.AuxNs380
