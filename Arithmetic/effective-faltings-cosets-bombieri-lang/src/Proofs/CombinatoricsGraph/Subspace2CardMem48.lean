module
public import Proofs.WittSubspace.Subspace2WittSubspaceNs1120

@[expose] public section

namespace Arithmetic2.Roth.Subspace2
open Finset

theorem card_mem_lem_48 {n p : ℕ} (hp : 1 ≤ p) (i : Fin n) :
    ((powersetCard p (univ : Finset (Fin n))).filter fun S => i ∈ S).card =
      (n - 1).choose (p - 1) := by
  classical
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have h_mem_hyp_2722 : (univ : Finset (Fin n)) = insert i (univ.erase i) := (insert_erase (mem_univ i)).symm
  rw [h_mem_hyp_2722, powersetCard_succ_insert (notMem_erase i univ), filter_union]
  have h1 : ((powersetCard (q + 1) (univ.erase i)).filter fun S => i ∈ S) = ∅ := by
    refine filter_eq_empty_iff.mpr fun S hS hiS => ?_
    exact notMem_erase i univ ((mem_powersetCard.mp hS).1 hiS)
  have h2 : (((powersetCard q (univ.erase i)).image (insert i)).filter fun S => i ∈ S) =
      (powersetCard q (univ.erase i)).image (insert i) :=
    filter_true_of_mem fun S hS => by
      obtain ⟨A, -, rfl⟩ := mem_image.mp hS
      exact mem_insert_self i A
  rw [h1, h2, empty_union, card_image_of_injOn, card_powersetCard, card_erase_of_mem (mem_univ i),
    card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  intro A hA B hB hAB
  have h_step_hyp_3272 : i ∉ A := fun h => notMem_erase i univ ((mem_powersetCard.mp hA).1 h)
  have h_step_hyp_18294 : i ∉ B := fun h => notMem_erase i univ ((mem_powersetCard.mp hB).1 h)
  have := congrArg (fun S => S.erase i) hAB
  simpa [erase_insert h_step_hyp_3272, erase_insert h_step_hyp_18294] using this

theorem sum_mem_lem_44 {n p : ℕ} (φ : Fin n → ℝ) (S : cardDef_36 n p) :
    ∑ a : Fin p, φ (matrixDef_912 n p (cardDef_70 n p S) a) = ∑ x ∈ S.1, φ x := by
  classical
  have hS : matrixDef_912 n p (cardDef_70 n p S) = S.1.orderEmbOfFin S.2 := by
    simp [matrixDef_912]
  rw [hS]
  conv_rhs => rw [← image_orderEmbOfFin_univ S.1 S.2]
  rw [sum_image fun a _ b _ h => (S.1.orderEmbOfFin S.2).injective h]

theorem sum_eq_lem_234 {n p : ℕ} (hp : 1 ≤ p) (φ : Fin n → ℝ) :
    ∑ I : Fin (n.choose p), ∑ a : Fin p, φ (matrixDef_912 n p I a) =
      ((n - 1).choose (p - 1) : ℝ) * ∑ i, φ i := by
  classical
  rw [← (cardDef_70 n p).sum_comp]
  simp_rw [sum_mem_lem_44]
  rw [← sum_subtype (powersetCard p (univ : Finset (Fin n)))
    (fun S => by simp [mem_powersetCard]) (fun S => ∑ x ∈ S, φ x)]
  have : ∀ S : Finset (Fin n), ∑ x ∈ S, φ x = ∑ x, if x ∈ S then φ x else 0 := fun S => by
    rw [sum_ite_mem, univ_inter]
  simp_rw [this]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_const, card_mem_lem_48 hp i, nsmul_eq_mul]
  simp only [mem_univ, if_true]

theorem abs_le_lem_2404 {p : ℕ} (f : Fin p → ℕ) (hf : StrictMono f) (a : Fin p) :
    ∀ j (hj : a.val + j < p), f a + j ≤ f ⟨a.val + j, hj⟩
  | 0, _ => le_of_eq (by simp)
  | j + 1, hj => by
    have ih := abs_le_lem_2404 f hf a j (by omega)
    have : f ⟨a.val + j, by omega⟩ < f ⟨a.val + (j + 1), hj⟩ := hf (Fin.mk_lt_mk.mpr (by omega))
    omega

theorem combinatorics_graph_le_of_card_lem_20 {n p : ℕ} (J : Finset (Fin n)) (matrix_eq_zero_lem_168 : J.card = p) (a : Fin p) :
    (J.orderEmbOfFin matrix_eq_zero_lem_168 a : ℕ) + p ≤ n + a := by
  have hmono : StrictMono fun b : Fin p => (J.orderEmbOfFin matrix_eq_zero_lem_168 b : ℕ) :=
    fun b c hbc => (J.orderEmbOfFin matrix_eq_zero_lem_168).strictMono hbc
  have hb : a.val + (p - 1 - a.val) < p := by have := a.isLt; omega
  have h := abs_le_lem_2404 _ hmono a (p - 1 - a.val) hb
  have hlt := (J.orderEmbOfFin matrix_eq_zero_lem_168 ⟨a.val + (p - 1 - a.val), hb⟩).isLt
  have := a.isLt
  omega

theorem combinatorics_graph_prop_of_mono_card_lem {n k p : ℕ} (hkp : k + p = n) (schemes_curves_mem_lem_272 : 1 ≤ k) (hp : 1 ≤ p)
    (f : Fin n → ℝ) (core_arithmetic_eq_zero_lem_46 : ∀ i, 0 ≤ f i) (hmono : Monotone f) (J : Finset (Fin n))
    (matrix_eq_zero_lem_168 : J.card = p) (h_step_hyp_35970 : ∃ i ∈ J, i.val < k) :
    (∏ a : Fin p, f (J.orderEmbOfFin matrix_eq_zero_lem_168 a)) * f ⟨k, by omega⟩ ≤
      f ⟨k - 1, by omega⟩ * ∏ a : Fin p, f ⟨k + a.val, by have := a.isLt; omega⟩ := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  have h0 : f (J.orderEmbOfFin matrix_eq_zero_lem_168 0) ≤ f ⟨k - 1, by omega⟩ := by
    apply hmono
    obtain ⟨i, h_step_hyp_1844, hik⟩ := h_step_hyp_35970
    have hz : J.orderEmbOfFin matrix_eq_zero_lem_168 0 = J.min' ⟨i, h_step_hyp_1844⟩ :=
      orderEmbOfFin_zero matrix_eq_zero_lem_168 (Nat.succ_pos q)
    rw [hz, Fin.le_iff_val_le_val]
    have := J.min'_le i h_step_hyp_1844
    rw [Fin.le_iff_val_le_val] at this
    simp only
    omega
  have hs : ∏ a : Fin q, f (J.orderEmbOfFin matrix_eq_zero_lem_168 a.succ) ≤
      ∏ a : Fin q, f ⟨k + (a.succ : Fin (q + 1)).val, by have := a.isLt; simp; omega⟩ := by
    refine Finset.prod_le_prod₀ (fun a _ => core_arithmetic_eq_zero_lem_46 _) fun a _ => hmono ?_
    rw [Fin.le_iff_val_le_val]
    have := combinatorics_graph_le_of_card_lem_20 J matrix_eq_zero_lem_168 a.succ
    simp only [Fin.val_succ] at this ⊢
    omega
  have hk : f ⟨k, by omega⟩ = f ⟨k + (0 : Fin (q + 1)).val, by simp; omega⟩ := by simp
  have hA : 0 ≤ ∏ a : Fin q, f (J.orderEmbOfFin matrix_eq_zero_lem_168 a.succ) := prod_nonneg fun a _ => core_arithmetic_eq_zero_lem_46 _
  rw [← hk]
  calc f (J.orderEmbOfFin matrix_eq_zero_lem_168 0) * (∏ a : Fin q, f (J.orderEmbOfFin matrix_eq_zero_lem_168 a.succ)) * f ⟨k, by omega⟩
      ≤ f ⟨k - 1, by omega⟩ * (∏ a : Fin q, f ⟨k + (a.succ : Fin (q + 1)).val, by
          have := a.isLt; simp; omega⟩) * f ⟨k, by omega⟩ := by
        gcongr
        · exact core_arithmetic_eq_zero_lem_46 _
        · exact core_arithmetic_eq_zero_lem_46 _
    _ = f ⟨k - 1, by omega⟩ * (f ⟨k, by omega⟩ * ∏ a : Fin q, f ⟨k + (a.succ : Fin (q + 1)).val, by
          have := a.isLt; simp; omega⟩) := by ring

theorem inj_le_lem_46 (n s : ℕ) (I : Fin (n.choose s)) : Function.Injective (matrixDef_912 n s I) := by
  unfold matrixDef_912
  exact (Finset.orderEmbOfFin _ _).injective

theorem combinatorics_graph_exists_lem_496 {n k : ℕ} (hk : k < n) (schemes_curves_mem_lem_272 : 1 ≤ k) : 2 ≤ n.choose (n - k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, m + 1 - k = q + 1 := ⟨m - k, by omega⟩
  rw [hq, Nat.choose_succ_succ']
  have h1 := Nat.choose_pos (show q ≤ m by omega)
  have h2 := Nat.choose_pos (show q + 1 ≤ m by omega)
  omega

theorem combinatorics_graph_le_lem_380 {n p : ℕ} (hp : p ≤ n) : n.choose p * p.factorial ≤ n.factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial hp
  calc n.choose p * p.factorial ≤ n.choose p * p.factorial * (n - p).factorial :=
        Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
    _ = n.factorial := h

theorem combinatorics_graph_le_lem_1928 (n d C₃ h_step_hyp_4840 : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) + 1) + n.factorial + n * h_step_hyp_4840 + C₃ + n * ((d : ℝ) + 1) * (n.factorial + n) ≤
      ((C₃ : ℝ) + h_step_hyp_4840 + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) * ((n.factorial : ℝ) + 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : (1 : ℝ) ≤ (C₃ : ℝ) + h_step_hyp_4840 + 1 := by have := (Nat.cast_nonneg C₃ : (0 : ℝ) ≤ _); have := (Nat.cast_nonneg h_step_hyp_4840 : (0 : ℝ) ≤ _); linarith
  have hb : (1 : ℝ) ≤ (d : ℝ) + 1 := by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ _); linarith
  have core_arithmetic_eq_zero_lem_46 : (0 : ℝ) ≤ n.factorial := Nat.cast_nonneg _
  have hf : (1 : ℝ) ≤ (n.factorial : ℝ) + 1 := by linarith
  set cc : ℝ := (C₃ : ℝ) + h_step_hyp_4840 + 1
  set matrix_det_ne_zero_of_lin_indep_lem_4 : ℝ := (d : ℝ) + 1
  set artin_galois_prop_of_ideal_lem_22 : ℝ := (n.factorial : ℝ) + 1
  set Q := cc * matrix_det_ne_zero_of_lin_indep_lem_4 * artin_galois_prop_of_ideal_lem_22
  have hcb : 1 ≤ cc * matrix_det_ne_zero_of_lin_indep_lem_4 := one_le_mul_of_one_le_of_one_le hc hb
  have hbf : 1 ≤ matrix_det_ne_zero_of_lin_indep_lem_4 * artin_galois_prop_of_ideal_lem_22 := one_le_mul_of_one_le_of_one_le hb hf
  have h_step_hyp_9322 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hcb hf
  have matrix_linear_eq_lem_12664 : cc ≤ Q := by
    have : cc * 1 ≤ cc * (matrix_det_ne_zero_of_lin_indep_lem_4 * artin_galois_prop_of_ideal_lem_22) := mul_le_mul_of_nonneg_left hbf (by linarith)
    simp only [Q]; nlinarith
  have hQf : artin_galois_prop_of_ideal_lem_22 ≤ Q := by
    have : 1 * artin_galois_prop_of_ideal_lem_22 ≤ (cc * matrix_det_ne_zero_of_lin_indep_lem_4) * artin_galois_prop_of_ideal_lem_22 := mul_le_mul_of_nonneg_right hcb (by linarith)
    simp only [Q]; linarith
  have h_le_hyp_1554 : matrix_det_ne_zero_of_lin_indep_lem_4 * artin_galois_prop_of_ideal_lem_22 ≤ Q := by
    have : 1 * (matrix_det_ne_zero_of_lin_indep_lem_4 * artin_galois_prop_of_ideal_lem_22) ≤ cc * (matrix_det_ne_zero_of_lin_indep_lem_4 * artin_galois_prop_of_ideal_lem_22) := mul_le_mul_of_nonneg_right hc (by linarith)
    simp only [Q]; nlinarith
  have hQb : matrix_det_ne_zero_of_lin_indep_lem_4 ≤ Q := by
    have : matrix_det_ne_zero_of_lin_indep_lem_4 * 1 ≤ matrix_det_ne_zero_of_lin_indep_lem_4 * artin_galois_prop_of_ideal_lem_22 := mul_le_mul_of_nonneg_left hf (by linarith)
    linarith
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := by linarith
  have a1 : (n : ℝ) * cc ≤ n * Q := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_12664 core_arithmetic_le_lem_1142
  have a2 : (n : ℝ) * (matrix_det_ne_zero_of_lin_indep_lem_4 * artin_galois_prop_of_ideal_lem_22) ≤ n * Q := mul_le_mul_of_nonneg_left h_le_hyp_1554 core_arithmetic_le_lem_1142
  have a3 : (n : ℝ) ^ 2 * matrix_det_ne_zero_of_lin_indep_lem_4 ≤ n ^ 2 * Q := mul_le_mul_of_nonneg_left hQb (by positivity)
  have polynomial_rings_le_lem_1128 : ((n : ℝ) + 1) * 1 ≤ ((n : ℝ) + 1) * Q := mul_le_mul_of_nonneg_left h_step_hyp_9322 (by linarith)
  have polynomial_rings_le_lem_1056 : (C₃ : ℝ) ≤ n * C₃ := le_mul_of_one_le_left (Nat.cast_nonneg _) hn'
  have polynomial_rings_exists_lem_148 : (n : ℝ) * matrix_det_ne_zero_of_lin_indep_lem_4 * (n.factorial + n) = n * (matrix_det_ne_zero_of_lin_indep_lem_4 * artin_galois_prop_of_ideal_lem_22) - n * matrix_det_ne_zero_of_lin_indep_lem_4 + n ^ 2 * matrix_det_ne_zero_of_lin_indep_lem_4 := by
    simp only [artin_galois_prop_of_ideal_lem_22]; ring
  have a7 : (0 : ℝ) ≤ n * matrix_det_ne_zero_of_lin_indep_lem_4 := by positivity
  have core_arithmetic_le_lem_6554 : cc * (n + 2) ^ 2 * matrix_det_ne_zero_of_lin_indep_lem_4 * artin_galois_prop_of_ideal_lem_22 = Q * (n ^ 2 + 4 * n + 4) := by simp only [Q]; ring
  rw [core_arithmetic_le_lem_6554]
  nlinarith

end Arithmetic2.Roth.Subspace2
