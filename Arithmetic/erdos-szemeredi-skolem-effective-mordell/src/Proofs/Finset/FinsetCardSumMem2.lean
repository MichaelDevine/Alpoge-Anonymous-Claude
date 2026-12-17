module
public import Proofs.NumberField.NumberFieldPlaceMatrixDefs

@[expose] public section

namespace aux_sym_5167.AuxNs191.AuxNs380
open Finset

theorem finset_card_mem_lem_2 {n p : ℕ} (hp : 1 ≤ p) (i : Fin n) :
    ((powersetCard p (univ : Finset (Fin n))).filter fun S => i ∈ S).card =
      (n - 1).choose (p - 1) := by
  classical
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have h_step_35346 : (univ : Finset (Fin n)) = insert i (univ.erase i) := (insert_erase (mem_univ i)).symm
  rw [h_step_35346, powersetCard_succ_insert (notMem_erase i univ), filter_union]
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
  have h_step_2835 : i ∉ A := fun h => notMem_erase i univ ((mem_powersetCard.mp hA).1 h)
  have h_step_16162 : i ∉ B := fun h => notMem_erase i univ ((mem_powersetCard.mp hB).1 h)
  have := congrArg (fun S => S.erase i) hAB
  simpa [erase_insert h_step_2835, erase_insert h_step_16162] using this

theorem sum_eq_lem_21 {n p : ℕ} (φ : Fin n → ℝ) (S : finsetCardDef_28 n p) :
    ∑ a : Fin p, φ (aux_decl_1017 n p (auxDef_9226 n p S) a) = ∑ x ∈ S.1, φ x := by
  classical
  have hS : aux_decl_1017 n p (auxDef_9226 n p S) = S.1.orderEmbOfFin S.2 := by
    simp [aux_decl_1017]
  rw [hS]
  conv_rhs => rw [← image_orderEmbOfFin_univ S.1 S.2]
  rw [sum_image fun a _ b _ h => (S.1.orderEmbOfFin S.2).injective h]

theorem sum_lem_20 {n p : ℕ} (hp : 1 ≤ p) (φ : Fin n → ℝ) :
    ∑ I : Fin (n.choose p), ∑ a : Fin p, φ (aux_decl_1017 n p I a) =
      ((n - 1).choose (p - 1) : ℝ) * ∑ i, φ i := by
  classical
  rw [← (auxDef_9226 n p).sum_comp]
  simp_rw [sum_eq_lem_21]
  rw [← sum_subtype (powersetCard p (univ : Finset (Fin n)))
    (fun S => by simp [mem_powersetCard]) (fun S => ∑ x ∈ S, φ x)]
  have : ∀ S : Finset (Fin n), ∑ x ∈ S, φ x = ∑ x, if x ∈ S then φ x else 0 := fun S => by
    rw [sum_ite_mem, univ_inter]
  simp_rw [this]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_const, finset_card_mem_lem_2 hp i, nsmul_eq_mul]
  simp only [mem_univ, if_true]

theorem aux_le_lem_10507 {p : ℕ} (f : Fin p → ℕ) (hf : StrictMono f) (a : Fin p) :
    ∀ j (hj : a.val + j < p), f a + j ≤ f ⟨a.val + j, hj⟩
  | 0, _ => le_of_eq (by simp)
  | j + 1, hj => by
    have ih := aux_le_lem_10507 f hf a j (by omega)
    have : f ⟨a.val + j, by omega⟩ < f ⟨a.val + (j + 1), hj⟩ := hf (Fin.mk_lt_mk.mpr (by omega))
    omega

theorem le_of_finset_card_lem_18 {n p : ℕ} (J : Finset (Fin n)) (aux_sym_5952 : J.card = p) (a : Fin p) :
    (J.orderEmbOfFin aux_sym_5952 a : ℕ) + p ≤ n + a := by
  have hmono : StrictMono fun b : Fin p => (J.orderEmbOfFin aux_sym_5952 b : ℕ) :=
    fun b c hbc => (J.orderEmbOfFin aux_sym_5952).strictMono hbc
  have hb : a.val + (p - 1 - a.val) < p := by have := a.isLt; omega
  have h := aux_le_lem_10507 _ hmono a (p - 1 - a.val) hb
  have hlt := (J.orderEmbOfFin aux_sym_5952 ⟨a.val + (p - 1 - a.val), hb⟩).isLt
  have := a.isLt
  omega

theorem prod_le_of_finset_card_lem {n k p : ℕ} (hkp : k + p = n) (aux_sym_6640 : 1 ≤ k) (hp : 1 ≤ p)
    (f : Fin n → ℝ) (aux_sym_706 : ∀ i, 0 ≤ f i) (hmono : Monotone f) (J : Finset (Fin n))
    (aux_sym_5952 : J.card = p) (h_step_31735 : ∃ i ∈ J, i.val < k) :
    (∏ a : Fin p, f (J.orderEmbOfFin aux_sym_5952 a)) * f ⟨k, by omega⟩ ≤
      f ⟨k - 1, by omega⟩ * ∏ a : Fin p, f ⟨k + a.val, by have := a.isLt; omega⟩ := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  have h0 : f (J.orderEmbOfFin aux_sym_5952 0) ≤ f ⟨k - 1, by omega⟩ := by
    apply hmono
    obtain ⟨i, h_step_1603, hik⟩ := h_step_31735
    have hz : J.orderEmbOfFin aux_sym_5952 0 = J.min' ⟨i, h_step_1603⟩ :=
      orderEmbOfFin_zero aux_sym_5952 (Nat.succ_pos q)
    rw [hz, Fin.le_iff_val_le_val]
    have := J.min'_le i h_step_1603
    rw [Fin.le_iff_val_le_val] at this
    simp only
    omega
  have hs : ∏ a : Fin q, f (J.orderEmbOfFin aux_sym_5952 a.succ) ≤
      ∏ a : Fin q, f ⟨k + (a.succ : Fin (q + 1)).val, by have := a.isLt; simp; omega⟩ := by
    refine Finset.prod_le_prod₀ (fun a _ => aux_sym_706 _) fun a _ => hmono ?_
    rw [Fin.le_iff_val_le_val]
    have := le_of_finset_card_lem_18 J aux_sym_5952 a.succ
    simp only [Fin.val_succ] at this ⊢
    omega
  have hk : f ⟨k, by omega⟩ = f ⟨k + (0 : Fin (q + 1)).val, by simp; omega⟩ := by simp
  have hA : 0 ≤ ∏ a : Fin q, f (J.orderEmbOfFin aux_sym_5952 a.succ) := prod_nonneg fun a _ => aux_sym_706 _
  rw [← hk]
  calc f (J.orderEmbOfFin aux_sym_5952 0) * (∏ a : Fin q, f (J.orderEmbOfFin aux_sym_5952 a.succ)) * f ⟨k, by omega⟩
      ≤ f ⟨k - 1, by omega⟩ * (∏ a : Fin q, f ⟨k + (a.succ : Fin (q + 1)).val, by
          have := a.isLt; simp; omega⟩) * f ⟨k, by omega⟩ := by
        gcongr
        · exact aux_sym_706 _
        · exact aux_sym_706 _
    _ = f ⟨k - 1, by omega⟩ * (f ⟨k, by omega⟩ * ∏ a : Fin q, f ⟨k + (a.succ : Fin (q + 1)).val, by
          have := a.isLt; simp; omega⟩) := by ring

theorem aux_injective_lem_346 (n s : ℕ) (I : Fin (n.choose s)) : Function.Injective (aux_decl_1017 n s I) := by
  unfold aux_decl_1017
  exact (Finset.orderEmbOfFin _ _).injective

theorem aux_le_lem_10481 {n k : ℕ} (hk : k < n) (aux_sym_6640 : 1 ≤ k) : 2 ≤ n.choose (n - k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, m + 1 - k = q + 1 := ⟨m - k, by omega⟩
  rw [hq, Nat.choose_succ_succ']
  have h1 := Nat.choose_pos (show q ≤ m by omega)
  have h2 := Nat.choose_pos (show q + 1 ≤ m by omega)
  omega

theorem aux_le_lem_1262 {n p : ℕ} (hp : p ≤ n) : n.choose p * p.factorial ≤ n.factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial hp
  calc n.choose p * p.factorial ≤ n.choose p * p.factorial * (n - p).factorial :=
        Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
    _ = n.factorial := h

theorem aux_le_lem_6502 (n d C₃ h_step_4249 : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) + 1) + n.factorial + n * h_step_4249 + C₃ + n * ((d : ℝ) + 1) * (n.factorial + n) ≤
      ((C₃ : ℝ) + h_step_4249 + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) * ((n.factorial : ℝ) + 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : (1 : ℝ) ≤ (C₃ : ℝ) + h_step_4249 + 1 := by have := (Nat.cast_nonneg C₃ : (0 : ℝ) ≤ _); have := (Nat.cast_nonneg h_step_4249 : (0 : ℝ) ≤ _); linarith
  have hb : (1 : ℝ) ≤ (d : ℝ) + 1 := by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ _); linarith
  have aux_sym_706 : (0 : ℝ) ≤ n.factorial := Nat.cast_nonneg _
  have hf : (1 : ℝ) ≤ (n.factorial : ℝ) + 1 := by linarith
  set cc : ℝ := (C₃ : ℝ) + h_step_4249 + 1
  set aux_sym_1749 : ℝ := (d : ℝ) + 1
  set aux_sym_5926 : ℝ := (n.factorial : ℝ) + 1
  set Q := cc * aux_sym_1749 * aux_sym_5926
  have hcb : 1 ≤ cc * aux_sym_1749 := one_le_mul_of_one_le_of_one_le hc hb
  have hbf : 1 ≤ aux_sym_1749 * aux_sym_5926 := one_le_mul_of_one_le_of_one_le hb hf
  have h_step_8187 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hcb hf
  have aux_sym_9943 : cc ≤ Q := by
    have : cc * 1 ≤ cc * (aux_sym_1749 * aux_sym_5926) := mul_le_mul_of_nonneg_left hbf (by linarith)
    simp only [Q]; nlinarith
  have hQf : aux_sym_5926 ≤ Q := by
    have : 1 * aux_sym_5926 ≤ (cc * aux_sym_1749) * aux_sym_5926 := mul_le_mul_of_nonneg_right hcb (by linarith)
    simp only [Q]; linarith
  have h_step_5720 : aux_sym_1749 * aux_sym_5926 ≤ Q := by
    have : 1 * (aux_sym_1749 * aux_sym_5926) ≤ cc * (aux_sym_1749 * aux_sym_5926) := mul_le_mul_of_nonneg_right hc (by linarith)
    simp only [Q]; nlinarith
  have hQb : aux_sym_1749 ≤ Q := by
    have : aux_sym_1749 * 1 ≤ aux_sym_1749 * aux_sym_5926 := mul_le_mul_of_nonneg_left hf (by linarith)
    linarith
  have aux_sym_1930 : (0 : ℝ) ≤ n := by linarith
  have a1 : (n : ℝ) * cc ≤ n * Q := mul_le_mul_of_nonneg_left aux_sym_9943 aux_sym_1930
  have a2 : (n : ℝ) * (aux_sym_1749 * aux_sym_5926) ≤ n * Q := mul_le_mul_of_nonneg_left h_step_5720 aux_sym_1930
  have a3 : (n : ℝ) ^ 2 * aux_sym_1749 ≤ n ^ 2 * Q := mul_le_mul_of_nonneg_left hQb (by positivity)
  have aux_sym_6438 : ((n : ℝ) + 1) * 1 ≤ ((n : ℝ) + 1) * Q := mul_le_mul_of_nonneg_left h_step_8187 (by linarith)
  have aux_sym_6135 : (C₃ : ℝ) ≤ n * C₃ := le_mul_of_one_le_left (Nat.cast_nonneg _) hn'
  have aux_sym_1912 : (n : ℝ) * aux_sym_1749 * (n.factorial + n) = n * (aux_sym_1749 * aux_sym_5926) - n * aux_sym_1749 + n ^ 2 * aux_sym_1749 := by
    simp only [aux_sym_5926]; ring
  have a7 : (0 : ℝ) ≤ n * aux_sym_1749 := by positivity
  have aux_sym_10581 : cc * (n + 2) ^ 2 * aux_sym_1749 * aux_sym_5926 = Q * (n ^ 2 + 4 * n + 4) := by simp only [Q]; ring
  rw [aux_sym_10581]
  nlinarith

end aux_sym_5167.AuxNs191.AuxNs380
