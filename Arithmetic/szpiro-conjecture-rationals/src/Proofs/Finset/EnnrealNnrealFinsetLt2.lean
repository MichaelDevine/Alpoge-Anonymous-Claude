import Proofs.General.ExpLogEnnreal
import Foundations.MvPolynomial.MvpolyPolyEnnrealEq

open scoped ENNReal

namespace aux_sym_5167.AuxNs2379

private lemma aux_lt_lem_462 {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) : aux_sym_177 p m T < 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hpos : 0 < T * (p : ℝ) ^ m := by positivity
  rw [aux_sym_177, ENNReal.ofReal_lt_one, ← Real.exp_zero, Real.exp_lt_exp]
  exact div_neg_of_neg_of_pos (by norm_num) hpos

private lemma sum_le_of_ennreal_nnreal_lem_9 {y : ℝ≥0∞} (hy : y ≤ 1) {p : ℕ} (hp : 0 < p) (g K : ℕ) :
    ∑' a : ℕ, (if g < p * a + K then y ^ (p * a) else 0) ≤ y ^ (g - K) * ∑' a : ℕ, y ^ (p * a) := by
  classical
  have hex : ∃ a, g < p * a + K := ⟨g + 1, by nlinarith⟩
  have hspec : g < p * Nat.find hex + K := Nat.find_spec hex
  have hsupp : (Function.support fun a : ℕ => if g < p * a + K then y ^ (p * a) else 0) ⊆
      Set.range (· + Nat.find hex) := by
    intro a ha
    have hga : g < p * a + K := by
      by_contra h
      exact ha (by simp [h])
    exact ⟨a - Nat.find hex, Nat.sub_add_cancel (Nat.find_min' hex hga)⟩
  rw [← (add_left_injective (Nat.find hex)).tsum_eq hsupp, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun b => ?_
  split_ifs
  · rw [← pow_add]
    refine pow_le_pow_of_le_one zero_le hy ?_
    rw [mul_add]
    omega
  · exact zero_le

private lemma sum_prod_eq_of_ennreal_lem_4 {n : ℕ} (y : ℝ≥0∞) (c : Fin n → ℕ) :
    ∑' β : Fin n → ℕ, y ^ (∑ j, c j * β j) = ∏ j, (1 - y ^ c j)⁻¹ := by
  rw [← aux_sym_6310.sum_prod_eq_of_ennreal_lem]
  congr 1
  funext β
  simp_rw [← pow_mul, Finset.prod_pow_eq_pow_sum]

private lemma ennreal_nnreal_le_lem_30 (A B : ℕ → ℝ≥0∞)
    (h : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ≥0∞) * A j ≤ ((j + 2 : ℕ) : ℝ≥0∞) * B j) (n : ℕ) :
    ∏ j : Fin n, A j ≤ ((n + 1 : ℕ) : ℝ≥0∞) * ∏ j : Fin n, B j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    calc (∏ j : Fin n, A j) * A n ≤ (((n + 1 : ℕ) : ℝ≥0∞) * ∏ j : Fin n, B j) * A n :=
          mul_le_mul_left ih _
      _ = (∏ j : Fin n, B j) * (((n + 1 : ℕ) : ℝ≥0∞) * A n) := by ring
      _ ≤ (∏ j : Fin n, B j) * (((n + 2 : ℕ) : ℝ≥0∞) * B n) := mul_le_mul_right (h n) _
      _ = ((n + 1 + 1 : ℕ) : ℝ≥0∞) * ((∏ j : Fin n, B j) * B n) := by push_cast; ring

private lemma sum_lem_215 (p : ℕ) {n : ℕ} (a : ℕ) (β : Fin n → ℕ) :
    AuxNs336 p (Fin.cons a β : Fin (n + 1) → ℕ) =
      p * a + ∑ j : Fin n, ((j : ℕ) + 2) * p ^ ((j : ℕ) + 2) * β j := by
  simp only [AuxNs336, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
  ring_nf

private lemma sum_eq_lem_431 (p : ℕ) {n : ℕ} (a : ℕ) (β : Fin n → ℕ) :
    aux_decl_293 p (Fin.cons a β : Fin (n + 1) → ℕ) = p * a + ∑ j : Fin n, p ^ ((j : ℕ) + 2) * β j := by
  simp only [aux_decl_293, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
  ring_nf

private lemma sum_eq_of_ennreal_nnreal_lem_10 (y : ℝ≥0∞) (p : ℕ) : ∑' a : ℕ, y ^ (p * a) = (1 - y ^ p)⁻¹ := by
  simp_rw [pow_mul]
  exact ENNReal.tsum_geometric _

private lemma sum_le_of_ennreal_nnreal_lem {y : ℝ≥0∞} (hy : y < 1) {p : ℕ} (hp : 0 < p) {g K D S : ℕ} (hS : S = K + D) :
    ∑' a : ℕ, (if g < p * a + K then y ^ (p * a + S) else 0) ≤ y ^ g * (1 - y ^ p)⁻¹ * y ^ D := by
  calc ∑' a : ℕ, (if g < p * a + K then y ^ (p * a + S) else 0)
        = (∑' a : ℕ, if g < p * a + K then y ^ (p * a) else 0) * y ^ S := by
          rw [← ENNReal.tsum_mul_right]
          congr 1
          funext a
          split_ifs <;> simp [pow_add]
    _ ≤ (y ^ (g - K) * ∑' a : ℕ, y ^ (p * a)) * y ^ S := mul_le_mul_left (sum_le_of_ennreal_nnreal_lem_9 hy.le hp g K) _
    _ = (1 - y ^ p)⁻¹ * y ^ (g - K + S) := by rw [sum_eq_of_ennreal_nnreal_lem_10, pow_add]; ring
    _ ≤ (1 - y ^ p)⁻¹ * y ^ (g + D) :=
          mul_le_mul_right (pow_le_pow_of_le_one zero_le hy.le (by omega)) _
    _ = y ^ g * (1 - y ^ p)⁻¹ * y ^ D := by rw [pow_add]; ring

private lemma ennreal_nnreal_le_lem_6 {y : ℝ≥0∞} (hy : y < 1) {p : ℕ} (hp : 0 < p) (j : ℕ) :
    ((j + 1 : ℕ) : ℝ≥0∞) * (1 - y ^ ((j + 1) * p ^ (j + 2)))⁻¹ ≤
      ((j + 2 : ℕ) : ℝ≥0∞) * (1 - y ^ ((j + 2) * p ^ (j + 2)))⁻¹ := by
  have hc : 0 < (j + 1) * p ^ (j + 2) := by positivity
  have hle : (j + 1) * p ^ (j + 2) ≤ (j + 2) * p ^ (j + 2) := Nat.mul_le_mul_right _ (by omega)
  have h := aux_sym_6310.ennreal_nnreal_le_lem_4 hy hc hle
  have aux_sym_2439 : ((p ^ (j + 2) : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  refine (ENNReal.mul_le_mul_iff_right aux_sym_2439 (ENNReal.natCast_ne_top _)).mp ?_
  calc ((p ^ (j + 2) : ℕ) : ℝ≥0∞) * (((j + 1 : ℕ) : ℝ≥0∞) * (1 - y ^ ((j + 1) * p ^ (j + 2)))⁻¹)
        = (((j + 1) * p ^ (j + 2) : ℕ) : ℝ≥0∞) * (1 - y ^ ((j + 1) * p ^ (j + 2)))⁻¹ := by
          push_cast; ring
    _ ≤ (((j + 2) * p ^ (j + 2) : ℕ) : ℝ≥0∞) * (1 - y ^ ((j + 2) * p ^ (j + 2)))⁻¹ := h
    _ = ((p ^ (j + 2) : ℕ) : ℝ≥0∞) * (((j + 2 : ℕ) : ℝ≥0∞) * (1 - y ^ ((j + 2) * p ^ (j + 2)))⁻¹) := by
          push_cast; ring

private lemma sum_eq_of_ennreal_nnreal_lem_16 {n : ℕ} (F : (Fin (n + 1) → ℕ) → ℝ≥0∞) :
    ∑' α, F α = ∑' β : Fin n → ℕ, ∑' a : ℕ, F (Fin.cons a β) := by
  rw [← (Fin.consEquiv fun _ => ℕ).tsum_eq, ENNReal.tsum_prod']
  exact ENNReal.tsum_comm

private lemma ennreal_nnreal_le_lem_10 {p : ℕ} (hp : 2 ≤ p) {y : ℝ≥0∞} (hy : y < 1) (n g : ℕ) :
    ∑' α : Fin (n + 1) → ℕ, (if g < aux_decl_293 p α then y ^ AuxNs336 p α else 0) ≤
      ((n + 1 : ℕ) : ℝ≥0∞) * y ^ g * ∑' α : Fin (n + 1) → ℕ, y ^ AuxNs336 p α := by
  have hp0 : 0 < p := by omega
  have h_step_44274 : ∑' α : Fin (n + 1) → ℕ, y ^ AuxNs336 p α =
      (1 - y ^ p)⁻¹ * ∏ j : Fin n, (1 - y ^ (((j : ℕ) + 2) * p ^ ((j : ℕ) + 2)))⁻¹ := by
    rw [sum_eq_of_ennreal_nnreal_lem_16]
    simp_rw [sum_lem_215, pow_add, ENNReal.tsum_mul_right, sum_eq_of_ennreal_nnreal_lem_10, ENNReal.tsum_mul_left]
    rw [sum_prod_eq_of_ennreal_lem_4]
  rw [sum_eq_of_ennreal_nnreal_lem_16]
  simp_rw [sum_eq_lem_431, sum_lem_215]
  calc ∑' β : Fin n → ℕ, ∑' a : ℕ, (if g < p * a + ∑ j : Fin n, p ^ ((j : ℕ) + 2) * β j
          then y ^ (p * a + ∑ j : Fin n, ((j : ℕ) + 2) * p ^ ((j : ℕ) + 2) * β j) else 0)
        ≤ ∑' β : Fin n → ℕ,
          y ^ g * (1 - y ^ p)⁻¹ * y ^ (∑ j : Fin n, ((j : ℕ) + 1) * p ^ ((j : ℕ) + 2) * β j) :=
        ENNReal.tsum_le_tsum fun β => sum_le_of_ennreal_nnreal_lem hy hp0 (by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring)
    _ = y ^ g * (1 - y ^ p)⁻¹ * ∏ j : Fin n, (1 - y ^ (((j : ℕ) + 1) * p ^ ((j : ℕ) + 2)))⁻¹ := by
        rw [ENNReal.tsum_mul_left, sum_prod_eq_of_ennreal_lem_4]
    _ ≤ y ^ g * (1 - y ^ p)⁻¹ *
          (((n + 1 : ℕ) : ℝ≥0∞) * ∏ j : Fin n, (1 - y ^ (((j : ℕ) + 2) * p ^ ((j : ℕ) + 2)))⁻¹) :=
        mul_le_mul_right (ennreal_nnreal_le_lem_30 (fun j => (1 - y ^ ((j + 1) * p ^ (j + 2)))⁻¹)
          (fun j => (1 - y ^ ((j + 2) * p ^ (j + 2)))⁻¹) (ennreal_nnreal_le_lem_6 hy hp0) n) _
    _ = ((n + 1 : ℕ) : ℝ≥0∞) * y ^ g * ∑' α : Fin (n + 1) → ℕ, y ^ AuxNs336 p α := by
        rw [h_step_44274]; ring

theorem aux_lem_12352 : sumDef_218 := by
  intro p m g T hp hT hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact ennreal_nnreal_le_lem_10 hp (aux_lt_lem_462 hp hT) n g

end aux_sym_5167.AuxNs2379
