module
public import Foundations.WittVector.WittMvpolyPoly3

@[expose] public section

noncomputable section
namespace aux_sym_6310
open MvPolynomial
open scoped Polynomial ENNReal

namespace AuxStruct92

theorem sum_prod_eq_of_ennreal_lem_2 (n : ℕ) (r : Fin n → ℝ≥0∞) :
    ∑' a : Fin n → ℕ, ∏ v, r v ^ a v = ∏ v, (1 - r v)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ => ℕ).tsum_eq]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod']
    simp only [ENNReal.tsum_mul_left, ih fun i => r i.succ, ENNReal.tsum_mul_right,
      ENNReal.tsum_geometric]
theorem finset_sum_le_lem_75 (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (β : ℕ) :
    (β : ℝ) * t ^ β ≤ ∑ i ∈ Finset.range β, t ^ i := by
  simpa using Finset.card_nsmul_le_sum (Finset.range β) (fun i => t ^ i) (t ^ β)
    fun i hi => pow_le_pow_of_le_one h0 h1 (Finset.mem_range.1 hi).le
theorem finset_sum_le_lem (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (α : ℕ) :
    ∑ i ∈ Finset.range α, t ^ i ≤ α := by
  simpa using Finset.sum_le_card_nsmul (Finset.range α) (fun i => t ^ i) 1
    fun i _ => pow_le_one₀ h0 h1
theorem finset_sum_le_lem_123 (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) {α β : ℕ} (h : β ≤ α) :
    (β : ℝ) * ∑ i ∈ Finset.range α, t ^ i ≤ α * ∑ i ∈ Finset.range β, t ^ i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Finset.sum_range_add]
  have ht : ∑ i ∈ Finset.range k, t ^ (β + i) ≤ k * t ^ β := by
    simpa using Finset.sum_le_card_nsmul (Finset.range k) (fun i => t ^ (β + i)) (t ^ β)
      fun i _ => pow_le_pow_of_le_one h0 h1 (Nat.le_add_right β i)
  have hg := finset_sum_le_lem_75 t h0 h1 β
  have e1 := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) β)
  have e2 := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) k)
  push_cast
  nlinarith
theorem aux_le_lem_8549 (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) {α β : ℕ} (h : β ≤ α) :
    (β : ℝ) * (1 - t ^ α) ≤ α * (1 - t ^ β) := by
  rw [← geom_sum_mul_neg t α, ← geom_sum_mul_neg t β]
  have := mul_le_mul_of_nonneg_right (finset_sum_le_lem_123 t h0 h1 h) (sub_nonneg.2 h1)
  nlinarith
theorem aux_le_lem_2034 (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (α β : ℕ) :
    (β : ℝ) * t ^ β * (1 - t ^ α) ≤ α * (1 - t ^ β) := by
  rw [← geom_sum_mul_neg t α, ← geom_sum_mul_neg t β]
  have hS : 0 ≤ ∑ i ∈ Finset.range β, t ^ i :=
    Finset.sum_nonneg fun i _ => pow_nonneg h0 i
  have key := mul_le_mul (finset_sum_le_lem_75 t h0 h1 β) (finset_sum_le_lem t h0 h1 α)
    (Finset.sum_nonneg fun i _ => pow_nonneg h0 i) hS
  have := mul_le_mul_of_nonneg_right key (sub_nonneg.2 h1)
  nlinarith
theorem aux_eq_lem_280 {x : ℝ≥0∞} (hx : x < 1) {k : ℕ} (hk : 0 < k) :
    (1 - x ^ k)⁻¹ = ENNReal.ofReal ((1 - x.toReal ^ k)⁻¹) := by
  have aux_sym_9449 : 0 ≤ x.toReal := ENNReal.toReal_nonneg
  have aux_sym_799 : x.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal (ne_top_of_lt hx) ENNReal.one_ne_top).2 hx
  have aux_sym_6640 : x.toReal ^ k < 1 := pow_lt_one₀ aux_sym_9449 aux_sym_799 hk.ne'
  rw [ENNReal.ofReal_inv_of_pos (by linarith), ENNReal.ofReal_sub _ (pow_nonneg aux_sym_9449 k),
    ENNReal.ofReal_one, ENNReal.ofReal_pow aux_sym_9449, ENNReal.ofReal_toReal (ne_top_of_lt hx)]
theorem aux_lem_486 {x : ℝ≥0∞} (hx : x < 1) (k : ℕ) : x ^ k = ENNReal.ofReal (x.toReal ^ k) := by
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ne_top_of_lt hx)]
theorem lt_of_ennreal_nnreal_lem_2 {x : ℝ≥0∞} (hx : x < 1) : x.toReal < 1 := by
  simpa using (ENNReal.toReal_lt_toReal (ne_top_of_lt hx) ENNReal.one_ne_top).2 hx
end AuxStruct92
open AuxStruct92

theorem sum_prod_eq_of_ennreal_lem {ι : Type*} [Fintype ι] (r : ι → ℝ≥0∞) :
    ∑' a : ι → ℕ, ∏ v, r v ^ a v = ∏ v, (1 - r v)⁻¹ := by
  let e := Fintype.equivFin ι
  have h := sum_prod_eq_of_ennreal_lem_2 (Fintype.card ι) fun v => r (e.symm v)
  rw [Equiv.prod_comp e.symm fun v => (1 - r v)⁻¹] at h
  rw [← h, ← (e.arrowCongr (Equiv.refl ℕ)).tsum_eq]
  exact tsum_congr fun b => (Equiv.prod_comp e.symm fun v => r v ^ b v).symm
theorem prod_of_ennreal_nnreal_lem {n m : ℕ} (x : ℝ≥0∞) (w : V n → ℕ) :
    aux_sym_127 (m := m) x w (fun _ => True) =
      ∏ v : Fin n × Fin (m + 1), (1 - x ^ w (v.1, v.2.val))⁻¹ := by
  rw [← sum_prod_eq_of_ennreal_lem fun v : Fin n × Fin (m + 1) => x ^ w (v.1, v.2.val)]
  simp only [aux_sym_127, ↓reduceIte]
  refine tsum_congr fun a => ?_
  rw [aux_sym_87.wt, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, mul_comm]
theorem ennreal_nnreal_le_lem_4 {x : ℝ≥0∞} (hx : x < 1) {α β : ℕ} (hβ : 0 < β) (h : β ≤ α) :
    (β : ℝ≥0∞) * (1 - x ^ β)⁻¹ ≤ α * (1 - x ^ α)⁻¹ := by
  have hα : 0 < α := lt_of_lt_of_le hβ h
  have aux_sym_9449 : 0 ≤ x.toReal := ENNReal.toReal_nonneg
  have aux_sym_799 := lt_of_ennreal_nnreal_lem_2 hx
  rw [aux_eq_lem_280 hx hβ, aux_eq_lem_280 hx hα, ← ENNReal.ofReal_natCast β, ← ENNReal.ofReal_natCast α,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hb : 0 < 1 - x.toReal ^ β := sub_pos.2 (pow_lt_one₀ aux_sym_9449 aux_sym_799 hβ.ne')
  have ha : 0 < 1 - x.toReal ^ α := sub_pos.2 (pow_lt_one₀ aux_sym_9449 aux_sym_799 hα.ne')
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hb ha]
  exact aux_le_lem_8549 _ aux_sym_9449 aux_sym_799.le h
theorem ennreal_nnreal_le_lem_22 {x : ℝ≥0∞} (hx : x < 1) {α β : ℕ} (hα : 0 < α) (hβ : 0 < β) :
    (β : ℝ≥0∞) * x ^ β * (1 - x ^ β)⁻¹ ≤ α * (1 - x ^ α)⁻¹ := by
  have aux_sym_9449 : 0 ≤ x.toReal := ENNReal.toReal_nonneg
  have aux_sym_799 := lt_of_ennreal_nnreal_lem_2 hx
  rw [aux_eq_lem_280 hx hβ, aux_eq_lem_280 hx hα, aux_lem_486 hx β, ← ENNReal.ofReal_natCast β,
    ← ENNReal.ofReal_natCast α, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (p := (β : ℝ) * x.toReal ^ β) (by positivity),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hb : 0 < 1 - x.toReal ^ β := sub_pos.2 (pow_lt_one₀ aux_sym_9449 aux_sym_799 hβ.ne')
  have ha : 0 < 1 - x.toReal ^ α := sub_pos.2 (pow_lt_one₀ aux_sym_9449 aux_sym_799 hα.ne')
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hb ha]
  exact aux_le_lem_2034 _ aux_sym_9449 aux_sym_799.le α β

private theorem aux_lem_14003 {n m : ℕ} (w w' : V n → ℕ) (a : aux_sym_87 n m) :
    a.wt (fun v => w v + w' v) = a.wt w + a.wt w' := by
  simp only [aux_sym_87.wt, mul_add, Finset.sum_add_distrib]

private theorem le_of_ennreal_nnreal_lem_18 {c c' u f g s P P' : ℝ≥0∞} (h1 : c' * u * f ≤ c * g)
    (h2 : c * s * P' ≤ P) : c' * (s * u) * (P' * f) ≤ P * g :=
  calc _ = c' * u * f * (s * P') := by ring
    _ ≤ c * g * (s * P') := mul_le_mul_left h1 _
    _ = g * (c * s * P') := by ring
    _ ≤ g * P := mul_le_mul_right h2 _
    _ = _ := mul_comm _ _

private theorem ennreal_nnreal_le_lem_23 {p : ℕ} (hp : 0 < p) {x : ℝ≥0∞} (hx : x < 1) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ≥0∞) * x ^ (∑ j ∈ Finset.range k, ((j + 1) * p ^ j + p ^ j)) *
        ∏ j ∈ Finset.range k, (1 - x ^ ((j + 1) * p ^ j + p ^ j))⁻¹ ≤
      ∏ j ∈ Finset.range k, (1 - x ^ ((j + 1) * p ^ j))⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hu : x ^ p ^ k < 1 := pow_lt_one₀ zero_le hx (pow_pos hp k).ne'
    have hg := ennreal_nnreal_le_lem_22 hu (α := k + 1) (β := k + 2) (by omega) (by omega)
    rw [← pow_mul, ← pow_mul] at hg
    have e1 : (k + 1) * p ^ k + p ^ k = p ^ k * (k + 2) := by ring
    have e2 : (k + 1) * p ^ k = p ^ k * (k + 1) := by ring
    rw [Finset.sum_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, e1, e2, pow_add]
    exact le_of_ennreal_nnreal_lem_18 hg ih

private theorem aux_sym_4168 {c s P P' : ℝ≥0∞} (hs : 2⁻¹ ≤ s) (h : c * s * P' ≤ P) :
    c * P' ≤ 2 * P :=
  calc c * P' = 2 * (2⁻¹ * (c * P')) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2 * (s * (c * P')) := mul_le_mul_right (mul_le_mul_left hs _) _
    _ = 2 * (c * s * P') := by ring
    _ ≤ 2 * P := mul_le_mul_right h _

theorem ennreal_nnreal_le_lem_14 {n m p T l : ℕ} (hp : 0 < p) {x : ℝ≥0∞} (hx : x ^ T = 2⁻¹)
    (hT : (m + 1) * (m + 2) * p ^ m ≤ T) (i : Fin n) :
    ((m + 2 : ℕ) : ℝ≥0∞) * aux_sym_127 (m := m) x (aux_sym_6277 p) (fun a => a.wt (aux_sym_6729 p i) < l * T) ≤
      2 * 2 ^ l * aux_sym_127 (n := n) (m := m) x (aux_sym_6277 p) (fun _ => True) := by
  classical
  have hx1 : x < 1 := by
    by_contra h
    have h' := one_le_pow₀ (n := T) (not_lt.1 h)
    rw [hx] at h'
    exact absurd h' (not_le.2 (ENNReal.inv_lt_one.2 ENNReal.one_lt_two))
  have hA : aux_sym_127 (m := m) x (aux_sym_6277 p) (fun a => a.wt (aux_sym_6729 p i) < l * T) ≤
      2 ^ l * aux_sym_127 (m := m) x (fun v => aux_sym_6277 p v + aux_sym_6729 p i v) (fun _ => True) := by
    simp only [aux_sym_127, ↓reduceIte]
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun a => ?_
    split_ifs with h
    · rw [aux_lem_14003, pow_add]
      have h1 : 1 ≤ 2 ^ l * x ^ a.wt (aux_sym_6729 p i) :=
        calc (1 : ℝ≥0∞) = 2 ^ l * x ^ (l * T) := by
              rw [mul_comm l T, pow_mul, hx, ← mul_pow,
                ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
          _ ≤ 2 ^ l * x ^ a.wt (aux_sym_6729 p i) :=
              mul_le_mul_right (pow_le_pow_of_le_one zero_le hx1.le h.le) _
      calc x ^ a.wt (aux_sym_6277 p) = x ^ a.wt (aux_sym_6277 p) * 1 := (mul_one _).symm
        _ ≤ x ^ a.wt (aux_sym_6277 p) * (2 ^ l * x ^ a.wt (aux_sym_6729 p i)) := mul_le_mul_right h1 _
        _ = _ := by ring
    · exact zero_le
  have hS : ∑ j ∈ Finset.range (m + 1), ((j + 1) * p ^ j + p ^ j) ≤ T := by
    refine le_trans ?_ hT
    have := Finset.sum_le_card_nsmul (Finset.range (m + 1)) (fun j => (j + 1) * p ^ j + p ^ j)
      ((m + 2) * p ^ m) fun j hj => by
        have hj' : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        calc (j + 1) * p ^ j + p ^ j = (j + 2) * p ^ j := by ring
          _ ≤ (m + 2) * p ^ m := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hp hj')
    simpa [mul_assoc] using this
  have hxS : (2 : ℝ≥0∞)⁻¹ ≤ x ^ (∑ j ∈ Finset.range (m + 1), ((j + 1) * p ^ j + p ^ j)) :=
    hx ▸ pow_le_pow_of_le_one zero_le hx1.le hS
  have hc : ((m + 2 : ℕ) : ℝ≥0∞) * _ * _ ≤ _ := ennreal_nnreal_le_lem_23 hp hx1 (m + 1)
  simp only [Finset.prod_range] at hc
  have key : ∀ F' F : Fin n → ℝ≥0∞, (∀ k, k ≠ i → F' k = F k) →
      ((m + 2 : ℕ) : ℝ≥0∞) * F' i ≤ 2 * F i →
      ((m + 2 : ℕ) : ℝ≥0∞) * ∏ k, F' k ≤ 2 * ∏ k, F k := by
    intro F' F h1 h2
    have hc' : ∏ k ∈ ({i}ᶜ : Finset (Fin n)), F' k = ∏ k ∈ {i}ᶜ, F k :=
      Finset.prod_congr rfl fun k hk => h1 k (by simpa using hk)
    rw [Fintype.prod_eq_mul_prod_compl i F', Fintype.prod_eq_mul_prod_compl i F, hc',
      ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_left h2 _
  have hB : ((m + 2 : ℕ) : ℝ≥0∞) *
      aux_sym_127 (m := m) x (fun v => aux_sym_6277 p v + aux_sym_6729 p i v) (fun _ => True) ≤
      2 * aux_sym_127 (n := n) (m := m) x (aux_sym_6277 p) (fun _ => True) := by
    rw [prod_of_ennreal_nnreal_lem, prod_of_ennreal_nnreal_lem, Fintype.prod_prod_type, Fintype.prod_prod_type]
    refine key _ _ (fun k hk => Finset.prod_congr rfl fun j _ => ?_) ?_
    · simp [aux_sym_6729, hk]
    · simpa [aux_sym_6277, aux_sym_6729] using aux_sym_4168 hxS hc
  calc ((m + 2 : ℕ) : ℝ≥0∞) * aux_sym_127 (m := m) x (aux_sym_6277 p) (fun a => a.wt (aux_sym_6729 p i) < l * T)
      ≤ ((m + 2 : ℕ) : ℝ≥0∞) *
          (2 ^ l * aux_sym_127 (m := m) x (fun v => aux_sym_6277 p v + aux_sym_6729 p i v) (fun _ => True)) :=
        mul_le_mul_right hA _
    _ = 2 ^ l * (((m + 2 : ℕ) : ℝ≥0∞) *
          aux_sym_127 (m := m) x (fun v => aux_sym_6277 p v + aux_sym_6729 p i v) (fun _ => True)) := by ring
    _ ≤ 2 ^ l * (2 * aux_sym_127 (n := n) (m := m) x (aux_sym_6277 p) (fun _ => True)) := mul_le_mul_right hB _
    _ = _ := by ring
end aux_sym_6310
