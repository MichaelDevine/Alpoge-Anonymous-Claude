module
public import Proofs.WittVector.WittMvpolyFinrank

@[expose] public section

noncomputable section
open scoped ENNReal

namespace aux_sym_5167.aux_sym_10678.AuxNs27.AuxNs2867


def aux_decl_297 {α : Type} (A : Set α) : ℝ≥0∞ := ∑' a, A.indicator 1 a

theorem ennreal_nnreal_le_lem_21 {α : Type} (A : Set α) : (A.ncard : ℝ≥0∞) ≤ aux_decl_297 A := by
  classical
  rcases A.finite_or_infinite with hA | hA
  · rw [Set.ncard_eq_toFinset_card A hA, aux_decl_297]
    calc ((hA.toFinset.card : ℕ) : ℝ≥0∞) = ∑ a ∈ hA.toFinset, A.indicator 1 a := by
          rw [Finset.sum_congr rfl fun a ha => Set.indicator_of_mem (hA.mem_toFinset.1 ha) _]
          simp
      _ ≤ ∑' a, A.indicator 1 a := ENNReal.sum_le_tsum _
  · rw [hA.ncard]
    simp

theorem ennreal_nnreal_eq_lem_2 {α : Type} {A : Set α} (hA : A.Finite) : (A.ncard : ℝ≥0∞) = aux_decl_297 A := by
  classical
  rw [Set.ncard_eq_toFinset_card A hA, aux_decl_297,
    tsum_eq_sum (s := hA.toFinset) fun a ha => Set.indicator_of_notMem (by simpa using ha) _,
    Finset.sum_congr rfl fun a ha => Set.indicator_of_mem (hA.mem_toFinset.1 ha) _]
  simp

theorem aux_lem_254 {α : Type} {A B : Set α} (h : A ⊆ B) : aux_decl_297 A ≤ aux_decl_297 B :=
  ENNReal.tsum_le_tsum fun a => Set.indicator_le_indicator_of_subset h (fun _ => zero_le) a

theorem ennreal_nnreal_le_lem {α : Type} (F : α → ℕ) : ((∑ᶠ a, F a : ℕ) : ℝ≥0∞) ≤ ∑' a, (F a : ℝ≥0∞) := by
  by_cases h : (Function.support F).Finite
  · rw [finsum_eq_sum F h]
    push_cast
    exact ENNReal.sum_le_tsum _
  · rw [finsum_of_infinite_support h]
    simp

theorem sum_le_of_ennreal_nnreal_lem_4 (r : ℝ≥0∞) (k : ℕ) :
    ∑' n, (if k ≤ n then r ^ n else 0) = r ^ k * (1 - r)⁻¹ := by
  rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left,
    ← (add_right_injective k).tsum_eq (f := fun n => if k ≤ n then r ^ n else 0)]
  · simp [pow_add]
  · intro n hn
    by_cases h : k ≤ n
    · exact ⟨n - k, by simp only; omega⟩
    · simp [h] at hn

theorem sum_eq_of_ennreal_nnreal_lem_14 (h : ℕ → ℝ≥0∞) : ∑' y, h (y / 4) = 4 * ∑' k, h k := by
  rw [← (Nat.divModEquiv 4).symm.tsum_eq]
  have key : ∀ c : ℕ × Fin 4, (Nat.divModEquiv 4).symm c / 4 = c.1 := by
    rintro ⟨k, r⟩
    simp [Nat.divModEquiv] <;> omega
  simp only [key]
  refine (ENNReal.tsum_prod (f := fun a (_ : Fin 4) => h a)).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem ennreal_nnreal_le_lem_17 (k : ℕ) :
    ∑' y, (if k ≤ y / 4 then (2⁻¹ : ℝ≥0∞) ^ (y / 4) else 0) = 8 * 2⁻¹ ^ k := by
  rw [sum_eq_of_ennreal_nnreal_lem_14 (fun n => if k ≤ n then (2⁻¹ : ℝ≥0∞) ^ n else 0), sum_le_of_ennreal_nnreal_lem_4,
    ENNReal.one_sub_inv_two, inv_inv]
  ring

theorem ennreal_nnreal_le_lem_19 : ∑' n : ℤ, (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2) ≤ 8 := by
  let φ : ℤ → ℕ := fun n => 2 * n.natAbs + if n < 0 then 1 else 0
  have hφ : Function.Injective φ := by
    intro a b hab
    simp only [φ] at hab
    have h1 : a.natAbs = b.natAbs := by split_ifs at hab <;> omega
    rcases Int.natAbs_eq_natAbs_iff.1 h1 with h | h
    · exact h
    · split_ifs at hab <;> omega
  have aux_sym_2075 : ∀ n, φ n / 4 = n.natAbs / 2 := by
    intro n
    simp only [φ]
    split_ifs <;> omega
  calc ∑' n : ℤ, (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2) = ∑' n : ℤ, (fun k => (2⁻¹ : ℝ≥0∞) ^ (k / 4)) (φ n) := by
        simp only [aux_sym_2075]
    _ ≤ ∑' k, (2⁻¹ : ℝ≥0∞) ^ (k / 4) := ENNReal.tsum_comp_le_tsum_of_injective hφ (fun k => (2⁻¹ : ℝ≥0∞) ^ (k / 4))
    _ = 8 := by
        have := ennreal_nnreal_le_lem_17 0
        simpa using this

theorem sum_prod_eq_lem_19 (g : ℤ → ℝ≥0∞) : ∀ s : ℕ, ∑' e : Fin s → ℤ, ∏ i, g (e i) = (∑' n, g n) ^ s
  | 0 => by simp
  | s + 1 => by
    rw [← (Fin.consEquiv fun _ => ℤ).tsum_eq]
    refine (ENNReal.tsum_prod (f := fun a b => ∏ i, g ((Fin.consEquiv fun _ => ℤ) (a, b) i))).trans ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, sum_prod_eq_lem_19 g s, pow_succ]
    try ring

theorem aux_le_lem_9765 {a s : ℕ} (ha : 0 < a) (hs : 0 < s) (y : ℕ) :
    y ^ s ≤ (a * s) ^ s * 2 ^ (y / a) := by
  have aux_sym_6640 : y ≤ a * s * 2 ^ (y / (a * s)) :=
    (Nat.lt_mul_div_succ y (Nat.mul_pos ha hs)).le.trans (Nat.mul_le_mul_left _ Nat.lt_two_pow_self)
  have aux_sym_969 : y / (a * s) * s ≤ y / a := by
    rw [Nat.le_div_iff_mul_le ha]
    calc y / (a * s) * s * a = y / (a * s) * (a * s) := by ring
      _ ≤ y := Nat.div_mul_le_self y (a * s)
  calc y ^ s ≤ (a * s * 2 ^ (y / (a * s))) ^ s := Nat.pow_le_pow_left aux_sym_6640 s
    _ = (a * s) ^ s * 2 ^ (y / (a * s) * s) := by rw [mul_pow, ← pow_mul]
    _ ≤ (a * s) ^ s * 2 ^ (y / a) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos aux_sym_969)

theorem le_of_ennreal_nnreal_lem_13 {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) : a * c ≤ b * c := by gcongr

theorem le_of_ennreal_lem_4 {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) : c * a ≤ c * b := by gcongr

theorem ennreal_nnreal_eq_lem_11 (n : ℕ) : (2⁻¹ : ℝ≥0∞) ^ n * 2 ^ n = 1 := by
  rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]

theorem ennreal_nnreal_eq_lem_8 (c n t : ℕ) :
    (c : ℝ≥0∞) * 2⁻¹ ^ n = ((c * 2 ^ t : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (t + n) := by
  push_cast
  rw [pow_add, mul_assoc, ← mul_assoc ((2 : ℝ≥0∞) ^ t), mul_comm ((2 : ℝ≥0∞) ^ t), ennreal_nnreal_eq_lem_11,
    one_mul]

theorem ennreal_nnreal_le_lem_39 {a b k j : ℕ} (h : a * 2 ^ j ≤ b * 2 ^ k) :
    (a : ℝ≥0∞) * 2⁻¹ ^ k ≤ b * 2⁻¹ ^ j := by
  rw [ennreal_nnreal_eq_lem_8 a k j, ennreal_nnreal_eq_lem_8 b j k, add_comm k j]
  gcongr

theorem le_of_ennreal_nnreal_lem_2 {a b k j : ℕ} (h : (a : ℝ≥0∞) * 2⁻¹ ^ k ≤ b * 2⁻¹ ^ j) :
    a * 2 ^ j ≤ b * 2 ^ k := by
  rw [ennreal_nnreal_eq_lem_8 a k j, ennreal_nnreal_eq_lem_8 b j k, add_comm k j] at h
  have h2 := le_of_ennreal_nnreal_lem_13 h (2 ^ (j + k))
  rw [mul_assoc, mul_assoc, ennreal_nnreal_eq_lem_11, mul_one, mul_one] at h2
  exact_mod_cast h2

theorem le_of_ennreal_nnreal_lem_14 {a c : ℝ≥0∞} {k : ℕ} (h : 2 ^ k * a ≤ c) : a ≤ c * 2⁻¹ ^ k :=
  calc a = 2⁻¹ ^ k * (2 ^ k * a) := by rw [← mul_assoc, ennreal_nnreal_eq_lem_11, one_mul]
    _ ≤ 2⁻¹ ^ k * c := by gcongr
    _ = c * 2⁻¹ ^ k := mul_comm _ _

theorem le_of_ennreal_nnreal_lem_16 {a : ℝ≥0∞} (ha : a ≤ 1) {i j : ℕ} (h : i ≤ j) : a ^ j ≤ a ^ i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  calc a ^ i * a ^ k ≤ a ^ i * 1 := by gcongr; exact pow_le_one₀ (zero_le) ha
    _ = a ^ i := mul_one _

theorem aux_le_lem_5829 : ∀ s : ℕ, s * 5 ^ s ≤ 5 * 6 ^ s
  | 0 => by norm_num
  | k + 1 => by
    have ih := aux_le_lem_5829 k
    have h5 : 5 ^ k ≤ 6 ^ k := Nat.pow_le_pow_left (by norm_num) k
    rw [pow_succ, pow_succ]
    nlinarith

theorem aux_le_lem_7862 (s : ℕ) : 2 * (112 * s + 4 * s * 8 ^ s) * 208 ^ s ≤ 100 * 2000 ^ s := by
  have ha : 224 * s * 208 ^ s ≤ 50 * 2000 ^ s := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
    have h1 : 1 + k ≤ 2 ^ (1 + k) := Nat.lt_two_pow_self.le
    have h2 : 416 ^ k ≤ 2000 ^ k := Nat.pow_le_pow_left (by norm_num) k
    calc 224 * (1 + k) * 208 ^ (1 + k) ≤ 224 * 2 ^ (1 + k) * 208 ^ (1 + k) := by gcongr
      _ = 224 * 416 * 416 ^ k := by rw [mul_assoc, ← mul_pow, pow_add]; ring
      _ ≤ 224 * 416 * 2000 ^ k := by gcongr
      _ ≤ 50 * 2000 ^ (1 + k) := by rw [pow_add, pow_one]; omega
  have hb : 8 * s * 8 ^ s * 208 ^ s ≤ 50 * 2000 ^ s := by
    have h1 : s * 1664 ^ s * 5 ^ s ≤ 5 * 2000 ^ s * 5 ^ s := by
      calc s * 1664 ^ s * 5 ^ s = s * 5 ^ s * 1664 ^ s := by ring
        _ ≤ 5 * 6 ^ s * 1664 ^ s := Nat.mul_le_mul_right _ (aux_le_lem_5829 s)
        _ = 5 * 9984 ^ s := by rw [mul_assoc, ← mul_pow]; norm_num
        _ ≤ 5 * 10000 ^ s := by gcongr; norm_num
        _ = 5 * 2000 ^ s * 5 ^ s := by rw [mul_assoc, ← mul_pow]; norm_num
    have h2 := Nat.le_of_mul_le_mul_right h1 (by positivity)
    calc 8 * s * 8 ^ s * 208 ^ s = 8 * (s * 1664 ^ s) := by
          rw [show (1664 : ℕ) = 8 * 208 by norm_num, mul_pow]; ring
      _ ≤ 8 * (5 * 2000 ^ s) := by gcongr
      _ ≤ 50 * 2000 ^ s := by omega
  nlinarith

theorem lt_of_ennreal_nnreal_lem_6 {x Q a b : ℝ≥0∞} (L R : ℕ → ℕ) (h_step_17208 : Q ≠ 0) (h_step_40429 : Q ≠ ⊤)
    (hL : ∑' w, x ^ w * (L w : ℝ≥0∞) ≤ a * Q) (hR : b * Q ≤ ∑' w, x ^ w * (R w : ℝ≥0∞)) (hab : a < b) :
    ∃ w, L w < R w := by
  by_contra h
  push_neg at h
  have h1 : b * Q ≤ a * Q :=
    hR.trans ((ENNReal.tsum_le_tsum fun w => le_of_ennreal_lem_4 (Nat.cast_le.2 (h w)) _).trans hL)
  have h2 : b ≤ a := by
    have h3 := le_of_ennreal_nnreal_lem_13 h1 Q⁻¹
    rwa [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel h_step_17208 h_step_40429, mul_one, mul_one] at h3
  exact absurd hab (not_lt.2 h2)

theorem ennreal_nnreal_le_lem_5 {x β γ : ℝ≥0∞} {n₀ : ℕ} {B C : ℕ → ℕ} (hB : ∑' w, x ^ w * (B w : ℝ≥0∞) ≤ β)
    (hC : ∑' w, x ^ w * (C w : ℝ≥0∞) ≤ γ) : ∑' w, x ^ w * ((n₀ * (B w + C w) : ℕ) : ℝ≥0∞) ≤ n₀ * (β + γ) := by
  calc ∑' w, x ^ w * ((n₀ * (B w + C w) : ℕ) : ℝ≥0∞)
        = n₀ * (∑' w, x ^ w * (B w : ℝ≥0∞) + ∑' w, x ^ w * (C w : ℝ≥0∞)) := by
        rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun w => ?_
        push_cast
        ring
    _ ≤ n₀ * (β + γ) := by gcongr

theorem ennreal_nnreal_le_lem_12 {α : Type} {x β : ℝ≥0∞} (S : ℕ → Set α) (hfin : ∀ w, (S w).Finite) (T s : ℕ)
    (hS : β ≤ ∑' w, x ^ w * aux_decl_297 (S w)) :
    ((T ^ s : ℕ) : ℝ≥0∞) * β ≤ ∑' w, x ^ w * (((S w).ncard * (T + 1) ^ s : ℕ) : ℝ≥0∞) := by
  calc ((T ^ s : ℕ) : ℝ≥0∞) * β ≤ ((T ^ s : ℕ) : ℝ≥0∞) * ∑' w, x ^ w * aux_decl_297 (S w) := by gcongr
    _ = ∑' w, x ^ w * (aux_decl_297 (S w) * ((T ^ s : ℕ) : ℝ≥0∞)) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun w => ?_
        ring
    _ ≤ ∑' w, x ^ w * (((S w).ncard * (T + 1) ^ s : ℕ) : ℝ≥0∞) := by
        refine ENNReal.tsum_le_tsum fun w => ?_
        rw [Nat.cast_mul, ennreal_nnreal_eq_lem_2 (hfin w)]
        gcongr
        exact Nat.le_succ T

theorem aux_le_lem_2947 {s g n₀ c' : ℕ} (hs : 0 < s) (hg : 0 < g) (hn₀ : 0 < n₀)
    (hc' : 100 * n₀ * (2000 * g * s ^ 3) ^ s < 2 ^ c') :
    n₀ * ((112 * s + 4 * s * 8 ^ s) * (208 * g * s ^ 3) ^ s) * 2 < 2 ^ c' ∧ 14 * s ≤ 2 ^ (2 * c') := by
  refine ⟨?_, ?_⟩
  · have e1 : (208 * g * s ^ 3) ^ s = 208 ^ s * (g * s ^ 3) ^ s := by rw [mul_assoc, mul_pow]
    have e2 : (2000 * g * s ^ 3) ^ s = 2000 ^ s * (g * s ^ 3) ^ s := by rw [mul_assoc, mul_pow]
    rw [e2] at hc'
    rw [e1]
    calc n₀ * ((112 * s + 4 * s * 8 ^ s) * (208 ^ s * (g * s ^ 3) ^ s)) * 2
          = n₀ * (g * s ^ 3) ^ s * (2 * (112 * s + 4 * s * 8 ^ s) * 208 ^ s) := by ring
      _ ≤ n₀ * (g * s ^ 3) ^ s * (100 * 2000 ^ s) := Nat.mul_le_mul_left _ (aux_le_lem_7862 s)
      _ = 100 * n₀ * (2000 ^ s * (g * s ^ 3) ^ s) := by ring
      _ < 2 ^ c' := hc'
  · have h1 : 2000 * g * s ^ 3 ≤ (2000 * g * s ^ 3) ^ s := Nat.le_self_pow hs.ne' _
    have h2 : s ≤ s ^ 3 := Nat.le_self_pow (by norm_num) s
    have h3 : 2 ^ c' ≤ 2 ^ (2 * c') := Nat.pow_le_pow_right two_pos (by omega)
    calc 14 * s ≤ 2000 * g * s ^ 3 := by nlinarith
      _ ≤ (2000 * g * s ^ 3) ^ s := h1
      _ ≤ 100 * n₀ * (2000 * g * s ^ 3) ^ s := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 2 ^ c' := hc'.le
      _ ≤ 2 ^ (2 * c') := h3

end aux_sym_5167.aux_sym_10678.AuxNs27.AuxNs2867
