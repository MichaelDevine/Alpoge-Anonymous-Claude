import Proofs.Valuation.ValuationDerivationAlgHomEq6

noncomputable section
namespace aux_sym_5167.AuxNs1603
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.aux_sym_6426

variable {K F : Type} [Field K] [Field F] [Algebra K F] (E : Derivation K F F) (u θ η : Fin 4 → F) (δ : F → F)
def aux_sym_2701 (i j : Fin 4) : F := aux_sym_165 E (u i) - aux_sym_165 E (u j)
def aux_sym_6886 (i j : Fin 4) : F := aux_sym_2701 E u i j - (θ i - θ j)
def aux_sym_157 (i : Fin 4) : F := -u i / u 3
def aux_decl_181 : F := aux_sym_2701 E u 0 3 - aux_sym_2701 E u 1 3 + aux_sym_2701 E u 2 3
def aux_sym_1028 (x y : F) : F := x * E y - y * E x
def aux_sym_4711 (i j : Fin 4) : F := η i - η j + δ (aux_sym_6886 E u θ i j)
def aux_sym_10006 : F := aux_sym_1028 E (aux_sym_2701 E u 1 3) (aux_sym_2701 E u 2 3)
def AuxStruct291 : F := δ (aux_decl_181 E u) * aux_sym_10006 E u - aux_sym_4711 E u θ η δ 1 3 * aux_sym_1028 E (aux_decl_181 E u) (aux_sym_2701 E u 2 3) +
  aux_sym_4711 E u θ η δ 2 3 * aux_sym_1028 E (aux_decl_181 E u) (aux_sym_2701 E u 1 3)
def aux_sym_9659 : F := aux_sym_2701 E u 1 3 * aux_sym_4711 E u θ η δ 2 3 - aux_sym_2701 E u 2 3 * aux_sym_4711 E u θ η δ 1 3
def aux_sym_7019 (i : Fin 4) : F := δ (aux_sym_157 u i) / aux_sym_157 u i - aux_sym_9659 E u θ η δ / aux_sym_10006 E u * aux_sym_2701 E u i 3
def aux_sym_5372 : F := AuxStruct291 E u θ η δ + aux_sym_10006 E u * aux_decl_181 E u * aux_sym_7019 E u θ η δ 0 / 7
def aux_sym_2033 : F := δ (aux_sym_157 u 0) / aux_sym_157 u 0 * aux_sym_2701 E u 1 3 - δ (aux_sym_157 u 1) / aux_sym_157 u 1 * aux_sym_2701 E u 0 3
def aux_sym_1443 : F := aux_sym_1028 E (aux_sym_2701 E u 1 3) (aux_sym_2701 E u 0 3) + aux_sym_2701 E u 0 3 * aux_sym_2701 E u 1 3 * (aux_sym_2701 E u 0 3 - aux_sym_2701 E u 1 3)
def aux_sym_1100 : F := aux_sym_1443 E u - 6 / 7 * aux_sym_2701 E u 1 3 * aux_sym_6886 E u θ 0 3 ^ 2
def aux_sym_2275 : F := aux_sym_157 u 0 * aux_sym_157 u 1 / aux_sym_157 u 2 ^ 3
def aux_sym_130 {α : Type} (m : Fin 4) (x : Fin 4 → α) : Fin 4 → α :=
  ![x, ![x 1, x 0, x 3, x 2], ![x 2, x 3, x 0, x 1], ![x 3, x 2, x 1, x 0]] m
structure AuxStruct54 : Prop where
  sum : u 0 + u 1 + u 2 + u 3 = 0
  ne : ∀ i, u i ≠ 0
  aux_sym_5344 : θ 0 + θ 2 = θ 1 + θ 3
  aux_sym_4369 : η 0 + η 2 = η 1 + η 3
  aux_sym_2745 : ∀ i, E (θ i) = 0
variable {E u θ η δ} {w : Valuation F Γ}
theorem aux_decl_324 {P : Fin 4 → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) (i : Fin 4) : P i := by
  fin_cases i
  exacts [a, b, c, d]
theorem aux_lem_9400 {α : Type} {P : α → Prop} {x : Fin 4 → α} (h : ∀ i, P (x i)) : ∀ m i, P (aux_sym_130 m x i) :=
  aux_decl_324 h (aux_decl_324 (h 1) (h 0) (h 3) (h 2)) (aux_decl_324 (h 2) (h 3) (h 0) (h 1)) (aux_decl_324 (h 3) (h 2) (h 1) (h 0))
theorem aux_sym_9750 {α : Type} (x : Fin 4 → α) (m i : Fin 4) : aux_sym_130 m x i = x (aux_sym_130 m id i) := by
  fin_cases m <;> fin_cases i <;> rfl
theorem aux_ne_lem_244 : ∀ m i j : Fin 4, i ≠ j → aux_sym_130 m id i ≠ aux_sym_130 m id j := by decide
theorem aux_eq_lem_4693 : ∀ m : Fin 4, aux_sym_130 m id 0 = m := by decide
namespace AuxStruct54
variable (h : AuxStruct54 E u θ η)
include h
theorem aux_sym_130 (m : Fin 4) : AuxStruct54 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) := by
  refine ⟨?_, aux_lem_9400 (P := (· ≠ 0)) h.ne m, ?_, ?_, aux_lem_9400 (P := fun x => E x = 0) h.aux_sym_2745 m⟩ <;> fin_cases m <;>
    simp [AuxNs1603.aux_sym_130] <;>
    first | linear_combination h.sum | linear_combination h.aux_sym_5344 | linear_combination -h.aux_sym_5344 | linear_combination h.aux_sym_4369 | linear_combination -h.aux_sym_4369
theorem aux_sym_6713 (i : Fin 4) : aux_sym_157 u i ≠ 0 := div_ne_zero (neg_ne_zero.2 (h.ne i)) (h.ne 3)
theorem aux_sym_3928 (i : Fin 4) : aux_sym_165 E (aux_sym_157 u i) = aux_sym_2701 E u i 3 := by
  rw [aux_sym_157, aux_eq_lem_13914 (neg_ne_zero.2 (h.ne i)) (h.ne 3), map_neg, neg_div_neg_eq]; rfl
theorem aux_sym_4126 (i : Fin 4) : E (aux_sym_157 u i) = aux_sym_157 u i * aux_sym_2701 E u i 3 := by rw [← h.aux_sym_3928, aux_sym_165, mul_div_cancel₀ _ (h.aux_sym_6713 i)]
theorem aux_sym_8670 (i : Fin 4) : E (u i) = u i * aux_sym_165 E (u i) := by rw [aux_sym_165, mul_div_cancel₀ _ (h.ne i)]
theorem aux_sym_6612 : aux_sym_157 u 0 + aux_sym_157 u 1 + aux_sym_157 u 2 = 1 := by
  have := h.ne 3
  simp only [aux_sym_157]; field_simp; linear_combination -h.sum
theorem aux_decl_167 : aux_sym_157 u 0 * aux_sym_2701 E u 0 3 + aux_sym_157 u 1 * aux_sym_2701 E u 1 3 + aux_sym_157 u 2 * aux_sym_2701 E u 2 3 = 0 := by
  simpa only [map_add, h.aux_sym_4126, Derivation.map_one_eq_zero] using congrArg E h.aux_sym_6612
theorem aux_lem_50 : aux_sym_157 u 0 * (E (aux_sym_2701 E u 0 3) + aux_sym_2701 E u 0 3 ^ 2) + aux_sym_157 u 1 * (E (aux_sym_2701 E u 1 3) + aux_sym_2701 E u 1 3 ^ 2) +
    aux_sym_157 u 2 * (E (aux_sym_2701 E u 2 3) + aux_sym_2701 E u 2 3 ^ 2) = 0 := by
  have := congrArg E h.aux_decl_167
  simp only [map_add, Derivation.leibniz, smul_eq_mul, h.aux_sym_4126, map_zero] at this
  linear_combination this
theorem AuxNs4607 (i j : Fin 4) : E (aux_sym_6886 E u θ i j) = E (aux_sym_2701 E u i j) := by
  rw [aux_sym_6886, map_sub, map_sub E (θ i), h.aux_sym_2745, h.aux_sym_2745, sub_zero, sub_zero]
theorem aux_sym_1061 : aux_sym_6886 E u θ 0 3 = aux_decl_181 E u + aux_sym_6886 E u θ 1 3 - aux_sym_6886 E u θ 2 3 := by
  simp only [aux_sym_6886, aux_decl_181]; linear_combination -h.aux_sym_5344
theorem aux_eq_lem_3051 (m : Fin 4) : aux_sym_2275 (AuxNs1603.aux_sym_130 m u) * aux_sym_1443 E (AuxNs1603.aux_sym_130 m u) ^ 4 = aux_sym_2275 u * aux_sym_1443 E u ^ 4 := by
  have a1 := congrArg E h.sum
  simp only [map_add, h.aux_sym_8670, map_zero] at a1
  have a2 := congrArg E a1
  simp only [map_add, Derivation.leibniz, smul_eq_mul, h.aux_sym_8670, map_zero] at a2
  have key : ∀ i j : Fin 4, ∑ k, u k * ((aux_sym_165 E (u i) * (aux_sym_165 E (u j) ^ 2 + E (aux_sym_165 E (u j))) -
      aux_sym_165 E (u j) * (aux_sym_165 E (u i) ^ 2 + E (aux_sym_165 E (u i)))) + (aux_sym_165 E (u i) ^ 2 + E (aux_sym_165 E (u i)) -
      (aux_sym_165 E (u j) ^ 2 + E (aux_sym_165 E (u j)))) * aux_sym_165 E (u k) + (aux_sym_165 E (u j) - aux_sym_165 E (u i)) * (aux_sym_165 E (u k) ^ 2 + E (aux_sym_165 E (u k)))) = 0 :=
    fun i j => by
      rw [Fin.sum_univ_four]
      linear_combination (aux_sym_165 E (u i) * (aux_sym_165 E (u j) ^ 2 + E (aux_sym_165 E (u j))) -
        aux_sym_165 E (u j) * (aux_sym_165 E (u i) ^ 2 + E (aux_sym_165 E (u i)))) * h.sum + (aux_sym_165 E (u i) ^ 2 + E (aux_sym_165 E (u i)) -
        (aux_sym_165 E (u j) ^ 2 + E (aux_sym_165 E (u j)))) * a1 + (aux_sym_165 E (u j) - aux_sym_165 E (u i)) * a2
  simp only [Fin.sum_univ_four] at key
  have e : aux_sym_1443 E (AuxNs1603.aux_sym_130 m u) = AuxNs1603.aux_sym_130 m u 2 * aux_sym_1443 E u / u 2 := by
    rw [eq_div_iff (h.ne 2)]
    revert m
    refine aux_decl_324 ?_ ?_ ?_ ?_ <;> simp only [AuxNs1603.aux_sym_130, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, aux_sym_1443, aux_sym_1028, aux_sym_2701, map_sub]
    · ring
    · linear_combination key 0 1
    · linear_combination key 1 3
    · linear_combination -key 0 3
  have := h.ne 0; have := h.ne 1; have := h.ne 2; have := h.ne 3
  refine (congrArg (fun z => aux_sym_2275 (AuxNs1603.aux_sym_130 m u) * z ^ 4) e).trans ?_
  clear e
  revert m
  refine aux_decl_324 ?_ ?_ ?_ ?_ <;> simp only [AuxNs1603.aux_sym_130, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, aux_sym_2275, aux_sym_157] <;> field_simp
end AuxStruct54

theorem aux_sym_9322 (h : aux_sym_49 2 w δ) : δ 0 = 0 := by simpa using h.add 0 0
theorem aux_lem_22624 (h : aux_sym_49 2 w δ) {x y z : F} (a : w x ≤ w z) (b : w y ≤ w z) :
    ∃ r ∈ w.valuationSubring, δ (x + y) = δ x + δ y + 2 * z * r := by
  obtain ⟨r, hr, e⟩ := aux_lem_13051 (x := δ (x + y) - δ x - δ y) (y := 2 * z) ((h.add x y).trans (by
    rw [map_mul, Nat.cast_ofNat]; exact mul_le_mul' le_rfl (max_le a b)))
  exact ⟨r, hr, by linear_combination e⟩
theorem aux_lem_7426 (h : aux_sym_49 2 w δ) {x y z : F} (a : w x ≤ w z) (b : w y ≤ w z) :
    ∃ r ∈ w.valuationSubring, δ (x - y) = δ x - δ y + 2 * z * r := by
  obtain ⟨r, hr, e⟩ := aux_lem_22624 h (w.map_sub_le a b) b
  rw [sub_add_cancel] at e
  exact ⟨-r, neg_mem hr, by linear_combination -e⟩
theorem aux_lem_22092 (h : aux_sym_49 2 w δ) {y z : F} (b : w y ≤ w z) : ∃ r ∈ w.valuationSubring, δ (-y) = -δ y + 2 * z * r := by
  simpa [aux_sym_9322 h] using aux_lem_7426 h (x := 0) (by simp) b
theorem aux_lem_23233 (h : aux_sym_49 2 w δ) (x y : F) : ∃ r ∈ w.valuationSubring, δ (x * y) = x * δ y + y * δ x + 2 * (x * y) * r := by
  obtain ⟨r, hr, e⟩ := aux_lem_13051 (x := δ (x * y) - x * δ y - y * δ x) (y := 2 * (x * y)) ((h.mul x y).trans_eq (by
    rw [map_mul, map_mul, Nat.cast_ofNat]))
  exact ⟨r, hr, by linear_combination e⟩
theorem aux_lem_16503 (h2 : w 2 < 1) {x y : F} (a : w y = 1) (b : w (x - y) ≤ w 2) : w x = 1 :=
  (w.map_eq_of_sub_lt ((b.trans_lt h2).trans_eq a.symm)).trans a

variable (E u θ η w) in
structure aux_sym_3628 (x : F) : Prop extends AuxStruct54 E u θ η where
  two : w 2 < 1
  aux_sym_8180 : x ∈ w.valuationSubring
  aux_sym_5889 : w (aux_sym_157 u 0) = w (x ^ 28)
  g1 : w (aux_sym_157 u 1) = 1
  g2 : w (aux_sym_157 u 2) = 1
  un : ∀ i j, i ≠ j → w (θ i - θ j) = 1
  p1 : w (aux_sym_6886 E u θ 1 3) ≤ w 2
  p2 : w (aux_sym_6886 E u θ 2 3) ≤ w 2
  aux_sym_6909 : w (x ^ 4 * aux_decl_181 E u) ≤ w 2
namespace aux_sym_3628
variable [CharZero F] {x : F} (h : aux_sym_3628 E u θ η w x)
include h
omit [CharZero F] in
theorem aux_sym_6329 : (7 : F)⁻¹ ∈ w.valuationSubring :=
  aux_lem_26548 (aux_lem_16503 h.two w.map_one (aux_sym_8340 (r := 3) (ofNat_mem _ _) (by norm_num)))
omit [CharZero F] in
theorem aux_decl_362 : w (aux_sym_2701 E u 1 3) = 1 := aux_lem_16503 h.two (h.un 1 3 (by decide)) h.p1
omit [CharZero F] in
theorem aux_sym_8407 : w (aux_sym_2701 E u 2 3) = 1 := aux_lem_16503 h.two (h.un 2 3 (by decide)) h.p2
omit [CharZero F] in
theorem aux_decl_421 : w (x ^ 4 * aux_sym_6886 E u θ 0 3) ≤ w 2 := by
  rw [h.toAuxStruct54.aux_sym_1061, mul_sub, mul_add]
  exact w.map_sub_le (w.map_add_le h.aux_sym_6909 ((aux_sym_8340 (pow_mem h.aux_sym_8180 4) (mul_comm _ _)).trans h.p1))
    ((aux_sym_8340 (pow_mem h.aux_sym_8180 4) (mul_comm _ _)).trans h.p2)
variable (hz : w (x ^ 7 * aux_sym_1100 E u θ) ≤ w 8)
include hz
theorem aux_sym_2850 : w (aux_sym_10006 E u - -(aux_sym_2701 E u 1 3 * aux_sym_2701 E u 2 3 * (aux_sym_2701 E u 2 3 - aux_sym_2701 E u 1 3))) ≤ w 2 := by
  obtain ⟨r, hr, e1⟩ := aux_lem_13051 h.aux_sym_5889.le
  obtain ⟨s, hs, e2⟩ := aux_lem_13051 h.aux_decl_421
  obtain ⟨t, ht, aux_sym_7858⟩ := aux_lem_13051 hz
  have := h.aux_sym_8180; have := h.aux_sym_6329
  have aux_sym_7411 : aux_sym_2701 E u 1 3 ∈ w.valuationSubring := h.aux_decl_362.le
  · rw [← one_mul (w _), ← h.g2, ← map_mul]
    refine aux_sym_8340 (r := -(r * (4 * x ^ 21 * t + 12 * 7⁻¹ * aux_sym_2701 E u 1 3 * x ^ 20 * s ^ 2))) (by vr) ?_
    simp only [aux_sym_1100, aux_sym_1443, aux_sym_10006, aux_sym_1028] at aux_sym_7858 ⊢
    linear_combination aux_sym_2701 E u 1 3 * h.toAuxStruct54.aux_lem_50 - (E (aux_sym_2701 E u 1 3) + aux_sym_2701 E u 1 3 ^ 2) * h.toAuxStruct54.aux_decl_167 -
      (aux_sym_2701 E u 1 3 * E (aux_sym_2701 E u 0 3) - aux_sym_2701 E u 0 3 * E (aux_sym_2701 E u 1 3) + aux_sym_2701 E u 0 3 * aux_sym_2701 E u 1 3 * (aux_sym_2701 E u 0 3 - aux_sym_2701 E u 1 3)) * e1 -
      r * x ^ 21 * aux_sym_7858 - r * x ^ 20 * (6 / 7 * aux_sym_2701 E u 1 3) * (x ^ 4 * aux_sym_6886 E u θ 0 3 + 2 * s) * e2
theorem aux_sym_1090 : w (aux_sym_10006 E u) = 1 := aux_lem_16503 h.two (by
  rw [Valuation.map_neg, map_mul, map_mul, h.aux_decl_362, h.aux_sym_8407, aux_lem_16503 h.two (h.un 2 1 (by decide))
    ((congrArg w (by simp only [aux_sym_6886]; ring)).trans_le (w.map_sub_le h.p2 h.p1)), one_mul, one_mul]) (h.aux_sym_2850 hz)
theorem aux_sym_918 : x ^ 7 * (aux_sym_1028 E (aux_decl_181 E u) (aux_sym_2701 E u 1 3) - aux_sym_2701 E u 1 3 * aux_decl_181 E u * aux_sym_2701 E u 0 3 / 7) ∈ w.valuationSubring ∧
    x ^ 7 * (aux_sym_1028 E (aux_decl_181 E u) (aux_sym_2701 E u 2 3) - aux_sym_2701 E u 2 3 * aux_decl_181 E u * aux_sym_2701 E u 0 3 / 7) ∈ w.valuationSubring := by
  have := h.aux_sym_8180; have := h.aux_sym_6329; have := aux_lem_26548 h.aux_decl_362
  have aux_sym_7411 : aux_sym_2701 E u 1 3 ∈ w.valuationSubring := h.aux_decl_362.le
  have aux_sym_7225 : aux_sym_2701 E u 2 3 ∈ w.valuationSubring := h.aux_sym_8407.le
  have aux_sym_1238 : aux_sym_10006 E u ∈ w.valuationSubring := (h.aux_sym_1090 hz).le
  have aux_sym_7654 : x ^ 7 * aux_sym_1100 E u θ ∈ w.valuationSubring := hz.trans (show (8 : F) ∈ w.valuationSubring by vr)
  have aux_sym_5207 : x ^ 4 * aux_decl_181 E u ∈ w.valuationSubring := h.aux_sym_6909.trans h.two.le
  have h_step_15089 : θ 0 - θ 3 ∈ w.valuationSubring := (h.un 0 3 (by decide)).le
  have a0 : aux_sym_2701 E u 1 3 ≠ 0 := fun z => by simpa [z] using h.aux_decl_362
  have c1 : x ^ 7 * (aux_sym_1028 E (aux_decl_181 E u) (aux_sym_2701 E u 1 3) - aux_sym_2701 E u 1 3 * aux_decl_181 E u * aux_sym_2701 E u 0 3 / 7) ∈ w.valuationSubring := by
    rw [show x ^ 7 * (aux_sym_1028 E (aux_decl_181 E u) (aux_sym_2701 E u 1 3) - aux_sym_2701 E u 1 3 * aux_decl_181 E u * aux_sym_2701 E u 0 3 / 7) = -(x ^ 7 * aux_sym_1100 E u θ) -
      x ^ 7 * aux_sym_10006 E u - aux_sym_2701 E u 1 3 * 7⁻¹ * x ^ 3 * ((6 * aux_sym_2701 E u 1 3 + aux_sym_2701 E u 2 3 - 12 * (θ 0 - θ 3)) *
        (x ^ 4 * aux_decl_181 E u + x ^ 4 * (aux_sym_2701 E u 1 3 - aux_sym_2701 E u 2 3)) + 6 * x ^ 4 * (θ 0 - θ 3) ^ 2) by
      simp only [aux_sym_1100, aux_sym_1443, aux_sym_10006, aux_sym_1028, aux_decl_181, aux_sym_6886, map_add, map_sub]; ring]
    vr
  refine ⟨c1, ?_⟩
  rw [show x ^ 7 * (aux_sym_1028 E (aux_decl_181 E u) (aux_sym_2701 E u 2 3) - aux_sym_2701 E u 2 3 * aux_decl_181 E u * aux_sym_2701 E u 0 3 / 7) = (aux_sym_2701 E u 1 3)⁻¹ *
    (aux_sym_2701 E u 2 3 * (x ^ 7 * (aux_sym_1028 E (aux_decl_181 E u) (aux_sym_2701 E u 1 3) - aux_sym_2701 E u 1 3 * aux_decl_181 E u * aux_sym_2701 E u 0 3 / 7)) +
      x ^ 3 * (x ^ 4 * aux_decl_181 E u) * aux_sym_10006 E u) by simp only [aux_sym_10006, aux_sym_1028]; field_simp; ring]
  vr
theorem shift {δ' : F → F} {φ : F} (hc : ∀ g, w (δ' g - δ g - φ * E g) ≤ w 2 * w g) :
    w (aux_sym_7019 E u θ η δ' 1 - aux_sym_7019 E u θ η δ 1) ≤ w 2 ∧ w (x ^ 7 * (aux_sym_5372 E u θ η δ' - aux_sym_5372 E u θ η δ)) ≤ w 4 ∧
      (x = 1 → w (AuxStruct291 E u θ η δ' - AuxStruct291 E u θ η δ) ≤ w 4) ∧ w (aux_sym_2033 E u δ' - aux_sym_2033 E u δ) ≤ w 2 * max 1 (w (aux_sym_2701 E u 0 3)) := by
  have f : ∀ g, ∃ r ∈ w.valuationSubring, δ' g = δ g + φ * E g + 2 * g * r := fun g => by
    obtain ⟨r, hr, e⟩ := aux_lem_13051 ((hc g).trans_eq (map_mul w _ _).symm)
    exact ⟨r, hr, by linear_combination e⟩
  obtain ⟨aux_sym_6612, _, e0⟩ := f (aux_decl_181 E u)
  obtain ⟨r1, _, e1⟩ := f (aux_sym_6886 E u θ 1 3)
  obtain ⟨r2, _, e2⟩ := f (aux_sym_6886 E u θ 2 3)
  obtain ⟨aux_sym_1252, _, aux_sym_7858⟩ := f (aux_sym_157 u 0)
  obtain ⟨aux_sym_8663, _, aux_sym_755⟩ := f (aux_sym_157 u 1)
  obtain ⟨s1, _, f1⟩ := aux_lem_13051 h.p1
  obtain ⟨s2, _, f2⟩ := aux_lem_13051 h.p2
  obtain ⟨s0, _, aux_sym_1305⟩ := aux_lem_13051 h.aux_sym_6909
  obtain ⟨n1, aux_sym_6544⟩ := h.aux_sym_918 hz
  have := h.aux_sym_8180; have := h.aux_sym_6329; have := aux_lem_26548 (h.aux_sym_1090 hz)
  have aux_sym_7411 : aux_sym_2701 E u 1 3 ∈ w.valuationSubring := h.aux_decl_362.le
  have aux_sym_7225 : aux_sym_2701 E u 2 3 ∈ w.valuationSubring := h.aux_sym_8407.le
  have aux_sym_1238 : aux_sym_10006 E u ∈ w.valuationSubring := (h.aux_sym_1090 hz).le
  have M0 : aux_sym_10006 E u ≠ 0 := fun z => by simpa [z] using h.aux_sym_1090 hz
  rw [h.toAuxStruct54.AuxNs4607] at e1 e2
  have d1 : aux_sym_4711 E u θ η δ' 1 3 = aux_sym_4711 E u θ η δ 1 3 + φ * E (aux_sym_2701 E u 1 3) + 4 * s1 * r1 := by
    simp only [aux_sym_4711]; linear_combination e1 + 2 * r1 * f1
  have d2 : aux_sym_4711 E u θ η δ' 2 3 = aux_sym_4711 E u θ η δ 2 3 + φ * E (aux_sym_2701 E u 2 3) + 4 * s2 * r2 := by
    simp only [aux_sym_4711]; linear_combination e2 + 2 * r2 * f2
  have d3 : ∀ {i r}, δ' (aux_sym_157 u i) = δ (aux_sym_157 u i) + φ * E (aux_sym_157 u i) + 2 * aux_sym_157 u i * r →
      δ' (aux_sym_157 u i) / aux_sym_157 u i = δ (aux_sym_157 u i) / aux_sym_157 u i + φ * aux_sym_2701 E u i 3 + 2 * r := fun {i r} e => by
    have := h.toAuxStruct54.aux_sym_6713 i
    rw [e, h.toAuxStruct54.aux_sym_4126]; field_simp
  have aux_sym_2682 : aux_sym_9659 E u θ η δ' / aux_sym_10006 E u = aux_sym_9659 E u θ η δ / aux_sym_10006 E u + φ +
      4 * (aux_sym_2701 E u 1 3 * s2 * r2 - aux_sym_2701 E u 2 3 * s1 * r1) * (aux_sym_10006 E u)⁻¹ := by
    field_simp
    simp only [aux_sym_9659, d1, d2, aux_sym_10006, aux_sym_1028]; ring
  have aux_sym_5214 : AuxStruct291 E u θ η δ' = AuxStruct291 E u θ η δ + 2 * aux_decl_181 E u * aux_sym_6612 * aux_sym_10006 E u - 4 * s1 * r1 * aux_sym_1028 E (aux_decl_181 E u) (aux_sym_2701 E u 2 3) +
      4 * s2 * r2 * aux_sym_1028 E (aux_decl_181 E u) (aux_sym_2701 E u 1 3) := by simp only [AuxStruct291, e0, d1, d2, aux_sym_10006, aux_sym_1028]; ring
  refine ⟨aux_sym_8340 (r := aux_sym_8663 - 2 * (aux_sym_2701 E u 1 3 * s2 * r2 - aux_sym_2701 E u 2 3 * s1 * r1) * (aux_sym_10006 E u)⁻¹ * aux_sym_2701 E u 1 3) (by vr)
    (by simp only [aux_sym_7019, d3 aux_sym_755, aux_sym_2682]; ring), aux_sym_8340 (r := x ^ 3 * s0 * aux_sym_10006 E u * (aux_sym_6612 + aux_sym_1252 * 7⁻¹) - s1 * r1 *
      (x ^ 7 * (aux_sym_1028 E (aux_decl_181 E u) (aux_sym_2701 E u 2 3) - aux_sym_2701 E u 2 3 * aux_decl_181 E u * aux_sym_2701 E u 0 3 / 7)) + s2 * r2 *
      (x ^ 7 * (aux_sym_1028 E (aux_decl_181 E u) (aux_sym_2701 E u 1 3) - aux_sym_2701 E u 1 3 * aux_decl_181 E u * aux_sym_2701 E u 0 3 / 7))) (by vr) ?_, ?_, ?_⟩
  · simp only [aux_sym_5372, aux_sym_7019, d3 aux_sym_7858, aux_sym_2682, aux_sym_5214]
    linear_combination 2 * x ^ 3 * aux_sym_10006 E u * (aux_sym_6612 + aux_sym_1252 * 7⁻¹) * aux_sym_1305 - 4 / 7 * x ^ 7 * aux_decl_181 E u * aux_sym_2701 E u 0 3 *
      (aux_sym_2701 E u 1 3 * s2 * r2 - aux_sym_2701 E u 2 3 * s1 * r1) * mul_inv_cancel₀ M0
  · rintro rfl
    refine aux_sym_8340 (r := s0 * aux_sym_6612 * aux_sym_10006 E u - s1 * r1 *
      (1 ^ 7 * (aux_sym_1028 E (aux_decl_181 E u) (aux_sym_2701 E u 2 3) - aux_sym_2701 E u 2 3 * aux_decl_181 E u * aux_sym_2701 E u 0 3 / 7)) + s2 * r2 *
      (1 ^ 7 * (aux_sym_1028 E (aux_decl_181 E u) (aux_sym_2701 E u 1 3) - aux_sym_2701 E u 1 3 * aux_decl_181 E u * aux_sym_2701 E u 0 3 / 7)) + 7⁻¹ * (2 * s0) *
      (2 * s0 + aux_sym_2701 E u 1 3 - aux_sym_2701 E u 2 3) * (aux_sym_2701 E u 1 3 * s2 * r2 - aux_sym_2701 E u 2 3 * s1 * r1)) (by vr) ?_
    rw [aux_sym_5214, ← aux_sym_1305]
    have : aux_sym_2701 E u 0 3 = aux_decl_181 E u + aux_sym_2701 E u 1 3 - aux_sym_2701 E u 2 3 := by rw [aux_decl_181]; ring
    linear_combination 2 * aux_sym_6612 * aux_sym_10006 E u * aux_sym_1305 + 4 / 7 * aux_decl_181 E u * (aux_sym_2701 E u 1 3 * s2 * r2 - aux_sym_2701 E u 2 3 * s1 * r1) * this
  · rw [show aux_sym_2033 E u δ' - aux_sym_2033 E u δ = 2 * (aux_sym_1252 * aux_sym_2701 E u 1 3 - aux_sym_2701 E u 0 3 * aux_sym_8663) by simp only [aux_sym_2033, d3 aux_sym_7858, d3 aux_sym_755]; ring, map_mul]
    exact mul_le_mul' le_rfl (w.map_sub_le (le_max_of_le_left (show _ ∈ w.valuationSubring by vr))
      (le_max_of_le_right (aux_sym_8340 (by assumption) rfl)))
end aux_sym_3628
theorem aux_sym_3628.aux_sym_7536 [CharZero F] (h : aux_sym_3628 E u θ η w 1) (hz : w (1 ^ 7 * aux_sym_1100 E u θ) ≤ w 8) (ap : aux_sym_49 2 w δ) (m : Fin 4) :
    w (AuxStruct291 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) δ - AuxStruct291 E u θ η δ) ≤ w 4 := by
  have aux_sym_6909 : w (aux_decl_181 E u) ≤ w 2 := by simpa using h.aux_sym_6909
  have := h.aux_sym_6329
  have aux_sym_7411 : aux_sym_2701 E u 1 3 ∈ w.valuationSubring := h.aux_decl_362.le
  have aux_sym_7225 : aux_sym_2701 E u 2 3 ∈ w.valuationSubring := h.aux_sym_8407.le
  have aux_sym_1238 : aux_sym_10006 E u ∈ w.valuationSubring := (h.aux_sym_1090 hz).le
  have aux_sym_5207 : aux_decl_181 E u ∈ w.valuationSubring := aux_sym_6909.trans h.two.le
  have n : ∀ {y}, y ∈ w.valuationSubring → 1 ^ 7 * (aux_sym_1028 E (aux_decl_181 E u) y - y * aux_decl_181 E u * aux_sym_2701 E u 0 3 / 7) ∈ w.valuationSubring →
      aux_sym_1028 E (aux_decl_181 E u) y ∈ w.valuationSubring := fun {y} a b => by
    have : y * aux_decl_181 E u * (aux_decl_181 E u + aux_sym_2701 E u 1 3 - aux_sym_2701 E u 2 3) * 7⁻¹ ∈ w.valuationSubring := by vr
    convert add_mem b this using 1
    simp only [aux_decl_181]; ring
  have n1 := n aux_sym_7411 (h.aux_sym_918 hz).1
  have aux_sym_6544 := n aux_sym_7225 (h.aux_sym_918 hz).2
  have aux_sym_1323 := w.map_sub_le aux_sym_6909 h.p2
  have aux_sym_1492 := w.map_add_le aux_sym_1323 h.p1
  have aux_sym_4257 := w.map_sub_le aux_sym_1492 h.p2
  obtain ⟨r1, _, e1⟩ := aux_lem_7426 ap aux_sym_6909 h.p2
  obtain ⟨r2, _, e2⟩ := aux_lem_22624 ap aux_sym_1323 h.p1
  obtain ⟨aux_sym_1252, _, aux_sym_7858⟩ := aux_lem_7426 ap aux_sym_1492 h.p2
  obtain ⟨aux_sym_8663, _, aux_sym_755⟩ := aux_lem_22092 ap aux_sym_6909
  obtain ⟨aux_sym_1726, _, aux_sym_6595⟩ := aux_lem_22092 ap h.p1
  obtain ⟨aux_sym_9842, _, aux_sym_8197⟩ := aux_lem_22092 ap h.p2
  obtain ⟨aux_sym_6830, _, h_step_33036⟩ := aux_lem_22092 ap aux_sym_1323
  obtain ⟨aux_sym_10713, _, aux_sym_8291⟩ := aux_lem_22092 ap aux_sym_4257
  have aux_sym_5344 := h.aux_sym_5344
  have aux_sym_4369 : η 0 = η 1 + η 3 - η 2 := by linear_combination h.aux_sym_4369
  have key : ∀ (m : Fin 4) (g p q r : F), r ∈ w.valuationSubring → aux_decl_181 E (aux_sym_130 m u) = g → aux_sym_6886 E (aux_sym_130 m u) (aux_sym_130 m θ) 1 3 = p →
      aux_sym_6886 E (aux_sym_130 m u) (aux_sym_130 m θ) 2 3 = q → δ g * aux_sym_10006 E (aux_sym_130 m u) - (aux_sym_130 m η 1 - aux_sym_130 m η 3 + δ p) * aux_sym_1028 E g (aux_sym_2701 E (aux_sym_130 m u) 2 3) +
        (aux_sym_130 m η 2 - aux_sym_130 m η 3 + δ q) * aux_sym_1028 E g (aux_sym_2701 E (aux_sym_130 m u) 1 3) - AuxStruct291 E u θ η δ = 4 * r →
      w (AuxStruct291 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) δ - AuxStruct291 E u θ η δ) ≤ w 4 := by
    rintro m _ _ _ r hr rfl rfl rfl e
    exact aux_sym_8340 hr e
  revert m
  refine aux_decl_324 (by simp [aux_sym_130]) ?_ ?_ ?_
  · refine key 1 (-aux_decl_181 E u) (aux_decl_181 E u - aux_sym_6886 E u θ 2 3 + aux_sym_6886 E u θ 1 3 - aux_sym_6886 E u θ 2 3) (-aux_sym_6886 E u θ 2 3)
      (-(aux_sym_8663 * (aux_sym_10006 E u + aux_sym_1028 E (aux_decl_181 E u) (aux_sym_2701 E u 2 3))) - (r1 + r2 + aux_sym_1252) * aux_sym_1028 E (aux_decl_181 E u) (aux_sym_2701 E u 2 3) -
        aux_sym_9842 * (aux_sym_1028 E (aux_decl_181 E u) (aux_sym_2701 E u 1 3) - 2 * aux_sym_1028 E (aux_decl_181 E u) (aux_sym_2701 E u 2 3))) (by vr)
      (by simp only [AuxNs1603.aux_sym_130, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, aux_decl_181, aux_sym_2701]; ring) (by simp only [AuxNs1603.aux_sym_130, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, aux_decl_181, aux_sym_6886, aux_sym_2701]; linear_combination -aux_sym_5344) (by simp only [AuxNs1603.aux_sym_130, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, aux_sym_6886, aux_sym_2701]; ring) ?_
    rw [aux_sym_755, aux_sym_7858, e2, e1, aux_sym_8197, AuxStruct291, aux_sym_4711, aux_sym_4711]
    generalize δ (aux_decl_181 E u) = d0, δ (aux_sym_6886 E u θ 1 3) = d1, δ (aux_sym_6886 E u θ 2 3) = d2
    simp only [AuxNs1603.aux_sym_130, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, aux_sym_10006, aux_sym_1028, aux_decl_181, aux_sym_2701, aux_sym_4369, map_sub, map_add, map_neg]; ring
  · refine key 2 (aux_decl_181 E u) (-aux_sym_6886 E u θ 1 3) (aux_decl_181 E u - aux_sym_6886 E u θ 2 3)
      (aux_sym_1726 * aux_sym_1028 E (aux_decl_181 E u) (aux_sym_2701 E u 2 3) - r1 * aux_sym_1028 E (aux_decl_181 E u) (aux_sym_2701 E u 1 3)) (by vr)
      (by simp only [AuxNs1603.aux_sym_130, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, aux_decl_181, aux_sym_2701]; ring) (by simp only [AuxNs1603.aux_sym_130, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, aux_sym_6886, aux_sym_2701]; ring) (by simp only [AuxNs1603.aux_sym_130, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, aux_decl_181, aux_sym_6886, aux_sym_2701]; linear_combination -aux_sym_5344) ?_
    rw [aux_sym_6595, e1, AuxStruct291, aux_sym_4711, aux_sym_4711]
    generalize δ (aux_decl_181 E u) = d0, δ (aux_sym_6886 E u θ 1 3) = d1, δ (aux_sym_6886 E u θ 2 3) = d2
    simp only [AuxNs1603.aux_sym_130, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, aux_sym_10006, aux_sym_1028, aux_decl_181, aux_sym_2701, aux_sym_4369, map_sub, map_add, map_neg]; ring
  · refine key 3 (-aux_decl_181 E u) (-(aux_decl_181 E u - aux_sym_6886 E u θ 2 3 + aux_sym_6886 E u θ 1 3 - aux_sym_6886 E u θ 2 3)) (-(aux_decl_181 E u - aux_sym_6886 E u θ 2 3))
      (aux_sym_8663 * (aux_sym_1028 E (aux_decl_181 E u) (aux_sym_2701 E u 2 3) - aux_sym_1028 E (aux_decl_181 E u) (aux_sym_2701 E u 1 3) - aux_sym_10006 E u) +
        (aux_sym_10713 - r1 - r2 - aux_sym_1252) * aux_sym_1028 E (aux_decl_181 E u) (aux_sym_2701 E u 2 3) +
        (aux_sym_6830 - r1) * (aux_sym_1028 E (aux_decl_181 E u) (aux_sym_2701 E u 1 3) - 2 * aux_sym_1028 E (aux_decl_181 E u) (aux_sym_2701 E u 2 3))) (by vr)
      (by simp only [AuxNs1603.aux_sym_130, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, aux_decl_181, aux_sym_2701]; ring) (by simp only [AuxNs1603.aux_sym_130, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, aux_decl_181, aux_sym_6886, aux_sym_2701]; linear_combination aux_sym_5344)
      (by simp only [AuxNs1603.aux_sym_130, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, aux_decl_181, aux_sym_6886, aux_sym_2701]; linear_combination aux_sym_5344) ?_
    rw [aux_sym_755, aux_sym_8291, h_step_33036, aux_sym_7858, e2, e1, AuxStruct291, aux_sym_4711, aux_sym_4711]
    generalize δ (aux_decl_181 E u) = d0, δ (aux_sym_6886 E u θ 1 3) = d1, δ (aux_sym_6886 E u θ 2 3) = d2
    simp only [AuxNs1603.aux_sym_130, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, aux_sym_10006, aux_sym_1028, aux_decl_181, aux_sym_2701, aux_sym_4369, map_sub, map_add, map_neg]; ring

end aux_sym_5167.AuxNs1603
