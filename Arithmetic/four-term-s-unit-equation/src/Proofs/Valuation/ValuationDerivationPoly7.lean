import Proofs.Valuation.ValuationDerivationPoly10

noncomputable section

namespace aux_sym_5167.aux_sym_6426

open aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 Polynomial Equiv
open Classical

namespace AuxNs2233

def aux_sym_9256 {F : Type} [Field F] (δ aux_sym_4596 : F → F) (g h : F) : F :=
  (δ g * aux_sym_4596 h - δ h * aux_sym_4596 g) / (g * h) / 2

def aux_sym_4243 {F : Type} [Field F] (δ q aux_sym_4596 : F → F) (g h : F) : F :=
  aux_sym_9256 δ aux_sym_4596 g h ^ 2 + q g / g ^ 2 * (aux_sym_4596 h / h) ^ 2 + q h / h ^ 2 * (aux_sym_4596 g / g) ^ 2 +
    aux_sym_4596 g / g * (aux_sym_4596 h / h)

lemma aux_lem_11449 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (g h : F) : aux_sym_198 D δ q g h = aux_sym_4243 δ q D g h := rfl

lemma eq_of_derivation_lem_488 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : aux_sym_4775 D δ g h = aux_sym_9256 δ D g h := rfl

lemma aux_lem_537 {F : Type} [Field F] (δ q aux_sym_4596 : F → F) (x0 x1 z : F) (h2 : (2 : F) ≠ 0)
    (h0 : x0 ≠ 0) (h1 : x1 ≠ 0) (hz : z ≠ 0) (hs : x0 + x1 + z = 1)
    (hD : aux_sym_4596 z = -(aux_sym_4596 x0 + aux_sym_4596 x1)) (h_step_48837 : aux_sym_4596 (-1) = 0) (hq : q (x0 + x1 + z + -1) = 0)
    (hδ : δ (x0 + x1 + z + -1) = 0) :
    x0 ^ 2 * aux_sym_4243 δ q aux_sym_4596 x0 z + x1 ^ 2 * aux_sym_4243 δ q aux_sym_4596 x1 z -
        x0 * x1 * (aux_sym_4596 z / z) * ((aux_sym_4596 x0 / x0 - aux_sym_4596 x1 / x1) + aux_sym_4596 z / z) =
      -((aux_sym_4596 z / z) ^ 2 * (q (x0 + x1) - q x0 - q x1 - x0 * x1 -
          ((δ (x0 + x1) - δ x0 - δ x1) / 2) ^ 2))
      - (aux_sym_4596 z / z) ^ 2 * (q (x0 + x1 + z) - q (x0 + x1) - q z - (x0 + x1) * z -
          ((δ (x0 + x1 + z) - δ (x0 + x1) - δ z) / 2) ^ 2)
      - (aux_sym_4596 z / z) ^ 2 * (q (x0 + x1 + z + -1) - q (x0 + x1 + z) - q (-1) -
          (x0 + x1 + z) * -1 - ((δ (x0 + x1 + z + -1) - δ (x0 + x1 + z) - δ (-1)) / 2) ^ 2)
      - (aux_sym_4243 δ q aux_sym_4596 (-1) z - (aux_sym_4596 z / z) ^ 2)
      - 2 * (x0 * aux_sym_9256 δ aux_sym_4596 x0 z * (x1 * aux_sym_9256 δ aux_sym_4596 x1 z) + x0 * aux_sym_9256 δ aux_sym_4596 x0 z * (-1 * aux_sym_9256 δ aux_sym_4596 (-1) z)
          + x1 * aux_sym_9256 δ aux_sym_4596 x1 z * (-1 * aux_sym_9256 δ aux_sym_4596 (-1) z)
          - (aux_sym_4596 z / z) ^ 2 * ((δ (x0 + x1) - δ x0 - δ x1) / 2 *
              ((δ (x0 + x1 + z) - δ (x0 + x1) - δ z) / 2)
            + (δ (x0 + x1) - δ x0 - δ x1) / 2 *
              ((δ (x0 + x1 + z + -1) - δ (x0 + x1 + z) - δ (-1)) / 2)
            + (δ (x0 + x1 + z) - δ (x0 + x1) - δ z) / 2 *
              ((δ (x0 + x1 + z + -1) - δ (x0 + x1 + z) - δ (-1)) / 2))
          + q z / z ^ 2 * aux_sym_4596 x0 * aux_sym_4596 x1 + (aux_sym_4596 z / z) ^ 2 * (x0 * x1 + z * (x0 + x1))
          + aux_sym_4596 z / z * x1 * aux_sym_4596 x0) := by
  rw [hq, hδ]
  simp only [aux_sym_4243, aux_sym_9256, hD, h_step_48837]
  obtain rfl : x1 = 1 - x0 - z := by linear_combination hs
  field_simp
  ring

lemma aux_eq_lem_4915 {F : Type} [Field F] (δ aux_sym_4596 : F → F) (a b c : F) (h2 : (2 : F) ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hD : aux_sym_4596 c = -(aux_sym_4596 a + aux_sym_4596 b)) :
    b * aux_sym_9256 δ aux_sym_4596 b c + a * aux_sym_9256 δ aux_sym_4596 a c = aux_sym_4596 c / c * ((δ a + δ b + δ c) / 2) := by
  simp only [aux_sym_9256]
  rw [hD]
  field_simp
  ring

lemma conv {F : Type} [Field F] (δ aux_sym_4596 : F → F) (U a c : F) (h2 : (2 : F) ≠ 0)
    (ha : a ≠ 0) (hc : c ≠ 0) (h_step_47264 : aux_sym_4596 (-a) = -aux_sym_4596 a) (h_step_3241 : aux_sym_4596 (-c) = -aux_sym_4596 c) :
    U * (-a * aux_sym_9256 δ aux_sym_4596 (-a) (-c)) = -(U * a * aux_sym_9256 δ aux_sym_4596 a c
      - (δ (-a) + δ a) / 2 * (U * (aux_sym_4596 c / c)) + (δ (-c) + δ c) / 2 / c * (U * a * (aux_sym_4596 a / a))) := by
  simp only [aux_sym_9256, h_step_47264, h_step_3241]
  field_simp
  ring

lemma aux_eq_lem_6068 {F : Type} [Field F] (δ aux_sym_4596 : F → F) (U c : F) (h2 : (2 : F) ≠ 0)
    (hc : c ≠ 0) (h_step_48837 : aux_sym_4596 (-1) = 0) (h_step_3241 : aux_sym_4596 (-c) = -aux_sym_4596 c) :
    U * (-1 * aux_sym_9256 δ aux_sym_4596 (-1) (-c)) = δ (-1) / 2 * (U * (aux_sym_4596 c / c)) := by
  simp only [aux_sym_9256, h_step_48837, h_step_3241]
  field_simp
  ring


section
variable {F : Type} [Field F] (w : Valuation F Γ)

lemma aux_le_lem_2027 {X Y : F} {r : Γ} (hY : Y ≠ 0) (h : w X ≤ w Y * r) : w (X / Y) ≤ r := by
  have hw : w Y ≠ 0 := (Valuation.ne_zero_iff w).mpr hY
  rw [map_div₀]
  calc w X / w Y = w X * (w Y)⁻¹ := div_eq_mul_inv _ _
    _ ≤ w Y * r * (w Y)⁻¹ := mul_le_mul_left h _
    _ = r := by rw [mul_comm (w Y) r, mul_assoc, mul_inv_cancel₀ hw, mul_one]

lemma aux_le_lem_6887 {A B : F} {R : Γ} (hA : w A ≤ 1) (hB : w B ≤ R) : w (A * B) ≤ R := by
  rw [map_mul]
  calc w A * w B ≤ 1 * R := mul_le_mul' hA hB
    _ = R := one_mul R

lemma aux_decl_19 {P Q C : F} {R : Γ} (hP : w P ≤ R) (hQ : w Q ≤ R) (hC : w C ≤ 1) :
    w (P * Q * C) ≤ R ^ 2 := by
  rw [map_mul, map_mul, sq]
  calc w P * w Q * w C ≤ R * R * 1 := mul_le_mul' (mul_le_mul' hP hQ) hC
    _ = R * R := mul_one _

lemma aux_lem_475 (U ω A1 A2 aux_sym_8971 E2 aux_sym_3129 aux_sym_2778 h_step_28263 e1 e2 aux_sym_7858 aux_sym_2497 d0 d1 x0 x1 z : F) (R : Γ)
    (hω : w (U * ω) ≤ R) (hy0 : w (U * aux_sym_3129) ≤ R) (hy1 : w (U * aux_sym_2778) ≤ R) (h_step_40754 : w (U * h_step_28263) ≤ R)
    (aux_sym_6653 : w (U * d0) ≤ R) (aux_sym_1538 : w (U * d1) ≤ R) (he1 : w e1 ≤ 1) (aux_sym_5187 : w e2 ≤ 1)
    (h_step_9279 : w aux_sym_7858 ≤ 1) (hQ : w aux_sym_2497 ≤ 1) (hx0 : w x0 ≤ 1) (hx1 : w x1 ≤ 1) (hz : w z ≤ 1)
    (hA1 : w A1 ≤ w 2) (hA2 : w A2 ≤ w 2) (aux_sym_5044 : w aux_sym_8971 ≤ w 2) (hE : w E2 ≤ w 2 * w ω ^ 2) :
    w (U ^ 2 * (-(ω ^ 2 * A1) - ω ^ 2 * A2 - ω ^ 2 * aux_sym_8971 - E2 -
      2 * (aux_sym_3129 * aux_sym_2778 + aux_sym_3129 * h_step_28263 + aux_sym_2778 * h_step_28263 - ω ^ 2 * (e1 * e2 + e1 * aux_sym_7858 + e2 * aux_sym_7858) + aux_sym_2497 * d0 * d1 +
        ω ^ 2 * (x0 * x1 + z * (x0 + x1)) + ω * x1 * d0))) ≤ w 2 * R ^ 2 := by
  have key : U ^ 2 * (-(ω ^ 2 * A1) - ω ^ 2 * A2 - ω ^ 2 * aux_sym_8971 - E2 -
      2 * (aux_sym_3129 * aux_sym_2778 + aux_sym_3129 * h_step_28263 + aux_sym_2778 * h_step_28263 - ω ^ 2 * (e1 * e2 + e1 * aux_sym_7858 + e2 * aux_sym_7858) + aux_sym_2497 * d0 * d1 +
        ω ^ 2 * (x0 * x1 + z * (x0 + x1)) + ω * x1 * d0)) =
      -((U * ω) ^ 2 * A1) - (U * ω) ^ 2 * A2 - (U * ω) ^ 2 * aux_sym_8971 - U ^ 2 * E2 -
      2 * ((U * aux_sym_3129) * (U * aux_sym_2778) * 1 + (U * aux_sym_3129) * (U * h_step_28263) * 1 + (U * aux_sym_2778) * (U * h_step_28263) * 1
        - (U * ω) * (U * ω) * (e1 * e2 + e1 * aux_sym_7858 + e2 * aux_sym_7858) + (U * d0) * (U * d1) * aux_sym_2497
        + (U * ω) * (U * ω) * (x0 * x1 + z * (x0 + x1)) + (U * ω) * (U * d0) * x1) := by ring
  rw [key]
  have hA : ∀ A : F, w A ≤ w 2 → w ((U * ω) ^ 2 * A) ≤ w 2 * R ^ 2 := fun A h => by
    rw [map_mul, map_pow]
    calc w (U * ω) ^ 2 * w A ≤ R ^ 2 * w 2 := mul_le_mul' (pow_le_pow_left' hω 2) h
      _ = w 2 * R ^ 2 := mul_comm _ _
  have h_step_42058 : w (U ^ 2 * E2) ≤ w 2 * R ^ 2 := by
    rw [map_mul, map_pow]
    calc w U ^ 2 * w E2 ≤ w U ^ 2 * (w 2 * w ω ^ 2) := mul_le_mul_right hE _
      _ = w 2 * w (U * ω) ^ 2 := by rw [map_mul, mul_pow]; ac_rfl
      _ ≤ w 2 * R ^ 2 := mul_le_mul_right (pow_le_pow_left' hω 2) _
  have h1 : w (1 : F) ≤ 1 := by rw [map_one]
  have hee : w (e1 * e2 + e1 * aux_sym_7858 + e2 * aux_sym_7858) ≤ 1 :=
    w.map_add_le (w.map_add_le (aux_le_lem_6887 w he1 aux_sym_5187) (aux_le_lem_6887 w he1 h_step_9279)) (aux_le_lem_6887 w aux_sym_5187 h_step_9279)
  have hxx : w (x0 * x1 + z * (x0 + x1)) ≤ 1 :=
    w.map_add_le (aux_le_lem_6887 w hx0 hx1) (aux_le_lem_6887 w hz (w.map_add_le hx0 hx1))
  have hS : w ((U * aux_sym_3129) * (U * aux_sym_2778) * 1 + (U * aux_sym_3129) * (U * h_step_28263) * 1 + (U * aux_sym_2778) * (U * h_step_28263) * 1
        - (U * ω) * (U * ω) * (e1 * e2 + e1 * aux_sym_7858 + e2 * aux_sym_7858) + (U * d0) * (U * d1) * aux_sym_2497
        + (U * ω) * (U * ω) * (x0 * x1 + z * (x0 + x1)) + (U * ω) * (U * d0) * x1) ≤ R ^ 2 :=
    w.map_add_le (w.map_add_le (w.map_add_le (w.map_sub_le (w.map_add_le (w.map_add_le
      (aux_decl_19 w hy0 hy1 h1) (aux_decl_19 w hy0 h_step_40754 h1)) (aux_decl_19 w hy1 h_step_40754 h1)) (aux_decl_19 w hω hω hee))
      (aux_decl_19 w aux_sym_6653 aux_sym_1538 hQ)) (aux_decl_19 w hω hω hxx)) (aux_decl_19 w hω aux_sym_6653 hx1)
  have h_step_6083 : w (2 * ((U * aux_sym_3129) * (U * aux_sym_2778) * 1 + (U * aux_sym_3129) * (U * h_step_28263) * 1 + (U * aux_sym_2778) * (U * h_step_28263) * 1
        - (U * ω) * (U * ω) * (e1 * e2 + e1 * aux_sym_7858 + e2 * aux_sym_7858) + (U * d0) * (U * d1) * aux_sym_2497
        + (U * ω) * (U * ω) * (x0 * x1 + z * (x0 + x1)) + (U * ω) * (U * d0) * x1)) ≤
      w 2 * R ^ 2 := by
    rw [map_mul]; exact mul_le_mul_right hS _
  exact w.map_sub_le (w.map_sub_le (w.map_sub_le (w.map_sub_le
    (by rw [Valuation.map_neg]; exact hA A1 hA1) (hA A2 hA2)) (hA aux_sym_8971 aux_sym_5044)) h_step_42058) h_step_6083

end

end AuxNs2233

theorem AuxNs2233 : auxDef_1047 := by
  intro hL K F _ _ _ _ _ D u hs w δ q aux_sym_5848 hA hF hmax
  have hL2 : ∀ h : F, h ≠ 0 → w (aux_sym_198 D δ q (-1) h - aux_sym_165 D h ^ 2) ≤ w 2 * w (aux_sym_165 D h) ^ 2 :=
    fun h hh => (hL K F D u hs w δ q aux_sym_5848 hA hF 1 h 1 one_ne_zero hh one_ne_zero).2.1
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hU : u 3 ≠ 0 := hs.ne 3
  have hle : ∀ i, w (u i) ≤ w (u 3) := fun i => by
    rw [hmax]; exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hs.eq
  have h_step_21925 : ∀ g h : F, w (δ (g + h) - δ g - δ h) ≤ w 2 * max (w g) (w h) := fun g h => by
    have := hA.add g h; rwa [Nat.cast_ofNat] at this
  have h_step_22298 : ∀ g h : F, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := fun g h => by
    have := hA.mul g h; rwa [Nat.cast_ofNat] at this
  have aux_sym_6035 : δ 0 = 0 := by
    have h := h_step_22298 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
    exact (Valuation.zero_iff w).mp (le_antisymm h zero_le')
  have hδ1 : w (δ 1) ≤ w 2 := by
    have h := h_step_22298 1 1
    simp only [map_one, mul_one, one_mul] at h
    have h' : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [h', Valuation.map_neg] at h
  have h_step_41054 : w (δ (-1)) ≤ w 2 := by
    have h := h_step_21925 1 (-1)
    rw [add_neg_cancel, aux_sym_6035, Valuation.map_neg, map_one, max_self, mul_one] at h
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]; exact w.map_sub_le (by rw [Valuation.map_neg]; exact h) hδ1
  have aux_sym_2439 : q 0 = 0 := by
    have h := hF.bound 0
    rw [map_zero, zero_pow two_ne_zero] at h
    exact (Valuation.zero_iff w).mp (le_antisymm h zero_le')
  have hμ : ∀ g, w (δ (-g) + δ g) ≤ w 2 * w g := fun g => by
    have h := h_step_22298 (-1) g
    rw [neg_one_mul, Valuation.map_neg, map_one, one_mul] at h
    have e : δ (-g) + δ g = (δ (-g) - -1 * δ g - g * δ (-1)) + g * δ (-1) := by ring
    rw [e]; refine w.map_add_le h ?_
    rw [map_mul]
    calc w g * w (δ (-1)) ≤ w g * w 2 := mul_le_mul_right h_step_41054 _
      _ = w 2 * w g := mul_comm _ _
  have h_step_39724 : ∀ g h : F, w g ≤ 1 → w h ≤ 1 → w (δ (g + h) - δ g - δ h) ≤ w 2 := fun g h hg hh =>
    calc _ ≤ w 2 * max (w g) (w h) := h_step_21925 g h
      _ ≤ w 2 * 1 := mul_le_mul_right (max_le hg hh) _
      _ = w 2 := mul_one _
  have he : ∀ g h : F, w g ≤ 1 → w h ≤ 1 → w ((δ (g + h) - δ g - δ h) / 2) ≤ 1 :=
    fun g h hg hh => AuxNs2233.aux_le_lem_2027 w h2 (by rw [mul_one]; exact h_step_39724 g h hg hh)
  have hFa : ∀ g h : F, w g ≤ 1 → w h ≤ 1 →
      w (q (g + h) - q g - q h - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2) ≤ w 2 :=
    fun g h hg hh => calc _ ≤ w 2 * max (w g) (w h) ^ 2 := hF.add g h
      _ ≤ w 2 * 1 := mul_le_mul_right (pow_le_one' (max_le hg hh) 2) _
      _ = w 2 := mul_one _
  have h_step_48837 : D (-1 : F) = 0 := by rw [map_neg, Derivation.map_one_eq_zero, neg_zero]
  have h_step_30864 : ∀ g : F, D (-g) = -D g := fun g => map_neg D g
  have h_step_21538 : aux_sym_260 D δ q u = aux_sym_198 D δ q (-(u 1 / u 3)) (-(u 2 / u 3)) := by simp only [aux_sym_260, neg_div]
  have s2 : (swap (0 : Fin 4) 1) 2 = 2 := by decide
  have aux_sym_7098 : (swap (0 : Fin 4) 1) 3 = 3 := by decide
  have h_step_7629 : aux_sym_260 D δ q (u ∘ swap 0 1) = aux_sym_198 D δ q (-(u 0 / u 3)) (-(u 2 / u 3)) := by
    simp only [aux_sym_260, Function.comp_apply, swap_apply_right, s2, aux_sym_7098, neg_div]
  have h_step_31063 : u 0 / u 1 = u 0 / u 3 / (u 1 / u 3) := by field_simp
  rw [h_step_21538, h_step_7629, show aux_sym_9676 D u = aux_sym_165 D (u 0 / u 1) + aux_sym_165 D (u 2 / u 3) from rfl, h_step_31063]
  have hu0 : u 0 = u 3 * (u 0 / u 3) := by field_simp
  have hu1 : u 1 = u 3 * (u 1 / u 3) := by field_simp
  have hu2 : u 2 = u 3 * (u 2 / u 3) := by field_simp
  have hwa : w (u 0 / u 3) ≤ 1 := AuxNs2233.aux_le_lem_2027 w hU (by rw [mul_one]; exact hle 0)
  have hwb : w (u 1 / u 3) ≤ 1 := AuxNs2233.aux_le_lem_2027 w hU (by rw [mul_one]; exact hle 1)
  have hwc : w (u 2 / u 3) ≤ 1 := AuxNs2233.aux_le_lem_2027 w hU (by rw [mul_one]; exact hle 2)
  have ha : u 0 / u 3 ≠ 0 := div_ne_zero (hs.ne 0) hU
  have hb : u 1 / u 3 ≠ 0 := div_ne_zero (hs.ne 1) hU
  have hc : u 2 / u 3 ≠ 0 := div_ne_zero (hs.ne 2) hU
  generalize u 0 / u 3 = a at hu0 hwa ha ⊢
  generalize u 1 / u 3 = b at hu1 hwb hb ⊢
  generalize u 2 / u 3 = c at hu2 hwc hc ⊢
  have habc : a + b + c = -1 := by
    rw [hu0, hu1, hu2] at hsum
    have h' : u 3 * (a + b + c + 1) = 0 := by linear_combination hsum
    have := (mul_eq_zero.mp h').resolve_left hU
    linear_combination this
  rw [hu0, hu1]
  have h_step_4946 : D c = -(D a + D b) := by
    have h := congrArg D habc
    rw [map_add, map_add, h_step_48837] at h
    linear_combination h
  have hwn : ∀ g : F, w g ≤ 1 → w (-g) ≤ 1 := fun g hg => by rwa [Valuation.map_neg]
  have hw1 : w (-1 : F) ≤ 1 := by rw [Valuation.map_neg, map_one]
  have h_step_30107 : w (u 3 * a * AuxNs2233.aux_sym_9256 δ D a c) ≤ max (max (w (u 3 * b) * size D w δ b c)
      (w (u 3 * a) * size D w δ a c)) (w (u 3 * aux_sym_165 D c)) := by
    calc w (u 3 * a * AuxNs2233.aux_sym_9256 δ D a c) = w (u 3 * a) * w (aux_sym_4775 D δ a c) := map_mul _ _ _
      _ ≤ w (u 3 * a) * size D w δ a c := mul_le_mul_right (le_max_left _ _) _
      _ ≤ _ := le_max_of_le_left (le_max_right _ _)
  have hRb : w (u 3 * b * AuxNs2233.aux_sym_9256 δ D b c) ≤ max (max (w (u 3 * b) * size D w δ b c)
      (w (u 3 * a) * size D w δ a c)) (w (u 3 * aux_sym_165 D c)) := by
    calc w (u 3 * b * AuxNs2233.aux_sym_9256 δ D b c) = w (u 3 * b) * w (aux_sym_4775 D δ b c) := map_mul _ _ _
      _ ≤ w (u 3 * b) * size D w δ b c := mul_le_mul_right (le_max_left _ _) _
      _ ≤ _ := le_max_of_le_left (le_max_left _ _)
  have h_step_1421 : w (u 3 * a * (D a / a)) ≤ max (max (w (u 3 * b) * size D w δ b c)
      (w (u 3 * a) * size D w δ a c)) (w (u 3 * aux_sym_165 D c)) := by
    calc w (u 3 * a * (D a / a)) = w (u 3 * a) * w (aux_sym_165 D a) := map_mul _ _ _
      _ ≤ w (u 3 * a) * size D w δ a c :=
        mul_le_mul_right (le_max_of_le_right (le_max_left _ _)) _
      _ ≤ _ := le_max_of_le_left (le_max_right _ _)
  have h_step_52009 : w (u 3 * b * (D b / b)) ≤ max (max (w (u 3 * b) * size D w δ b c)
      (w (u 3 * a) * size D w δ a c)) (w (u 3 * aux_sym_165 D c)) := by
    calc w (u 3 * b * (D b / b)) = w (u 3 * b) * w (aux_sym_165 D b) := map_mul _ _ _
      _ ≤ w (u 3 * b) * size D w δ b c :=
        mul_le_mul_right (le_max_of_le_right (le_max_left _ _)) _
      _ ≤ _ := le_max_of_le_left (le_max_left _ _)
  have h_step_54800 : w (u 3 * (D c / c)) ≤ max (max (w (u 3 * b) * size D w δ b c)
      (w (u 3 * a) * size D w δ a c)) (w (u 3 * aux_sym_165 D c)) := le_max_right _ _
  have h_step_55639 : ∀ g, w g ≤ 1 → w ((δ (-g) + δ g) / 2) ≤ 1 := fun g hg =>
    AuxNs2233.aux_le_lem_2027 w h2 (le_trans (hμ g)
      (by rw [mul_one]; exact mul_le_mul_right hg _ |>.trans (le_of_eq (mul_one _))))
  have h_step_34433 : ∀ g, g ≠ 0 → w ((δ (-g) + δ g) / 2 / g) ≤ 1 := fun g hg =>
    AuxNs2233.aux_le_lem_2027 w hg (by rw [mul_one]; exact AuxNs2233.aux_le_lem_2027 w h2 (hμ g))
  refine ⟨?_, ?_⟩
  ·
    have aux_sym_5336 : u 3 * b * aux_sym_4775 D δ b c + u 3 * a * aux_sym_4775 D δ a c =
        u 3 * aux_sym_165 D c * ((δ a + δ b + δ c) / 2) := by
      rw [AuxNs2233.eq_of_derivation_lem_488, AuxNs2233.eq_of_derivation_lem_488, mul_assoc, mul_assoc, ← mul_add,
        AuxNs2233.aux_eq_lem_4915 δ D a b c h2 ha hb hc h_step_4946]
      simp only [aux_sym_165]; ring
    have e : δ a + δ b + δ c = -(δ (a + b) - δ a - δ b) - (δ (a + b + c) - δ (a + b) - δ c) +
        δ (-1) := by rw [← habc]; ring
    have hS : w ((δ a + δ b + δ c) / 2) ≤ 1 := by
      refine AuxNs2233.aux_le_lem_2027 w h2 ?_
      rw [mul_one, e]
      refine w.map_add_le (w.map_sub_le ?_ (h_step_39724 _ _ (w.map_add_le hwa hwb) hwc)) h_step_41054
      rw [Valuation.map_neg]; exact h_step_39724 _ _ hwa hwb
    rw [aux_sym_5336, map_mul]
    calc w (u 3 * aux_sym_165 D c) * w ((δ a + δ b + δ c) / 2) ≤ w (u 3 * aux_sym_165 D c) * 1 :=
        mul_le_mul_right hS _
      _ = w (u 3 * aux_sym_165 D c) := mul_one _
  ·
    have h_step_21976 : aux_sym_165 D (a / b) = D a / a - D b / b := by
      simp only [aux_sym_165]; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
    have aux_sym_2347 : (u 3 * b) ^ 2 * aux_sym_198 D δ q (-b) (-c) + (u 3 * a) ^ 2 * aux_sym_198 D δ q (-a) (-c) -
        u 3 * a * (u 3 * b) * aux_sym_165 D c * (aux_sym_165 D (a / b) + aux_sym_165 D c) =
        u 3 ^ 2 * ((-a) ^ 2 * AuxNs2233.aux_sym_4243 δ q D (-a) (-c) +
          (-b) ^ 2 * AuxNs2233.aux_sym_4243 δ q D (-b) (-c) -
          -a * -b * (D (-c) / -c) * ((D (-a) / -a - D (-b) / -b) + D (-c) / -c)) := by
      rw [AuxNs2233.aux_lem_11449, AuxNs2233.aux_lem_11449, h_step_21976]; simp only [aux_sym_165, h_step_30864, neg_div_neg_eq]; ring
    have hs' : -a + -b + -c = 1 := by linear_combination -habc
    have h_step_18726 : -a + -b + -c + -1 = 0 := by linear_combination -habc
    rw [aux_sym_2347, AuxNs2233.aux_lem_537 δ q D (-a) (-b) (-c) h2 (neg_ne_zero.mpr ha) (neg_ne_zero.mpr hb)
      (neg_ne_zero.mpr hc) hs' (by rw [h_step_30864, h_step_30864, h_step_30864, h_step_4946]; ring) h_step_48837 (by rw [h_step_18726, aux_sym_2439])
      (by rw [h_step_18726, aux_sym_6035])]
    have hωc : D (-c) / -c = D c / c := by rw [h_step_30864, neg_div_neg_eq]
    refine AuxNs2233.aux_lem_475 w (u 3) (D (-c) / -c) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by rw [hωc]; exact h_step_54800) ?_ ?_ ?_ ?_ ?_ (he _ _ (hwn a hwa) (hwn b hwb))
      (he _ _ (w.map_add_le (hwn a hwa) (hwn b hwb)) (hwn c hwc))
      (he _ _ (w.map_add_le (w.map_add_le (hwn a hwa) (hwn b hwb)) (hwn c hwc)) hw1) ?_
      (hwn a hwa) (hwn b hwb) (hwn c hwc) (hFa _ _ (hwn a hwa) (hwn b hwb))
      (hFa _ _ (w.map_add_le (hwn a hwa) (hwn b hwb)) (hwn c hwc))
      (hFa _ _ (w.map_add_le (w.map_add_le (hwn a hwa) (hwn b hwb)) (hwn c hwc)) hw1)
      (hL2 (-c) (neg_ne_zero.mpr hc))
    · rw [AuxNs2233.conv δ D (u 3) a c h2 ha hc (h_step_30864 a) (h_step_30864 c), Valuation.map_neg]
      exact w.map_add_le (w.map_sub_le h_step_30107 (AuxNs2233.aux_le_lem_6887 w (h_step_55639 a hwa) h_step_54800))
        (AuxNs2233.aux_le_lem_6887 w (h_step_34433 c hc) h_step_1421)
    · rw [AuxNs2233.conv δ D (u 3) b c h2 hb hc (h_step_30864 b) (h_step_30864 c), Valuation.map_neg]
      exact w.map_add_le (w.map_sub_le hRb (AuxNs2233.aux_le_lem_6887 w (h_step_55639 b hwb) h_step_54800))
        (AuxNs2233.aux_le_lem_6887 w (h_step_34433 c hc) h_step_52009)
    · rw [AuxNs2233.aux_eq_lem_6068 δ D (u 3) c h2 hc h_step_48837 (h_step_30864 c)]
      exact AuxNs2233.aux_le_lem_6887 w (AuxNs2233.aux_le_lem_2027 w h2 (by rw [mul_one]; exact h_step_41054)) h_step_54800
    · have e : u 3 * D (-a) = -(u 3 * a * (D a / a)) := by rw [h_step_30864]; field_simp
      rw [e, Valuation.map_neg]; exact h_step_1421
    · have e : u 3 * D (-b) = -(u 3 * b * (D b / b)) := by rw [h_step_30864]; field_simp
      rw [e, Valuation.map_neg]; exact h_step_52009
    · exact AuxNs2233.aux_le_lem_2027 w (pow_ne_zero 2 (neg_ne_zero.mpr hc))
        (by rw [mul_one, map_pow]; exact hF.bound (-c))

end aux_sym_5167.aux_sym_6426
