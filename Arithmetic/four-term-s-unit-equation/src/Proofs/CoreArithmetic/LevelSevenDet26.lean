import Proofs.WittSubspace.LevelSevenIrredNatDeg

noncomputable section

namespace Arithmetic2.LevelSeven

open Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Polynomial Equiv
open Classical

namespace CoreArithmeticNs1258

def detDef_26 {F : Type} [Field F] (δ complexAnalyticDef_62 : F → F) (g h : F) : F :=
  (δ g * complexAnalyticDef_62 h - δ h * complexAnalyticDef_62 g) / (g * h) / 2

def polynomial_rings_iff_lem_218 {F : Type} [Field F] (δ q complexAnalyticDef_62 : F → F) (g h : F) : F :=
  detDef_26 δ complexAnalyticDef_62 g h ^ 2 + q g / g ^ 2 * (complexAnalyticDef_62 h / h) ^ 2 + q h / h ^ 2 * (complexAnalyticDef_62 g / g) ^ 2 +
    complexAnalyticDef_62 g / g * (complexAnalyticDef_62 h / h)

lemma zmod_eq_lem_400 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (g h : F) : sum_eq_lem_32 D δ q g h = polynomial_rings_iff_lem_218 δ q D g h := rfl

lemma core_arithmetic_eq_lem_16772 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : combinatoricsGraphDef_306 D δ g h = detDef_26 δ D g h := rfl

lemma sum_eq_of_matrix_lem_2 {F : Type} [Field F] (δ q complexAnalyticDef_62 : F → F) (x0 x1 z : F) (h2 : (2 : F) ≠ 0)
    (h0 : x0 ≠ 0) (h1 : x1 ≠ 0) (hz : z ≠ 0) (hs : x0 + x1 + z = 1)
    (hD : complexAnalyticDef_62 z = -(complexAnalyticDef_62 x0 + complexAnalyticDef_62 x1)) (h_eq_hyp_8532 : complexAnalyticDef_62 (-1) = 0) (hq : q (x0 + x1 + z + -1) = 0)
    (hδ : δ (x0 + x1 + z + -1) = 0) :
    x0 ^ 2 * polynomial_rings_iff_lem_218 δ q complexAnalyticDef_62 x0 z + x1 ^ 2 * polynomial_rings_iff_lem_218 δ q complexAnalyticDef_62 x1 z -
        x0 * x1 * (complexAnalyticDef_62 z / z) * ((complexAnalyticDef_62 x0 / x0 - complexAnalyticDef_62 x1 / x1) + complexAnalyticDef_62 z / z) =
      -((complexAnalyticDef_62 z / z) ^ 2 * (q (x0 + x1) - q x0 - q x1 - x0 * x1 -
          ((δ (x0 + x1) - δ x0 - δ x1) / 2) ^ 2))
      - (complexAnalyticDef_62 z / z) ^ 2 * (q (x0 + x1 + z) - q (x0 + x1) - q z - (x0 + x1) * z -
          ((δ (x0 + x1 + z) - δ (x0 + x1) - δ z) / 2) ^ 2)
      - (complexAnalyticDef_62 z / z) ^ 2 * (q (x0 + x1 + z + -1) - q (x0 + x1 + z) - q (-1) -
          (x0 + x1 + z) * -1 - ((δ (x0 + x1 + z + -1) - δ (x0 + x1 + z) - δ (-1)) / 2) ^ 2)
      - (polynomial_rings_iff_lem_218 δ q complexAnalyticDef_62 (-1) z - (complexAnalyticDef_62 z / z) ^ 2)
      - 2 * (x0 * detDef_26 δ complexAnalyticDef_62 x0 z * (x1 * detDef_26 δ complexAnalyticDef_62 x1 z) + x0 * detDef_26 δ complexAnalyticDef_62 x0 z * (-1 * detDef_26 δ complexAnalyticDef_62 (-1) z)
          + x1 * detDef_26 δ complexAnalyticDef_62 x1 z * (-1 * detDef_26 δ complexAnalyticDef_62 (-1) z)
          - (complexAnalyticDef_62 z / z) ^ 2 * ((δ (x0 + x1) - δ x0 - δ x1) / 2 *
              ((δ (x0 + x1 + z) - δ (x0 + x1) - δ z) / 2)
            + (δ (x0 + x1) - δ x0 - δ x1) / 2 *
              ((δ (x0 + x1 + z + -1) - δ (x0 + x1 + z) - δ (-1)) / 2)
            + (δ (x0 + x1 + z) - δ (x0 + x1) - δ z) / 2 *
              ((δ (x0 + x1 + z + -1) - δ (x0 + x1 + z) - δ (-1)) / 2))
          + q z / z ^ 2 * complexAnalyticDef_62 x0 * complexAnalyticDef_62 x1 + (complexAnalyticDef_62 z / z) ^ 2 * (x0 * x1 + z * (x0 + x1))
          + complexAnalyticDef_62 z / z * x1 * complexAnalyticDef_62 x0) := by
  rw [hq, hδ]
  simp only [polynomial_rings_iff_lem_218, detDef_26, hD, h_eq_hyp_8532]
  obtain rfl : x1 = 1 - x0 - z := by linear_combination hs
  field_simp
  ring

lemma core_arithmetic_eq_lem_7610 {F : Type} [Field F] (δ complexAnalyticDef_62 : F → F) (a b c : F) (h2 : (2 : F) ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hD : complexAnalyticDef_62 c = -(complexAnalyticDef_62 a + complexAnalyticDef_62 b)) :
    b * detDef_26 δ complexAnalyticDef_62 b c + a * detDef_26 δ complexAnalyticDef_62 a c = complexAnalyticDef_62 c / c * ((δ a + δ b + δ c) / 2) := by
  simp only [detDef_26]
  rw [hD]
  field_simp
  ring

lemma conv {F : Type} [Field F] (δ complexAnalyticDef_62 : F → F) (U a c : F) (h2 : (2 : F) ≠ 0)
    (ha : a ≠ 0) (hc : c ≠ 0) (h_eq_hyp_8248 : complexAnalyticDef_62 (-a) = -complexAnalyticDef_62 a) (h_step_hyp_3686 : complexAnalyticDef_62 (-c) = -complexAnalyticDef_62 c) :
    U * (-a * detDef_26 δ complexAnalyticDef_62 (-a) (-c)) = -(U * a * detDef_26 δ complexAnalyticDef_62 a c
      - (δ (-a) + δ a) / 2 * (U * (complexAnalyticDef_62 c / c)) + (δ (-c) + δ c) / 2 / c * (U * a * (complexAnalyticDef_62 a / a))) := by
  simp only [detDef_26, h_eq_hyp_8248, h_step_hyp_3686]
  field_simp
  ring

lemma core_arithmetic_eq_lem_9438 {F : Type} [Field F] (δ complexAnalyticDef_62 : F → F) (U c : F) (h2 : (2 : F) ≠ 0)
    (hc : c ≠ 0) (h_eq_hyp_8532 : complexAnalyticDef_62 (-1) = 0) (h_step_hyp_3686 : complexAnalyticDef_62 (-c) = -complexAnalyticDef_62 c) :
    U * (-1 * detDef_26 δ complexAnalyticDef_62 (-1) (-c)) = δ (-1) / 2 * (U * (complexAnalyticDef_62 c / c)) := by
  simp only [detDef_26, h_eq_hyp_8532, h_step_hyp_3686]
  field_simp
  ring


section
variable {F : Type} [Field F] (w : Valuation F Γ)

lemma core_arithmetic_ne_zero_lem_170 {X Y : F} {r : Γ} (hY : Y ≠ 0) (h : w X ≤ w Y * r) : w (X / Y) ≤ r := by
  have hw : w Y ≠ 0 := (Valuation.ne_zero_iff w).mpr hY
  rw [map_div₀]
  calc w X / w Y = w X * (w Y)⁻¹ := div_eq_mul_inv _ _
    _ ≤ w Y * r * (w Y)⁻¹ := mul_le_mul_left h _
    _ = r := by rw [mul_comm (w Y) r, mul_assoc, mul_inv_cancel₀ hw, mul_one]

lemma core_arithmetic_le_lem_4460 {A B : F} {R : Γ} (hA : w A ≤ 1) (hB : w B ≤ R) : w (A * B) ≤ R := by
  rw [map_mul]
  calc w A * w B ≤ 1 * R := mul_le_mul' hA hB
    _ = R := one_mul R

lemma ArtinGaloisStruct2 {P Q C : F} {R : Γ} (hP : w P ≤ R) (hQ : w Q ≤ R) (hC : w C ≤ 1) :
    w (P * Q * C) ≤ R ^ 2 := by
  rw [map_mul, map_mul, sq]
  calc w P * w Q * w C ≤ R * R * 1 := mul_le_mul' (mul_le_mul' hP hQ) hC
    _ = R * R := mul_one _

lemma combinatorics_graph_prop_of_deriv_coeff_lem (U ω A1 A2 MatrixLinearNs2338 E2 sumDef_200 core_arithmetic_le_lem_1694 h_val_hyp_172 e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_zero_lem_310 d0 d1 x0 x1 z : F) (R : Γ)
    (hω : w (U * ω) ≤ R) (hy0 : w (U * sumDef_200) ≤ R) (hy1 : w (U * core_arithmetic_le_lem_1694) ≤ R) (h_eq_hyp_7082 : w (U * h_val_hyp_172) ≤ R)
    (core_arithmetic_exists_lem_828 : w (U * d0) ≤ R) (core_arithmetic_eq_lem_3242 : w (U * d1) ≤ R) (he1 : w e1 ≤ 1) (matrix_linear_eq_lem_6442 : w e2 ≤ 1)
    (h_eq_hyp_1590 : w matrix_linear_eq_lem_9940 ≤ 1) (hQ : w matrix_linear_eq_zero_lem_310 ≤ 1) (hx0 : w x0 ≤ 1) (hx1 : w x1 ≤ 1) (hz : w z ≤ 1)
    (hA1 : w A1 ≤ w 2) (hA2 : w A2 ≤ w 2) (val_fld_2980 : w MatrixLinearNs2338 ≤ w 2) (hE : w E2 ≤ w 2 * w ω ^ 2) :
    w (U ^ 2 * (-(ω ^ 2 * A1) - ω ^ 2 * A2 - ω ^ 2 * MatrixLinearNs2338 - E2 -
      2 * (sumDef_200 * core_arithmetic_le_lem_1694 + sumDef_200 * h_val_hyp_172 + core_arithmetic_le_lem_1694 * h_val_hyp_172 - ω ^ 2 * (e1 * e2 + e1 * matrix_linear_eq_lem_9940 + e2 * matrix_linear_eq_lem_9940) + matrix_linear_eq_zero_lem_310 * d0 * d1 +
        ω ^ 2 * (x0 * x1 + z * (x0 + x1)) + ω * x1 * d0))) ≤ w 2 * R ^ 2 := by
  have key : U ^ 2 * (-(ω ^ 2 * A1) - ω ^ 2 * A2 - ω ^ 2 * MatrixLinearNs2338 - E2 -
      2 * (sumDef_200 * core_arithmetic_le_lem_1694 + sumDef_200 * h_val_hyp_172 + core_arithmetic_le_lem_1694 * h_val_hyp_172 - ω ^ 2 * (e1 * e2 + e1 * matrix_linear_eq_lem_9940 + e2 * matrix_linear_eq_lem_9940) + matrix_linear_eq_zero_lem_310 * d0 * d1 +
        ω ^ 2 * (x0 * x1 + z * (x0 + x1)) + ω * x1 * d0)) =
      -((U * ω) ^ 2 * A1) - (U * ω) ^ 2 * A2 - (U * ω) ^ 2 * MatrixLinearNs2338 - U ^ 2 * E2 -
      2 * ((U * sumDef_200) * (U * core_arithmetic_le_lem_1694) * 1 + (U * sumDef_200) * (U * h_val_hyp_172) * 1 + (U * core_arithmetic_le_lem_1694) * (U * h_val_hyp_172) * 1
        - (U * ω) * (U * ω) * (e1 * e2 + e1 * matrix_linear_eq_lem_9940 + e2 * matrix_linear_eq_lem_9940) + (U * d0) * (U * d1) * matrix_linear_eq_zero_lem_310
        + (U * ω) * (U * ω) * (x0 * x1 + z * (x0 + x1)) + (U * ω) * (U * d0) * x1) := by ring
  rw [key]
  have hA : ∀ A : F, w A ≤ w 2 → w ((U * ω) ^ 2 * A) ≤ w 2 * R ^ 2 := fun A h => by
    rw [map_mul, map_pow]
    calc w (U * ω) ^ 2 * w A ≤ R ^ 2 * w 2 := mul_le_mul' (pow_le_pow_left' hω 2) h
      _ = w 2 * R ^ 2 := mul_comm _ _
  have h_exp_le_hyp_114 : w (U ^ 2 * E2) ≤ w 2 * R ^ 2 := by
    rw [map_mul, map_pow]
    calc w U ^ 2 * w E2 ≤ w U ^ 2 * (w 2 * w ω ^ 2) := mul_le_mul_right hE _
      _ = w 2 * w (U * ω) ^ 2 := by rw [map_mul, mul_pow]; ac_rfl
      _ ≤ w 2 * R ^ 2 := mul_le_mul_right (pow_le_pow_left' hω 2) _
  have h1 : w (1 : F) ≤ 1 := by rw [map_one]
  have hee : w (e1 * e2 + e1 * matrix_linear_eq_lem_9940 + e2 * matrix_linear_eq_lem_9940) ≤ 1 :=
    w.map_add_le (w.map_add_le (core_arithmetic_le_lem_4460 w he1 matrix_linear_eq_lem_6442) (core_arithmetic_le_lem_4460 w he1 h_eq_hyp_1590)) (core_arithmetic_le_lem_4460 w matrix_linear_eq_lem_6442 h_eq_hyp_1590)
  have hxx : w (x0 * x1 + z * (x0 + x1)) ≤ 1 :=
    w.map_add_le (core_arithmetic_le_lem_4460 w hx0 hx1) (core_arithmetic_le_lem_4460 w hz (w.map_add_le hx0 hx1))
  have hS : w ((U * sumDef_200) * (U * core_arithmetic_le_lem_1694) * 1 + (U * sumDef_200) * (U * h_val_hyp_172) * 1 + (U * core_arithmetic_le_lem_1694) * (U * h_val_hyp_172) * 1
        - (U * ω) * (U * ω) * (e1 * e2 + e1 * matrix_linear_eq_lem_9940 + e2 * matrix_linear_eq_lem_9940) + (U * d0) * (U * d1) * matrix_linear_eq_zero_lem_310
        + (U * ω) * (U * ω) * (x0 * x1 + z * (x0 + x1)) + (U * ω) * (U * d0) * x1) ≤ R ^ 2 :=
    w.map_add_le (w.map_add_le (w.map_add_le (w.map_sub_le (w.map_add_le (w.map_add_le
      (ArtinGaloisStruct2 w hy0 hy1 h1) (ArtinGaloisStruct2 w hy0 h_eq_hyp_7082 h1)) (ArtinGaloisStruct2 w hy1 h_eq_hyp_7082 h1)) (ArtinGaloisStruct2 w hω hω hee))
      (ArtinGaloisStruct2 w core_arithmetic_exists_lem_828 core_arithmetic_eq_lem_3242 hQ)) (ArtinGaloisStruct2 w hω hω hxx)) (ArtinGaloisStruct2 w hω core_arithmetic_exists_lem_828 hx1)
  have h_step_hyp_6958 : w (2 * ((U * sumDef_200) * (U * core_arithmetic_le_lem_1694) * 1 + (U * sumDef_200) * (U * h_val_hyp_172) * 1 + (U * core_arithmetic_le_lem_1694) * (U * h_val_hyp_172) * 1
        - (U * ω) * (U * ω) * (e1 * e2 + e1 * matrix_linear_eq_lem_9940 + e2 * matrix_linear_eq_lem_9940) + (U * d0) * (U * d1) * matrix_linear_eq_zero_lem_310
        + (U * ω) * (U * ω) * (x0 * x1 + z * (x0 + x1)) + (U * ω) * (U * d0) * x1)) ≤
      w 2 * R ^ 2 := by
    rw [map_mul]; exact mul_le_mul_right hS _
  exact w.map_sub_le (w.map_sub_le (w.map_sub_le (w.map_sub_le
    (by rw [Valuation.map_neg]; exact hA A1 hA1) (hA A2 hA2)) (hA MatrixLinearNs2338 val_fld_2980)) h_exp_le_hyp_114) h_step_hyp_6958

end

end CoreArithmeticNs1258

theorem CoreArithmeticNs1258 : IsMatrixLinearEqPred122 := by
  intro hL K F _ _ _ _ _ D u hs w δ q core_arithmetic_exists_lem_718 hA hF hmax
  have hL2 : ∀ h : F, h ≠ 0 → w (sum_eq_lem_32 D δ q (-1) h - artinGaloisDef_26 D h ^ 2) ≤ w 2 * w (artinGaloisDef_26 D h) ^ 2 :=
    fun h hh => (hL K F D u hs w δ q core_arithmetic_exists_lem_718 hA hF 1 h 1 one_ne_zero hh one_ne_zero).2.1
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hU : u 3 ≠ 0 := hs.ne 3
  have hle : ∀ i, w (u i) ≤ w (u 3) := fun i => by
    rw [hmax]; exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hs.eq
  have h_step_hyp_24772 : ∀ g h : F, w (δ (g + h) - δ g - δ h) ≤ w 2 * max (w g) (w h) := fun g h => by
    have := hA.add g h; rwa [Nat.cast_ofNat] at this
  have h_step_hyp_25194 : ∀ g h : F, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := fun g h => by
    have := hA.mul g h; rwa [Nat.cast_ofNat] at this
  have prop_fld_1244 : δ 0 = 0 := by
    have h := h_step_hyp_25194 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
    exact (Valuation.zero_iff w).mp (le_antisymm h zero_le')
  have hδ1 : w (δ 1) ≤ w 2 := by
    have h := h_step_hyp_25194 1 1
    simp only [map_one, mul_one, one_mul] at h
    have h' : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [h', Valuation.map_neg] at h
  have h_step_hyp_46482 : w (δ (-1)) ≤ w 2 := by
    have h := h_step_hyp_24772 1 (-1)
    rw [add_neg_cancel, prop_fld_1244, Valuation.map_neg, map_one, max_self, mul_one] at h
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]; exact w.map_sub_le (by rw [Valuation.map_neg]; exact h) hδ1
  have polynomial_rings_eq_lem_1442 : q 0 = 0 := by
    have h := hF.bound 0
    rw [map_zero, zero_pow two_ne_zero] at h
    exact (Valuation.zero_iff w).mp (le_antisymm h zero_le')
  have hμ : ∀ g, w (δ (-g) + δ g) ≤ w 2 * w g := fun g => by
    have h := h_step_hyp_25194 (-1) g
    rw [neg_one_mul, Valuation.map_neg, map_one, one_mul] at h
    have e : δ (-g) + δ g = (δ (-g) - -1 * δ g - g * δ (-1)) + g * δ (-1) := by ring
    rw [e]; refine w.map_add_le h ?_
    rw [map_mul]
    calc w g * w (δ (-1)) ≤ w g * w 2 := mul_le_mul_right h_step_hyp_46482 _
      _ = w 2 * w g := mul_comm _ _
  have h_step_hyp_44994 : ∀ g h : F, w g ≤ 1 → w h ≤ 1 → w (δ (g + h) - δ g - δ h) ≤ w 2 := fun g h hg hh =>
    calc _ ≤ w 2 * max (w g) (w h) := h_step_hyp_24772 g h
      _ ≤ w 2 * 1 := mul_le_mul_right (max_le hg hh) _
      _ = w 2 := mul_one _
  have he : ∀ g h : F, w g ≤ 1 → w h ≤ 1 → w ((δ (g + h) - δ g - δ h) / 2) ≤ 1 :=
    fun g h hg hh => CoreArithmeticNs1258.core_arithmetic_ne_zero_lem_170 w h2 (by rw [mul_one]; exact h_step_hyp_44994 g h hg hh)
  have hFa : ∀ g h : F, w g ≤ 1 → w h ≤ 1 →
      w (q (g + h) - q g - q h - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2) ≤ w 2 :=
    fun g h hg hh => calc _ ≤ w 2 * max (w g) (w h) ^ 2 := hF.add g h
      _ ≤ w 2 * 1 := mul_le_mul_right (pow_le_one' (max_le hg hh) 2) _
      _ = w 2 := mul_one _
  have h_eq_hyp_8532 : D (-1 : F) = 0 := by rw [map_neg, Derivation.map_one_eq_zero, neg_zero]
  have h_exists_hyp_264 : ∀ g : F, D (-g) = -D g := fun g => map_neg D g
  have h_log_height_hyp_38 : complexAnalyticDef_2 D δ q u = sum_eq_lem_32 D δ q (-(u 1 / u 3)) (-(u 2 / u 3)) := by simp only [complexAnalyticDef_2, neg_div]
  have s2 : (swap (0 : Fin 4) 1) 2 = 2 := by decide
  have witt_subspace_eq_lem_2272 : (swap (0 : Fin 4) 1) 3 = 3 := by decide
  have h_step_hyp_8682 : complexAnalyticDef_2 D δ q (u ∘ swap 0 1) = sum_eq_lem_32 D δ q (-(u 0 / u 3)) (-(u 2 / u 3)) := by
    simp only [complexAnalyticDef_2, Function.comp_apply, swap_apply_right, s2, witt_subspace_eq_lem_2272, neg_div]
  have h_step_hyp_35230 : u 0 / u 1 = u 0 / u 3 / (u 1 / u 3) := by field_simp
  rw [h_log_height_hyp_38, h_step_hyp_8682, show artinGaloisDef_1432 D u = artinGaloisDef_26 D (u 0 / u 1) + artinGaloisDef_26 D (u 2 / u 3) from rfl, h_step_hyp_35230]
  have hu0 : u 0 = u 3 * (u 0 / u 3) := by field_simp
  have hu1 : u 1 = u 3 * (u 1 / u 3) := by field_simp
  have hu2 : u 2 = u 3 * (u 2 / u 3) := by field_simp
  have hwa : w (u 0 / u 3) ≤ 1 := CoreArithmeticNs1258.core_arithmetic_ne_zero_lem_170 w hU (by rw [mul_one]; exact hle 0)
  have hwb : w (u 1 / u 3) ≤ 1 := CoreArithmeticNs1258.core_arithmetic_ne_zero_lem_170 w hU (by rw [mul_one]; exact hle 1)
  have hwc : w (u 2 / u 3) ≤ 1 := CoreArithmeticNs1258.core_arithmetic_ne_zero_lem_170 w hU (by rw [mul_one]; exact hle 2)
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
  have h_sum_hyp_26 : D c = -(D a + D b) := by
    have h := congrArg D habc
    rw [map_add, map_add, h_eq_hyp_8532] at h
    linear_combination h
  have hwn : ∀ g : F, w g ≤ 1 → w (-g) ≤ 1 := fun g hg => by rwa [Valuation.map_neg]
  have hw1 : w (-1 : F) ≤ 1 := by rw [Valuation.map_neg, map_one]
  have h_eq_hyp_5188 : w (u 3 * a * CoreArithmeticNs1258.detDef_26 δ D a c) ≤ max (max (w (u 3 * b) * size D w δ b c)
      (w (u 3 * a) * size D w δ a c)) (w (u 3 * artinGaloisDef_26 D c)) := by
    calc w (u 3 * a * CoreArithmeticNs1258.detDef_26 δ D a c) = w (u 3 * a) * w (combinatoricsGraphDef_306 D δ a c) := map_mul _ _ _
      _ ≤ w (u 3 * a) * size D w δ a c := mul_le_mul_right (le_max_left _ _) _
      _ ≤ _ := le_max_of_le_left (le_max_right _ _)
  have hRb : w (u 3 * b * CoreArithmeticNs1258.detDef_26 δ D b c) ≤ max (max (w (u 3 * b) * size D w δ b c)
      (w (u 3 * a) * size D w δ a c)) (w (u 3 * artinGaloisDef_26 D c)) := by
    calc w (u 3 * b * CoreArithmeticNs1258.detDef_26 δ D b c) = w (u 3 * b) * w (combinatoricsGraphDef_306 D δ b c) := map_mul _ _ _
      _ ≤ w (u 3 * b) * size D w δ b c := mul_le_mul_right (le_max_left _ _) _
      _ ≤ _ := le_max_of_le_left (le_max_left _ _)
  have h_step_hyp_1636 : w (u 3 * a * (D a / a)) ≤ max (max (w (u 3 * b) * size D w δ b c)
      (w (u 3 * a) * size D w δ a c)) (w (u 3 * artinGaloisDef_26 D c)) := by
    calc w (u 3 * a * (D a / a)) = w (u 3 * a) * w (artinGaloisDef_26 D a) := map_mul _ _ _
      _ ≤ w (u 3 * a) * size D w δ a c :=
        mul_le_mul_right (le_max_of_le_right (le_max_left _ _)) _
      _ ≤ _ := le_max_of_le_left (le_max_right _ _)
  have h_step_hyp_58756 : w (u 3 * b * (D b / b)) ≤ max (max (w (u 3 * b) * size D w δ b c)
      (w (u 3 * a) * size D w δ a c)) (w (u 3 * artinGaloisDef_26 D c)) := by
    calc w (u 3 * b * (D b / b)) = w (u 3 * b) * w (artinGaloisDef_26 D b) := map_mul _ _ _
      _ ≤ w (u 3 * b) * size D w δ b c :=
        mul_le_mul_right (le_max_of_le_right (le_max_left _ _)) _
      _ ≤ _ := le_max_of_le_left (le_max_left _ _)
  have h_mem_hyp_4262 : w (u 3 * (D c / c)) ≤ max (max (w (u 3 * b) * size D w δ b c)
      (w (u 3 * a) * size D w δ a c)) (w (u 3 * artinGaloisDef_26 D c)) := le_max_right _ _
  have h_le_hyp_15306 : ∀ g, w g ≤ 1 → w ((δ (-g) + δ g) / 2) ≤ 1 := fun g hg =>
    CoreArithmeticNs1258.core_arithmetic_ne_zero_lem_170 w h2 (le_trans (hμ g)
      (by rw [mul_one]; exact mul_le_mul_right hg _ |>.trans (le_of_eq (mul_one _))))
  have h_step_hyp_38966 : ∀ g, g ≠ 0 → w ((δ (-g) + δ g) / 2 / g) ≤ 1 := fun g hg =>
    CoreArithmeticNs1258.core_arithmetic_ne_zero_lem_170 w hg (by rw [mul_one]; exact CoreArithmeticNs1258.core_arithmetic_ne_zero_lem_170 w h2 (hμ g))
  refine ⟨?_, ?_⟩
  ·
    have linear_recurrence_eq_lem_486 : u 3 * b * combinatoricsGraphDef_306 D δ b c + u 3 * a * combinatoricsGraphDef_306 D δ a c =
        u 3 * artinGaloisDef_26 D c * ((δ a + δ b + δ c) / 2) := by
      rw [CoreArithmeticNs1258.core_arithmetic_eq_lem_16772, CoreArithmeticNs1258.core_arithmetic_eq_lem_16772, mul_assoc, mul_assoc, ← mul_add,
        CoreArithmeticNs1258.core_arithmetic_eq_lem_7610 δ D a b c h2 ha hb hc h_sum_hyp_26]
      simp only [artinGaloisDef_26]; ring
    have e : δ a + δ b + δ c = -(δ (a + b) - δ a - δ b) - (δ (a + b + c) - δ (a + b) - δ c) +
        δ (-1) := by rw [← habc]; ring
    have hS : w ((δ a + δ b + δ c) / 2) ≤ 1 := by
      refine CoreArithmeticNs1258.core_arithmetic_ne_zero_lem_170 w h2 ?_
      rw [mul_one, e]
      refine w.map_add_le (w.map_sub_le ?_ (h_step_hyp_44994 _ _ (w.map_add_le hwa hwb) hwc)) h_step_hyp_46482
      rw [Valuation.map_neg]; exact h_step_hyp_44994 _ _ hwa hwb
    rw [linear_recurrence_eq_lem_486, map_mul]
    calc w (u 3 * artinGaloisDef_26 D c) * w ((δ a + δ b + δ c) / 2) ≤ w (u 3 * artinGaloisDef_26 D c) * 1 :=
        mul_le_mul_right hS _
      _ = w (u 3 * artinGaloisDef_26 D c) := mul_one _
  ·
    have h_step_hyp_24830 : artinGaloisDef_26 D (a / b) = D a / a - D b / b := by
      simp only [artinGaloisDef_26]; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
    have matrix_linear_le_lem_506 : (u 3 * b) ^ 2 * sum_eq_lem_32 D δ q (-b) (-c) + (u 3 * a) ^ 2 * sum_eq_lem_32 D δ q (-a) (-c) -
        u 3 * a * (u 3 * b) * artinGaloisDef_26 D c * (artinGaloisDef_26 D (a / b) + artinGaloisDef_26 D c) =
        u 3 ^ 2 * ((-a) ^ 2 * CoreArithmeticNs1258.polynomial_rings_iff_lem_218 δ q D (-a) (-c) +
          (-b) ^ 2 * CoreArithmeticNs1258.polynomial_rings_iff_lem_218 δ q D (-b) (-c) -
          -a * -b * (D (-c) / -c) * ((D (-a) / -a - D (-b) / -b) + D (-c) / -c)) := by
      rw [CoreArithmeticNs1258.zmod_eq_lem_400, CoreArithmeticNs1258.zmod_eq_lem_400, h_step_hyp_24830]; simp only [artinGaloisDef_26, h_exists_hyp_264, neg_div_neg_eq]; ring
    have hs' : -a + -b + -c = 1 := by linear_combination -habc
    have h_step_hyp_21172 : -a + -b + -c + -1 = 0 := by linear_combination -habc
    rw [matrix_linear_le_lem_506, CoreArithmeticNs1258.sum_eq_of_matrix_lem_2 δ q D (-a) (-b) (-c) h2 (neg_ne_zero.mpr ha) (neg_ne_zero.mpr hb)
      (neg_ne_zero.mpr hc) hs' (by rw [h_exists_hyp_264, h_exists_hyp_264, h_exists_hyp_264, h_sum_hyp_26]; ring) h_eq_hyp_8532 (by rw [h_step_hyp_21172, polynomial_rings_eq_lem_1442])
      (by rw [h_step_hyp_21172, prop_fld_1244])]
    have hωc : D (-c) / -c = D c / c := by rw [h_exists_hyp_264, neg_div_neg_eq]
    refine CoreArithmeticNs1258.combinatorics_graph_prop_of_deriv_coeff_lem w (u 3) (D (-c) / -c) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by rw [hωc]; exact h_mem_hyp_4262) ?_ ?_ ?_ ?_ ?_ (he _ _ (hwn a hwa) (hwn b hwb))
      (he _ _ (w.map_add_le (hwn a hwa) (hwn b hwb)) (hwn c hwc))
      (he _ _ (w.map_add_le (w.map_add_le (hwn a hwa) (hwn b hwb)) (hwn c hwc)) hw1) ?_
      (hwn a hwa) (hwn b hwb) (hwn c hwc) (hFa _ _ (hwn a hwa) (hwn b hwb))
      (hFa _ _ (w.map_add_le (hwn a hwa) (hwn b hwb)) (hwn c hwc))
      (hFa _ _ (w.map_add_le (w.map_add_le (hwn a hwa) (hwn b hwb)) (hwn c hwc)) hw1)
      (hL2 (-c) (neg_ne_zero.mpr hc))
    · rw [CoreArithmeticNs1258.conv δ D (u 3) a c h2 ha hc (h_exists_hyp_264 a) (h_exists_hyp_264 c), Valuation.map_neg]
      exact w.map_add_le (w.map_sub_le h_eq_hyp_5188 (CoreArithmeticNs1258.core_arithmetic_le_lem_4460 w (h_le_hyp_15306 a hwa) h_mem_hyp_4262))
        (CoreArithmeticNs1258.core_arithmetic_le_lem_4460 w (h_step_hyp_38966 c hc) h_step_hyp_1636)
    · rw [CoreArithmeticNs1258.conv δ D (u 3) b c h2 hb hc (h_exists_hyp_264 b) (h_exists_hyp_264 c), Valuation.map_neg]
      exact w.map_add_le (w.map_sub_le hRb (CoreArithmeticNs1258.core_arithmetic_le_lem_4460 w (h_le_hyp_15306 b hwb) h_mem_hyp_4262))
        (CoreArithmeticNs1258.core_arithmetic_le_lem_4460 w (h_step_hyp_38966 c hc) h_step_hyp_58756)
    · rw [CoreArithmeticNs1258.core_arithmetic_eq_lem_9438 δ D (u 3) c h2 hc h_eq_hyp_8532 (h_exists_hyp_264 c)]
      exact CoreArithmeticNs1258.core_arithmetic_le_lem_4460 w (CoreArithmeticNs1258.core_arithmetic_ne_zero_lem_170 w h2 (by rw [mul_one]; exact h_step_hyp_46482)) h_mem_hyp_4262
    · have e : u 3 * D (-a) = -(u 3 * a * (D a / a)) := by rw [h_exists_hyp_264]; field_simp
      rw [e, Valuation.map_neg]; exact h_step_hyp_1636
    · have e : u 3 * D (-b) = -(u 3 * b * (D b / b)) := by rw [h_exists_hyp_264]; field_simp
      rw [e, Valuation.map_neg]; exact h_step_hyp_58756
    · exact CoreArithmeticNs1258.core_arithmetic_ne_zero_lem_170 w (pow_ne_zero 2 (neg_ne_zero.mpr hc))
        (by rw [mul_one, map_pow]; exact hF.bound (-c))

end Arithmetic2.LevelSeven
