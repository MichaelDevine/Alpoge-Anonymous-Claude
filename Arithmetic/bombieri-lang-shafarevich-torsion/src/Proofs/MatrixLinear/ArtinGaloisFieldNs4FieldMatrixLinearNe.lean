import Mathlib
import Proofs.ArtinGalois.MRingMatrix336

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.M.ArtinGaloisFieldNs4

open Matrix

noncomputable section

def IsMatrixLinearNeZeroPred28 : Prop :=
  ∀ (ackermannBound K : Type) [Field ackermannBound] [CharZero ackermannBound] [Field K] [Algebra ackermannBound K]
    (s : K) (mvpoly_poly_det_exists_lem_2 : Derivation ackermannBound K K) (l : K), MatrixLinearNs708 s mvpoly_poly_det_exists_lem_2 l →
    ∀ r : K, 2 * l * (l - 1) * mvpoly_poly_det_exists_lem_2 r + mvpoly_poly_det_exists_lem_2 l * (l ^ 2 - l + r ^ 2) ≠ 0

section Field

variable {ackermannBound K : Type*} [Field ackermannBound] [Field K] [Algebra ackermannBound K]

def matrix_linear_le_of_matrix_lem_2 (n m : Fin 3 → K) : Fin 3 → K :=
  ![2 * (n 1 * m 0 - n 0 * m 1), n 2 * m 0 - n 0 * m 2, 2 * (n 2 * m 1 - n 1 * m 2)]

def matrixLinearDef_926 (n m p : Fin 3 → K) : K :=
  n 0 * (m 1 * p 2 - m 2 * p 1) - n 1 * (m 0 * p 2 - m 2 * p 0) + n 2 * (m 0 * p 1 - m 1 * p 0)

theorem matrix_linear_eq_zero_lem_1570 (mvpoly_poly_det_exists_lem_2 : Derivation ackermannBound K K) : mvpoly_poly_det_exists_lem_2 (2 : K) = 0 := by
  simpa using mvpoly_poly_det_exists_lem_2.map_natCast 2

theorem matrix_linear_eq_lem_4012 (mvpoly_poly_det_exists_lem_2 : Derivation ackermannBound K K) (l : K) (n : Fin 3 → K) :
    matrixDef_160 mvpoly_poly_det_exists_lem_2 l n 0 = mvpoly_poly_det_exists_lem_2 (n 0) - mvpoly_poly_det_exists_lem_2 l * (2 * AbelianHeightsNs446.a l * n 1) ∧
    matrixDef_160 mvpoly_poly_det_exists_lem_2 l n 1 = mvpoly_poly_det_exists_lem_2 (n 1) - mvpoly_poly_det_exists_lem_2 l * (-(1 / 2) * n 0 + AbelianHeightsNs446.a l * n 2) ∧
    matrixDef_160 mvpoly_poly_det_exists_lem_2 l n 2 = mvpoly_poly_det_exists_lem_2 (n 2) - mvpoly_poly_det_exists_lem_2 l * (-(2 * (1 / 2)) * n 1) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [matrixDef_160, matrixDef_876, matrixDef_336, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem matrix_linear_eq_lem_2182 (mvpoly_poly_det_exists_lem_2 : Derivation ackermannBound K K) (l : K) (n m : Fin 3 → K) :
    matrixDef_160 mvpoly_poly_det_exists_lem_2 l (matrix_linear_le_of_matrix_lem_2 n m) = matrix_linear_le_of_matrix_lem_2 (matrixDef_160 mvpoly_poly_det_exists_lem_2 l n) m + matrix_linear_le_of_matrix_lem_2 n (matrixDef_160 mvpoly_poly_det_exists_lem_2 l m) := by
  obtain ⟨a0, a1, a2⟩ := matrix_linear_eq_lem_4012 mvpoly_poly_det_exists_lem_2 l (matrix_linear_le_of_matrix_lem_2 n m)
  obtain ⟨n0, n1, polynomial_rings_not_lem_24⟩ := matrix_linear_eq_lem_4012 mvpoly_poly_det_exists_lem_2 l n
  obtain ⟨m0, m1, log_sum_prod_exists_lem⟩ := matrix_linear_eq_lem_4012 mvpoly_poly_det_exists_lem_2 l m
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue] at a0 ⊢
    rw [a0]; simp only [matrix_linear_le_of_matrix_lem_2, Pi.add_apply, n0, n1, m0, m1]
    simp [Derivation.leibniz, matrix_linear_eq_zero_lem_1570]; ring
  · simp only [Fin.mk_one, Fin.isValue] at a1 ⊢
    rw [a1]; simp only [matrix_linear_le_of_matrix_lem_2, Pi.add_apply, n0, n1, polynomial_rings_not_lem_24, m0, m1, log_sum_prod_exists_lem]
    simp [Derivation.leibniz, matrix_linear_eq_zero_lem_1570]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue] at a2 ⊢
    rw [a2]; simp only [matrix_linear_le_of_matrix_lem_2, Pi.add_apply, n1, polynomial_rings_not_lem_24, m1, log_sum_prod_exists_lem]
    simp [Derivation.leibniz, matrix_linear_eq_zero_lem_1570]; ring

theorem matrix_linear_eq_zero_lem_950 (n : Fin 3 → K) : matrix_linear_le_of_matrix_lem_2 n n = 0 := by
  funext i; fin_cases i <;> simp [matrix_linear_le_of_matrix_lem_2, mul_comm]

theorem matrix_linear_exists_lem_1500 (n m p : Fin 3 → K) : matrix_linear_le_of_matrix_lem_2 (matrix_linear_le_of_matrix_lem_2 n m) (matrix_linear_le_of_matrix_lem_2 n p) = (-4 * matrixLinearDef_926 n m p) • n := by
  funext i; fin_cases i <;> simp [matrix_linear_le_of_matrix_lem_2, matrixLinearDef_926] <;> ring

theorem matrix_linear_eq_lem_2658 [CharZero K] {n m : Fin 3 → K} (hn : n ≠ 0) (h : matrix_linear_le_of_matrix_lem_2 n m = 0) : ∃ β : K, m = β • n := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [matrix_linear_le_of_matrix_lem_2] at h0 h1 h2
  by_cases e0 : n 0 = 0
  · by_cases e1 : n 1 = 0
    · have e2 : n 2 ≠ 0 := by
        intro e2; apply hn; funext i; fin_cases i <;> simp [e0, e1, e2]
      refine ⟨m 2 / n 2, ?_⟩
      funext i; fin_cases i <;> simp <;> field_simp <;> (first | (simp_all; done) | linear_combination h0 | linear_combination -h0 | linear_combination h1 | linear_combination -h1 | linear_combination h2 | linear_combination -h2)
    · refine ⟨m 1 / n 1, ?_⟩
      funext i; fin_cases i <;> simp <;> field_simp <;> (first | (simp_all; done) | linear_combination h0 | linear_combination -h0 | linear_combination h1 | linear_combination -h1 | linear_combination h2 | linear_combination -h2)
  · refine ⟨m 0 / n 0, ?_⟩
    funext i; fin_cases i <;> simp <;> field_simp <;> (first | (simp_all; done) | linear_combination h0 | linear_combination -h0 | linear_combination h1 | linear_combination -h1 | linear_combination h2 | linear_combination -h2)

theorem det_eq_lem_98 (mvpoly_poly_det_exists_lem_2 : Derivation ackermannBound K K) (l : K) (n : Fin 3 → K) :
    (matrixDef_324 mvpoly_poly_det_exists_lem_2 l n).det = matrixLinearDef_926 n (matrixDef_160 mvpoly_poly_det_exists_lem_2 l n) (matrixDef_160 mvpoly_poly_det_exists_lem_2 l (matrixDef_160 mvpoly_poly_det_exists_lem_2 l n)) := by
  simp [matrixDef_324, Matrix.det_fin_three, matrixLinearDef_926]; ring

theorem matrix_linear_eq_lem_1382 [CharZero K] (mvpoly_poly_det_exists_lem_2 : Derivation ackermannBound K K) (l : K) (n : Fin 3 → K) (hn : n ≠ 0)
    (hd : matrixLinearDef_926 n (matrixDef_160 mvpoly_poly_det_exists_lem_2 l n) (matrixDef_160 mvpoly_poly_det_exists_lem_2 l (matrixDef_160 mvpoly_poly_det_exists_lem_2 l n)) = 0) :
    ∃ v : Fin 3 → K, v ≠ 0 ∧ ∃ β : K, matrixDef_160 mvpoly_poly_det_exists_lem_2 l v = β • v := by
  by_cases hc : matrix_linear_le_of_matrix_lem_2 n (matrixDef_160 mvpoly_poly_det_exists_lem_2 l n) = 0
  · obtain ⟨β, hβ⟩ := matrix_linear_eq_lem_2658 hn hc
    exact ⟨n, hn, β, hβ⟩
  · refine ⟨_, hc, ?_⟩
    apply matrix_linear_eq_lem_2658 hc
    rw [matrix_linear_eq_lem_2182, matrix_linear_eq_zero_lem_950, zero_add, matrix_linear_exists_lem_1500, hd]; simp

end Field

section Main

variable {ackermannBound K : Type*} [Field ackermannBound] [Field K] [Algebra ackermannBound K] [CharZero K]

theorem matrix_linear_eq_lem_7456 (mvpoly_poly_det_exists_lem_2 : Derivation ackermannBound K K) (x y z : K) :
    mvpoly_poly_det_exists_lem_2 (x * y * z) = mvpoly_poly_det_exists_lem_2 x * y * z + x * mvpoly_poly_det_exists_lem_2 y * z + x * y * mvpoly_poly_det_exists_lem_2 z := by
  simp [Derivation.leibniz]; ring

theorem matrix_linear_eq_zero_lem_82 (mvpoly_poly_det_exists_lem_2 : Derivation ackermannBound K K) : mvpoly_poly_det_exists_lem_2 ((2 : K)⁻¹) = 0 := by
  rw [Derivation.leibniz_inv, matrix_linear_eq_zero_lem_1570]; simp

theorem matrix_linear_eq_lem_10298 (mvpoly_poly_det_exists_lem_2 : Derivation ackermannBound K K) (l β : K) (v : Fin 3 → K)
    (core_arithmetic_eq_lem_15176 : matrixDef_160 mvpoly_poly_det_exists_lem_2 l v = β • v) :
    mvpoly_poly_det_exists_lem_2 (v 0) = β * v 0 + mvpoly_poly_det_exists_lem_2 l * (2 * AbelianHeightsNs446.a l * v 1) ∧
    mvpoly_poly_det_exists_lem_2 (v 1) = β * v 1 + mvpoly_poly_det_exists_lem_2 l * (-(2⁻¹) * v 0 + AbelianHeightsNs446.a l * v 2) ∧
    mvpoly_poly_det_exists_lem_2 (v 2) = β * v 2 - mvpoly_poly_det_exists_lem_2 l * v 1 := by
  obtain ⟨e0, e1, e2⟩ := matrix_linear_eq_lem_4012 mvpoly_poly_det_exists_lem_2 l v
  have h0 := congrFun core_arithmetic_eq_lem_15176 0
  have h1 := congrFun core_arithmetic_eq_lem_15176 1
  have h2 := congrFun core_arithmetic_eq_lem_15176 2
  simp only [Pi.smul_apply, smul_eq_mul] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h0 - e0
  · linear_combination h1 - e1
  · linear_combination h2 - e2

theorem artin_galois_ne_zero_lem_818 {l : K} (h_ne_zero_hyp_608 : l ≠ 0) (val_fld_1682 : l ≠ 1) : AbelianHeightsNs446.a l ≠ 0 := by
  have : l - 1 ≠ 0 := sub_ne_zero.mpr val_fld_1682
  simp [AbelianHeightsNs446.a, h_ne_zero_hyp_608, this]

theorem matrix_linear_ne_zero_lem_866 {l : K} (h_ne_zero_hyp_608 : l ≠ 0) (val_fld_1682 : l ≠ 1) : 2 * l * (l - 1) * AbelianHeightsNs446.a l = 1 := by
  have : l - 1 ≠ 0 := sub_ne_zero.mpr val_fld_1682
  simp only [AbelianHeightsNs446.a]; field_simp

theorem matrix_linear_ne_zero_lem_608 (mvpoly_poly_det_exists_lem_2 : Derivation ackermannBound K K) (l β : K) (v : Fin 3 → K) (hdl : mvpoly_poly_det_exists_lem_2 l ≠ 0)
    (h_ne_zero_hyp_608 : l ≠ 0) (val_fld_1682 : l ≠ 1) (abs_sum_le_lem_246 : v ≠ 0) (core_arithmetic_eq_lem_15176 : matrixDef_160 mvpoly_poly_det_exists_lem_2 l v = β • v) : v 0 ≠ 0 := by
  obtain ⟨h0, h1, _⟩ := matrix_linear_eq_lem_10298 mvpoly_poly_det_exists_lem_2 l β v core_arithmetic_eq_lem_15176
  have ha := artin_galois_ne_zero_lem_818 h_ne_zero_hyp_608 val_fld_1682
  intro e0
  rw [e0] at h0 h1
  simp only [map_zero, mul_zero, zero_add] at h0
  have e1 : v 1 = 0 := by
    rcases mul_eq_zero.mp h0.symm with h | h
    · exact absurd h hdl
    · simpa [ha] using h
  rw [e1] at h1
  simp only [map_zero, mul_zero, zero_add, neg_mul] at h1
  have e2 : v 2 = 0 := by
    rcases mul_eq_zero.mp h1.symm with h | h
    · exact absurd h hdl
    · simpa [ha] using h
  apply abs_sum_le_lem_246; funext i; fin_cases i <;> simp [e0, e1, e2]

theorem matrix_linear_eq_lem_6080 (mvpoly_poly_det_exists_lem_2 : Derivation ackermannBound K K) (l β : K) (v : Fin 3 → K) (core_arithmetic_eq_lem_15176 : matrixDef_160 mvpoly_poly_det_exists_lem_2 l v = β • v) :
    mvpoly_poly_det_exists_lem_2 (v 1 * v 1 - v 0 * v 2) = 2 * β * (v 1 * v 1 - v 0 * v 2) := by
  obtain ⟨h0, h1, h2⟩ := matrix_linear_eq_lem_10298 mvpoly_poly_det_exists_lem_2 l β v core_arithmetic_eq_lem_15176
  simp only [map_sub, Derivation.leibniz, smul_eq_mul, h0, h1, h2]; ring

theorem matrix_linear_not_lem_20 (hM2 : CoreArithmeticNs180) (ackermannBound K : Type) [Field ackermannBound] [CharZero ackermannBound] [Field K]
    [Algebra ackermannBound K] (s : K) (mvpoly_poly_det_exists_lem_2 : Derivation ackermannBound K K) (l : K) (hS : MatrixLinearNs708 s mvpoly_poly_det_exists_lem_2 l) (β : K)
    (v : Fin 3 → K) (abs_sum_le_lem_246 : v ≠ 0) (core_arithmetic_eq_lem_15176 : matrixDef_160 mvpoly_poly_det_exists_lem_2 l v = β • v)
    (hq : v 1 * v 1 - v 0 * v 2 ≠ 0) : False := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ackermannBound K).injective
  obtain ⟨matrix_linear_mem_lem_1702, hfin, hdl, h_ne_zero_hyp_608, val_fld_1682⟩ := hS
  have he := matrix_linear_ne_zero_lem_608 mvpoly_poly_det_exists_lem_2 l β v hdl h_ne_zero_hyp_608 val_fld_1682 abs_sum_le_lem_246 core_arithmetic_eq_lem_15176
  obtain ⟨h0, h1, h2⟩ := matrix_linear_eq_lem_10298 mvpoly_poly_det_exists_lem_2 l β v core_arithmetic_eq_lem_15176
  set sumDef_142 := (v 1 * v 1 - v 0 * v 2)⁻¹ with h_ideal_mem_hyp_54
  have h_step_hyp_46650 : mvpoly_poly_det_exists_lem_2 sumDef_142 = -2 * β * sumDef_142 := by
    rw [h_ideal_mem_hyp_54, Derivation.leibniz_inv, matrix_linear_eq_lem_6080 mvpoly_poly_det_exists_lem_2 l β v core_arithmetic_eq_lem_15176, smul_eq_mul]
    field_simp
  set w : Fin 3 → K := ![-(v 2) * 2⁻¹, v 1, -(v 0) * 2⁻¹] with hw
  let Ψ : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j => v i * w j * sumDef_142
  have hΨ : Ψ.map mvpoly_poly_det_exists_lem_2 = mvpoly_poly_det_exists_lem_2 l • (matrixDef_876 l * Ψ) - mvpoly_poly_det_exists_lem_2 l • (Ψ * matrixDef_876 l) := by
    have h_step_hyp_11838 : ∀ i j, Ψ i j = v i * w j * sumDef_142 := fun _ _ => rfl
    have hw0 : w 0 = -(v 2) * 2⁻¹ := rfl
    have hw1 : w 1 = v 1 := rfl
    have core_arithmetic_exists_lem_718 : w 2 = -(v 0) * 2⁻¹ := rfl
    ext i j
    rw [Matrix.map_apply, h_step_hyp_11838]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three, h_step_hyp_11838,
      smul_eq_mul, matrix_linear_eq_lem_7456]
    fin_cases i <;> fin_cases j <;>
      simp [matrixDef_876, matrixDef_336, hw0, hw1, core_arithmetic_exists_lem_718, Derivation.leibniz, matrix_linear_eq_zero_lem_82, h0, h1, h2, h_step_hyp_46650] <;> ring
  have := hM2 ackermannBound K s mvpoly_poly_det_exists_lem_2 l l ⟨matrix_linear_mem_lem_1702, hfin, hdl, h_ne_zero_hyp_608, val_fld_1682⟩ h_ne_zero_hyp_608 val_fld_1682 Ψ hΨ
  have e : Ψ 0 2 = v 0 * (-(v 0) * 2⁻¹) * sumDef_142 := rfl
  rw [e] at this
  have h_ne_zero_hyp_1956 : sumDef_142 ≠ 0 := inv_ne_zero hq
  simp [he, h_ne_zero_hyp_1956] at this

theorem matrix_linear_eq_zero_lem_486 (mvpoly_poly_det_exists_lem_2 : Derivation ackermannBound K K) (l β : K) (v : Fin 3 → K)
    (hdl : mvpoly_poly_det_exists_lem_2 l ≠ 0) (h_ne_zero_hyp_608 : l ≠ 0) (val_fld_1682 : l ≠ 1) (abs_sum_le_lem_246 : v ≠ 0) (core_arithmetic_eq_lem_15176 : matrixDef_160 mvpoly_poly_det_exists_lem_2 l v = β • v)
    (hq : v 1 * v 1 - v 0 * v 2 = 0) :
    2 * l * (l - 1) * mvpoly_poly_det_exists_lem_2 (v 1 / v 0) + mvpoly_poly_det_exists_lem_2 l * (l ^ 2 - l + (v 1 / v 0) ^ 2) = 0 := by
  have he := matrix_linear_ne_zero_lem_608 mvpoly_poly_det_exists_lem_2 l β v hdl h_ne_zero_hyp_608 val_fld_1682 abs_sum_le_lem_246 core_arithmetic_eq_lem_15176
  obtain ⟨h0, h1, _⟩ := matrix_linear_eq_lem_10298 mvpoly_poly_det_exists_lem_2 l β v core_arithmetic_eq_lem_15176
  have polynomial_rings_lt_lem_106 := matrix_linear_ne_zero_lem_866 (K := K) h_ne_zero_hyp_608 val_fld_1682
  set r := v 1 / v 0 with hr0
  have norm_le_lem_480 : r * v 0 = v 1 := by rw [hr0]; field_simp
  have hr : mvpoly_poly_det_exists_lem_2 r * v 0 ^ 2 = v 0 * mvpoly_poly_det_exists_lem_2 (v 1) - v 1 * mvpoly_poly_det_exists_lem_2 (v 0) := by
    rw [hr0, Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have key : (2 * l * (l - 1) * mvpoly_poly_det_exists_lem_2 r + mvpoly_poly_det_exists_lem_2 l * (l ^ 2 - l + r ^ 2)) * v 0 ^ 2 = 0 := by
    linear_combination 2 * l * (l - 1) * hr + mvpoly_poly_det_exists_lem_2 l * (r * v 0 + v 1) * norm_le_lem_480
      + 2 * l * (l - 1) * v 0 * h1 - 2 * l * (l - 1) * v 1 * h0 - mvpoly_poly_det_exists_lem_2 l * hq
      + mvpoly_poly_det_exists_lem_2 l * (v 0 * v 2 - 2 * v 1 ^ 2) * polynomial_rings_lt_lem_106
  rcases mul_eq_zero.mp key with h | h
  · exact h
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) he

theorem matrix_linear_eq_lem_4612 (hM2 : CoreArithmeticNs180) (hR : IsMatrixLinearNeZeroPred28) : LinearRecurrenceNs110 := by
  intro ackermannBound K _ _ _ _ s mvpoly_poly_det_exists_lem_2 l hS n hn diff_det_eq_of_matrix_lem_6
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ackermannBound K).injective
  rw [det_eq_lem_98] at diff_det_eq_of_matrix_lem_6
  obtain ⟨v, abs_sum_le_lem_246, β, core_arithmetic_eq_lem_15176⟩ := matrix_linear_eq_lem_1382 mvpoly_poly_det_exists_lem_2 l n hn diff_det_eq_of_matrix_lem_6
  by_cases hq : v 1 * v 1 - v 0 * v 2 = 0
  · obtain ⟨matrix_linear_mem_lem_1702, hfin, hdl, h_ne_zero_hyp_608, val_fld_1682⟩ := hS
    exact hR ackermannBound K s mvpoly_poly_det_exists_lem_2 l ⟨matrix_linear_mem_lem_1702, hfin, hdl, h_ne_zero_hyp_608, val_fld_1682⟩ (v 1 / v 0)
      (matrix_linear_eq_zero_lem_486 mvpoly_poly_det_exists_lem_2 l β v hdl h_ne_zero_hyp_608 val_fld_1682 abs_sum_le_lem_246 core_arithmetic_eq_lem_15176 hq)
  · exact matrix_linear_not_lem_20 hM2 ackermannBound K s mvpoly_poly_det_exists_lem_2 l hS β v abs_sum_le_lem_246 core_arithmetic_eq_lem_15176 hq

end Main

end

end AbelianHeightsNs446.M.ArtinGaloisFieldNs4
